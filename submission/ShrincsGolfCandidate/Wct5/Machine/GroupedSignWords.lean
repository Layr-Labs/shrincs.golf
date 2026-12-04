import ShrincsGolfCandidate.Wct5.Machine.PackBuffer
import ShrincsGolfCandidate.Wct5.GroupedWire

namespace ShrincsGolfCandidate.Wct5.Machine.GroupedSignWords
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Helpers
open ShrincsGolfCandidate.Wct5 GroupedWire

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

def compactCode : List (BitVec 32) := [
  0x00001337#32, 0xda833583#32, 0xdb033603#32, 0xdb833683#32, 0x00159793#32, 0x0017d793#32,
  0x03d61813#32, 0x03f85813#32, 0x03f81813#32, 0x0107e7b3#32, 0xdaf33423#32, 0x03061793#32,
  0x0337d793#32, 0x02061813#32, 0x03185813#32, 0x00d81813#32, 0x0107e7b3#32, 0x01061813#32,
  0x03185813#32, 0x01c81813#32, 0x0107e7b3#32, 0x03165813#32, 0x02b81813#32, 0x0107e7b3#32,
  0x03969813#32, 0x03a85813#32, 0x03a81813#32, 0x0107e7b3#32, 0xdaf33823#32, 0x03069793#32,
  0x0377d793#32, 0x02069813#32, 0x03185813#32, 0x00981813#32, 0x0107e7b3#32, 0xdaf33c23#32
]
shrincs_block compactSym := symRun {} compactCode 0x1000#64 36

private theorem independent : allPcIndep compactCode = true := rfl
def word0 (a b c : Word) : Word := (((a <<< 1) >>> 1) ||| (((b <<< 61) >>> 63) <<< 63))

def word1 (a b c : Word) : Word := ((((((b <<< 48) >>> 51) ||| (((b <<< 32) >>> 49) <<< 13)) ||| (((b <<< 16) >>> 49) <<< 28)) ||| ((b >>> 49) <<< 43)) ||| (((c <<< 57) >>> 58) <<< 58))

def word2 (a b c : Word) : Word := (((c <<< 48) >>> 55) ||| (((c <<< 32) >>> 49) <<< 9))

def Memory (s t : MachineState) : Prop :=
  ∀ a, t.getMem a =
    (if a=0xdb8#64 then word2 (s.getMem 0xda8#64) (s.getMem 0xdb0#64) (s.getMem 0xdb8#64)
     else if a=0xdb0#64 then word1 (s.getMem 0xda8#64) (s.getMem 0xdb0#64) (s.getMem 0xdb8#64)
     else if a=0xda8#64 then word0 (s.getMem 0xda8#64) (s.getMem 0xdb0#64) (s.getMem 0xdb8#64)
     else s.getMem a)

theorem run {image : Image} {base : Word} (code : CodeAt image base compactCode)
    (s : MachineState) (pc : s.pc = base) :
    ∃ t : MachineState, Steps image s 36 36 t ∧ t.pc = base+144#64 ∧
      t.getReg .x5 = s.getReg .x5 ∧ t.getReg .x10 = s.getReg .x10 ∧ Memory s t := by
  have ho : compactSym.res.obligs s := by
    simp only [Result.obligs, compactSym.res, Oblig.all]
  have hs := symRun_reloc compactSym independent code s pc ho
  refine ⟨_, hs, ?_, rfl, rfl, ?_⟩
  · simp only [SymState.toState_pc, compactSym.res, E.eval]
    exact bv_reloc_pc0 base 144#64
  · intro a
    simp [SymState.toState_getMem, compactSym.res, memEval, Addr.eval, E.eval, BinOp.eval,
      word0,word1,word2]

def which (a b c : Word) (j : Nat) : Word :=
  if j<64 then a else if j<128 then b else c

theorem slice_bits (a b c : Word) (j : Nat) (hj : j<152) :
    (which (word0 a b c) (word1 a b c) (word2 a b c) j).getLsbD (j%64) =
    (which a b c (source (27328+j)-27328)).getLsbD ((source (27328+j)-27328)%64) := by
  interval_cases j <;> norm_num [which,word0,word1,word2,source]

private theorem tail_bit (s : MachineState) (n j : Nat) (hi : 27328+j < 8*n)
    (hn : n≤3437) (hj : j<192) :
    (readBuffer s LAYOUT_SIG n).getLsbD (27328+j) =
      (which (s.getMem 0xda8#64) (s.getMem 0xdb0#64) (s.getMem 0xdb8#64) j).getLsbD (j%64) := by
  rw [PackBuffer.buffer_bit s n _ hi hn,show (27328+j)%64=j%64 by omega]
  unfold which
  split_ifs with one two
  · rw [show (27328+j)/64=427 by omega]
  · rw [show (27328+j)/64=428 by omega]
  · rw [show (27328+j)/64=429 by omega]

theorem read_compact (s t : MachineState) (hm : Memory s t) :
    readBuffer t LAYOUT_SIG 3435 = pack (readBuffer s LAYOUT_SIG 3436) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change i<27480 at hi
  rw [bit_pack _ _ hi]
  by_cases small : i<27328
  · rw [show source i=i by simp [source,show i<27391 by omega],
      PackBuffer.buffer_bit t 3435 _ (by omega) (by decide),
      PackBuffer.buffer_bit s 3436 _ (by omega) (by decide)]
    have un {k : Nat} (hk : 3496≤k) (hb : k < 2^64) :
        BitVec.ofNat 64 (80+8*(i/64)) ≠ BitVec.ofNat 64 k := by
      intro he
      have := congrArg BitVec.toNat he
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb,
        Nat.mod_eq_of_lt (show 80+8*(i/64)<2^64 by omega)] at this
      omega
    rw [hm, if_neg (un (k:=3512) (by decide) (by decide)),
      if_neg (un (k:=3504) (by decide) (by decide)), if_neg (un (k:=3496) (by decide) (by decide))]
  · obtain ⟨j,rfl⟩ : ∃ j, i=27328+j := ⟨i-27328,by omega⟩
    have hmin : 27328≤source (27328+j) := by unfold source; split_ifs <;> omega
    have hmax : source (27328+j) < 27488 := by unfold source; split_ifs <;> omega
    conv_rhs => rw [show source (27328+j)=27328+(source (27328+j)-27328) by omega]
    rw [tail_bit t 3435 j (by omega) (by decide) (by omega),
      tail_bit s 3436 _ (by omega) (by decide) (by omega),
      hm 0xda8#64,hm 0xdb0#64,hm 0xdb8#64]
    exact slice_bits _ _ _ j (by omega)

end ShrincsGolfCandidate.Wct5.Machine.GroupedSignWords
