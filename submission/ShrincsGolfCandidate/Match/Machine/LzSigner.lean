-- Modified 2026-12-17 (Yukon, quad routine for the digits 7..10): the signer packer is 12 words shorter; lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-17 (Yukon, quad routine shared with the chain loop): the signer packer is 22 words shorter; lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-17 (Yukon, packed path quads): the signer packer is 84 words shorter; lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-17 (Yukon, helper moves on PR 993): muladd and emit_var leave the packer for the never-executed padding at 0x651c and 0x1e94, as in PR 989; the packer is 25 words shorter.
-- Modified 2026-12-17 (Yukon, hole fill on PR 993): carry, reread and fOpen move into never-executed padding (0x61d4, 0x6694, 0x1c48) as in the hole-fill layout of PR 989; the signer tail is 96 words shorter.
-- Modified 2026-12-17 (Yukon, chunk join): the signer header is 80 words shorter; the packer address, lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-17 (Yukon, shared route tails): the signer packer is 96 words shorter; lengths, sizes and the addresses of the generator behind it follow.
-- PiHiker, 2026-12-16. Share the signer conversion loop and fit two startup routines in the released slots.
-- PiHiker, 2026-12-16. Expand the signer prefix in place before the existing data loader.
import ShrincsGolfCandidate.Match.Machine.DpInstall
import ShrincsGolfCandidate.Match.Machine.LzTape

/-! # Restore the original compact signer data without rewriting its last two words -/

namespace ShrincsGolfCandidate.S2769.Machine.DpBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp

set_option maxRecDepth 12000
set_option maxHeartbeats 1700000

def Cold (s : MachineState) :=
  ∀ q, 0xfe05f0 ≤ q → q < 0xffec40 → s.getMem (W q) = 0#64

theorem disk_length : SignerTape.diskData.length = 5056 := by
  rw [SignerTape.diskData,List.length_append,Lz.natBytes_length,SignerTape.tail_len]

def tapeBegin : List (BitVec 32) := [
  0x00a10513#32, 0x90010113#32, 0x00010593#32, 0x01000637#32, 0xff060613#32]
shrincs_block tapeIntro := symRun {} tapeBegin 0x17a4#64 6
def tapeLeave : List (BitVec 32) := [0x0580606f#32]
shrincs_block tapeExit := symRun {} tapeLeave 0x1820#64 2

def tapeCode := tapeBegin ++ Lz.lzLoopCode ++ tapeLeave
theorem tape_length : tapeCode.length = 32 := rfl
abbrev tapeCost := 81238

theorem activate {im : Image} {s : MachineState}
    (hc : CodeAt im 0x17a4 tapeCode) (hp : s.pc = 0x17a4)
    (hr : s.getReg .x2 = W 0xffec40) (empty : Cold s)
    (ld : DataAt SignerTape.diskData 0xffec40 s) :
    ∃ t j, Steps im s j j t ∧ j ≤ tapeCost ∧ t.pc = 0x7878 ∧
      t.getReg .x2 = W 0xffe540 ∧ Blank t ∧
      DataAt (SigWindow.src ++ RankBoot.compact) 0xffe540 t ∧
      MemEqOutside [(0xfe05f0,0x1000000)] s t := by
  have beginAt : CodeAt im 0x17a4 tapeBegin := CodeAt.sub hc 0 5 (by decide)
  have loopAt : CodeAt im 0x17b8 Lz.lzLoopCode := CodeAt.sub hc 5 26 (by decide)
  have exitAt : CodeAt im 0x1820 tapeLeave := CodeAt.sub hc 31 1 (by decide)
  have su := symRun_sound tapeIntro beginAt s hp trivial
  let u := tapeIntro.res.toState s
  have up : u.pc = 0x17b8 := rfl
  have ur : u.getReg .x2 = W 0xffe540 := by
    change s.getReg .x2 + 0xfffffffffffff900#64 = _
    rw [hr]
    rfl
  have h10 : u.getReg .x10 = W (0xffe540 + 1792 + 10) := by
    change s.getReg .x2 + 10#64 = _
    rw [hr]
    rfl
  have h11 : u.getReg .x11 = W 0xffe540 := ur
  have h12 : u.getReg .x12 = W (0xffe540 + 6832) := rfl
  have lu : DataAt (Lz.natBytes 5040 SignerTape.tape ++ SignerTape.tail) 0xffec40 u := ld
  obtain ⟨tape,tail⟩ := split_data (b:=0xfffff0) lu (by rw [Lz.natBytes_length])
    (by rw [Lz.natBytes_length])
  have hz : ∀ a : Word, 0xffe540 ≤ a.toNat → a.toNat < 0xffe540 + 6832 →
      (a.toNat < 0xffe540 + 1792 ∨ 0xffe540 + 1792 + 5040 ≤ a.toNat) →
      u.getMem a = 0#64 := by
    intro a h₁ h₂ h₃
    have zero := empty a.toNat (by omega) (by omega)
    change s.getMem a = _
    rw [show W a.toNat = a by simp [W]] at zero
    exact zero
  obtain ⟨v,j,hj,uv,vp,vr,vd,vm⟩ := Lz.unpack_run (B:=0xffe540) (n:=6832)
    (k:=1792) (pad:=10) loopAt (by decide) (by decide) (by decide) (by decide)
    (by decide) SignerTape.tape_bound SignerTape.fills SignerTape.payload_len
    SignerTape.exact_bytes u up h10 h11 h12 tape hz
  have vp' : v.pc = 0x1820 := vp
  have vt := symRun_sound tapeExit exitAt v vp' trivial
  let t := tapeExit.res.toState v
  have tail' : DataAt SignerTape.tail 0xfffff0 v := by
    apply keep_data tail _ (by rw [SignerTape.tail_len];decide)
    intro q low _
    exact vm q (by simp;omega)
  have whole : DataAt SignerTape.original 0xffe540 v := by
    have combined := joinData vd tail' (by rw [SignerTape.payload_len])
      (by rw [SignerTape.payload_len])
    rw [SignerTape.payload,SignerTape.tail,List.take_append_drop] at combined
    exact combined
  refine ⟨t,_,(su.trans uv).trans vt,?_,rfl,vr.trans ur,?_,whole,?_⟩
  · change 5 + j + 1 ≤ 81238
    omega
  · intro q lo hi
    have e : (W q).toNat = q := bv_ofNat_toNat_of_lt (by omega)
    exact (vm (W q) (by simp [e];omega)).trans (empty q lo (by omega))
  · intro q out
    exact vm q (by simp at out ⊢;omega)

end ShrincsGolfCandidate.S2769.Machine.DpBoot
