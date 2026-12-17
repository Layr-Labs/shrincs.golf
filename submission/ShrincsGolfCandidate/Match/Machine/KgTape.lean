-- Modified 2026-12-16. Relocate keygen startup after sharing the fallback sorter.
-- PiHiker, 2026-12-16. The key generator reconstructs its book and fold descriptors in place.
import ShrincsGolfCandidate.Match.Machine.FoldGen
import ShrincsGolfCandidate.Match.Machine.NttLink
import ShrincsGolfCandidate.Match.Machine.Lz

/-! # Expand a 373-byte stream at key generation entry

The 11-byte left pad keeps the source and destination right-aligned.
The previous folding pass receives the exact old 896 bytes.
-/
namespace ShrincsGolfCandidate.S2769.Machine.KgTape

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive

set_option maxRecDepth 10000
set_option maxHeartbeats 1700000

def tape : Nat := 0xb82c47492559e74902580f77094621040002ca986620403cf126402659c001402d64000825480008257800402b0d970190224f2038310102e4924420982ae0020825050008259c0040421923dabf200096aea006402d2721402a02700140334e004022b8e0009634c00540250248964e00402c1a400140324b204022af20008e35400540258c0008251900592b403627004022ac00008bfe1005017f9540262700802c16b0013f320f204021da0049218889018026790008257422f5291e0001403230004023d0000084c940050c25a0005830752228e00180320b204022900000823b4005972400da010825f2243524642166600133282628500040236c00007f080460222400492122000825a8200f2710006521197001403260004022d92c00007aa28006082180001721dd00672610282000000551043a330920320000d80340250d231c5c01482b052240000139000204022c2200700104210800102903200d0001240001010823dad2880201220098ec00030000000000000000000000
def expanded : Nat := 0x47492559e74902580f770005000400020000000000000000013800000000000000480000000000000078000000000000000000000000000d4000000000000000310000dad2a0009859c00000000000000005000000000000006400000000000000480000000000000078000000000000000000000000000d97c0000000000138310000dad2a000982ae00000000000000005000000000000009c0000000000000000000000200000027000000000000000000000000000000000000000000000320000dabf200096aea0000000010000000d0000000000000032000000000000000000000020000002700000000000000000000000000000000000000000104e320000dab8e0009634c0000000010000000d000000000000004e00000000000000000000002000001a4000000000000000000000000000000000000000001000320000daaf20008e3540000000010000008c0000000000000019000000000000000000000020000016b000000000000000000000000000000000000000002027320000daac00008bfe1000000001000000790000000000000027000000000000000000000400000016b000000000000000000000000000000000000000002000320000da1000008889400000002000000079000000000000002000000000000000000000020000001e0000000000000000000000000000000000000000003000320000d9d0000084c94000000010000000a00000000000000010000000000000000000000400000028e000000000000000000000000000000000000000004000320000d9900000823b4000000020000000da00000000000000080000000000000000000004800000666000000000000000100000000000000000000000005000320000d96c00007f0840000000240000022200000000000000040000000000000000000010000001197000000000000000000000000000000000000000006000320000d92c00007aa28000000080000005dd00000000000000020000000000000000000020000005514000000000000000000000000000000000000000007000320000d8ec00007000000000010000001c5c0000000000000001000000000000000000400000000000000000000000000000000000000000000000000000000002040098ec00007000000008000000000001000000000000000d00000000000000010000000000dad288000000000098ec00
def disk := Lz.natBytes 384 tape
theorem disk_len : disk.length = 384 := Lz.natBytes_length _ _

theorem tape_bound : tape < 2 ^ (8 * 384) := by decide +kernel
theorem fills : Lz.lzRun 896 896 (tape <<< (8 * 512)) (512 + 11) 0 = some expanded := by
  decide +kernel

def prepare : List (BitVec 32) := [
  0x00b10513#32, 0xe0010113#32, 0x00010593#32, 0x01000637#32]
shrincs_block introBlock := symRun {} prepare 0x2d38#64 5
def finish : List (BitVec 32) := [0xeddff06f#32]
shrincs_block finishBlock := symRun {} finish 0x2db0#64 2

def code := prepare ++ Lz.lzLoopCode ++ finish
theorem code_len : code.length = 31 := rfl
abbrev budget := 8365

def Cold (s : MachineState) :=
  ∀ q, 0xfffc80 ≤ q → q < 0xfffe80 → s.getMem (W q) = 0#64

theorem activate {im : Image} {s : MachineState} {pre : List Byte}
    (hc : CodeAt im 0x2d38 code) (hp : s.pc = 0x2d38)
    (np : pre.length = 864)
    (hm : Lz.bytesMatch (pre ++ FoldGen.kgDesc) expanded 0 = true)
    (hr : s.getReg .x2 = W 0xfffe80) (empty : Cold s)
    (ld : DataAt disk 0xfffe80 s) :
    ∃ t j, Steps im s j j t ∧ j ≤ budget ∧ t.pc = 0x2c8c ∧
      t.getReg .x2 = W 0xfffc80 ∧ DataAt (pre ++ FoldGen.kgDesc) 0xfffc80 t ∧
      MemEqOutside [(0xfffc80,0x1000000)] s t := by
  have beginAt : CodeAt im 0x2d38 prepare := CodeAt.sub hc 0 4 (by decide)
  have loopAt : CodeAt im 0x2d48 Lz.lzLoopCode := CodeAt.sub hc 4 26 (by decide)
  have exitAt : CodeAt im 0x2db0 finish := CodeAt.sub hc 30 1 (by decide)
  have su := symRun_sound introBlock beginAt s hp trivial
  let u := introBlock.res.toState s
  have ur : u.getReg .x2 = W 0xfffc80 := by
    change s.getReg .x2 + 0xfffffffffffffe00#64 = _
    rw [hr]
    rfl
  have h10 : u.getReg .x10 = W (0xfffc80 + 512 + 11) := by
    change s.getReg .x2 + 11#64 = _
    rw [hr]
    rfl
  have hz : ∀ a : Word, 0xfffc80 ≤ a.toNat → a.toNat < 0xfffc80 + 896 →
      (a.toNat < 0xfffc80 + 512 ∨ 0xfffc80 + 512 + 384 ≤ a.toNat) →
      u.getMem a = 0#64 := by
    intro a h₁ h₂ h₃
    have zero := empty a.toNat (by omega) (by omega)
    rw [show W a.toNat = a by simp [W]] at zero
    exact zero
  have nt : (pre ++ FoldGen.kgDesc).length = 896 := by
    rw [List.length_append,np,FoldGen.kgDesc_length]
  obtain ⟨v,j,hj,uv,vp,vr,vd,vm⟩ := Lz.unpack_run (B:=0xfffc80) (n:=896)
    (k:=512) (pad:=11) loopAt (by decide) (by decide) (by decide) (by decide)
    (by decide) tape_bound fills nt hm u rfl h10 ur rfl ld hz
  have vp' : v.pc = 0x2db0 := vp
  have vt := symRun_sound finishBlock exitAt v vp' trivial
  refine ⟨finishBlock.res.toState v,_,(su.trans uv).trans vt,?_,rfl,vr.trans ur,vd,vm⟩
  change 4 + j + 1 ≤ 8365
  omega

end ShrincsGolfCandidate.S2769.Machine.KgTape
