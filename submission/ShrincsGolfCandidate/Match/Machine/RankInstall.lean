-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 verifier): the x8/x9 interface of the tail unpacker from our level l (as PR 996): the generator's exit sets x8/x9; the pair install passes its cursor fields.
-- Modified 2026-12-17 (Yukon, rank tables generated at start-up on PR 993): the tail unpacker takes the two address registers of the cursor (`tr.src`, `tr.dst`); this install (pair dictionary) stays the verifier's, the signer's is `sg_install` in RankCwInstall.
-- Modified 2026-12-16 by PiHiker. Bridge the compact rank stream and the original read-only tables.
import ShrincsGolfCandidate.Match.Machine.TailFinish
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2769.Machine.RankBoot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
def entryCode : List (BitVec 32) := [0x00fff437#32, 0x63040413#32, 0x00ffd4b7#32, 0xf8048493#32,
  0x01000db7#32, 0xc90d8d93#32, 0xfff00e13#32, 0xef043283#32,
  0xef843303#32, 0xfe54b823#32, 0xfe64bc23#32]
shrincs_block entryBlock := symRun {} entryCode 0x1000#64 12
variable {im : Image} {pc : Word} {s t : MachineState}
def masks := part 6
def rest := (dataSections.drop 16).flatMap Prod.snd
def compact := masks ++ (Pairs.packet ++ Tail.packed)
def code := entryCode ++ loopCode ++ Tail.code
theorem masks_len : masks.length = 16 := by decide +kernel
theorem orig : DpBoot.fixedTail = masks ++ (ranks ++ rest) := by
  have h : dataSections.drop 6 =
      (0xffcf70,part 6) :: (0xffcf80,part 7) :: (0xffd380,part 8) ::
      (0xffd780,part 9) :: (0xffd790,part 10) :: (0xffdf90,part 11) ::
      (0xffdfa0,part 12) :: (0xffe7a0,part 13) :: (0xffe7b0,part 14) ::
      (0xffefb0,part 15) :: dataSections.drop 16 := by rfl
  rw [DpBoot.fixedTail,h,ranks_parts]
  simp only [List.flatMap_cons,List.append_assoc,rest,masks]
theorem init (hc : CodeAt im pc entryCode) (hp : s.pc = pc)
    (m : DataAt masks 0xfff520 s) :
    ∃ t, Steps im s 11 11 t ∧ t.pc = pc+44 ∧
      Cursor t 0xfff530 0xfffb90 0xffcf80 ∧ DataAt masks 0xffcf70 t ∧
      MemEqOutside [(0xffcf70,0xffcf80)] s t := by
  have go := symRun_reloc entryBlock rfl hc s hp (by
    simp only [entryBlock.res,Result.obligs,Oblig.all])
  let p := entryBlock.res.pc.eval s + (pc-0x1000#64)
  let t := entryBlock.res.st.toState s p
  refine ⟨t,go,bv_reloc_pc0 _ 44,⟨rfl,rfl,rfl,rfl⟩,?_,?_⟩
  · intro i hi
    rw [masks_len] at hi
    have i2 : i=0 ∨ i=1 := by omega
    rcases i2 with rfl | rfl
    · exact m 0 (by rw [masks_len];decide)
    · exact m 1 (by rw [masks_len];decide)
  · change MemEqOutside _ s (entryBlock.res.st.toState s p)
    apply SymState.memEqOutside
    intro kv hk b hb
    simp only [entryBlock.res,List.mem_cons,List.not_mem_nil,or_false] at hk
    have out := hb _ (List.mem_cons_self ..)
    rcases hk with rfl | rfl <;> rintro rfl
    · exact (by decide : ¬((W 0xffcf78).toNat < 0xffcf70 ∨ 0xffcf80 ≤ (W 0xffcf78).toNat)) out
    · exact (by decide : ¬((W 0xffcf70).toNat < 0xffcf70 ∨ 0xffcf80 ≤ (W 0xffcf70).toNat)) out
/- The short dictionary gives the same 2,572 words, including padding.
There are eight more input tokens because runs longer than eight split. -/
end ShrincsGolfCandidate.S2769.Machine.RankBoot
