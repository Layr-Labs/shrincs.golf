import ShrincsGolfCandidate.F139_2846.Machine.SignHtOuterCalls
import ShrincsGolfCandidate.F139_2846.Machine.SignWotsLeafPrefixRun

namespace ShrincsGolfCandidate.F139_2846.Machine.SignHtComplete

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Digits Rv Base SignHtOuter
open SignWotsLeafFrame (StackValid)

private abbrev leafStack : Word := 0xfff300#64

private theorem leafStack_valid : StackValid leafStack := by unfold StackValid; decide

private theorem outside_leafStack (a : Word)
    (h : a.toNat < 0xffe000 ∨ 0xfff5e0 ≤ a.toNat) :
    a.toNat < 0xfff2d0 ∨ 0xfff5e0 ≤ a.toNat := by omega

theorem wots_leaf : LeafRun := by
  intro s seed l lf tree hlf htree hs ha
  have args : SignWotsLeaf.Args s leafStack seed l lf tree :=
    ⟨ha.pc, ha.sp, ha.layer, ha.leaf, ha.treeWord, ha.len, ha.last, ha.digits, ha.mode,
      hs.low, hs.high⟩
  refine (SignWotsLeaf.unsigned_run s leafStack seed l lf tree leafStack_valid
    (by decide) hlf htree args).conseq (by fin_cases l <;> decide) ?_
  intro t node c ht _
  refine ⟨ht.pc, ht.low, ht.high, ht.regs, ?_, ht.time.trans (by fin_cases l <;> decide)⟩
  apply ht.mem.mono
  intro a ha r hr
  simp only [SignWotsLeaf.frame, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ha (0x1000, 0x1320) (by decide)
  · exact outside_leafStack a (ha (0xffe000, 0xfff5e0) (by decide))

private theorem prefixSlot_eq (j : Fin (htL 3)) :
    SignWotsLeafPrefix.writesSlot (chainSlot 3 0) j.val = chainSlot 3 j.val := by
  simp only [SignWotsLeafPrefix.writesSlot, chainSlot, Nat.add_zero, bv_ofNat_add,
    Nat.mul_add, Nat.add_assoc]

theorem wots_prefix : PrefixRun := by
  intro s seed lf tree rank hlf _ hs hd ha
  have layout : SignWotsLeafPrefixLoop.Layout leafStack digitsSlot (chainSlot 3 0) 3 :=
    ⟨leafStack_valid, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have args : SignWotsLeafPrefixRun.Args s leafStack digitsSlot (chainSlot 3 0) seed 3 lf tree :=
    ⟨ha.pc, ha.sp, ha.layer, ha.leaf, ha.treeWord, ha.len, ha.last, ha.digits, ha.output,
      ha.mode.trans_ne (by decide), hs.low, hs.high⟩
  refine (SignWotsLeafPrefixRun.run s leafStack digitsSlot (chainSlot 3 0) seed 3 lf tree rank
    layout hlf args hd).conseq (by decide) ?_
  intro t nodes c ht _
  refine ⟨ht.pc, fun j => prefixSlot_eq j ▸ ht.slots j, ht.regs, ?_, ht.time.trans (by decide)⟩
  apply ht.mem.mono
  intro a ha r hr
  simp only [SignWotsLeafPrefixRun.frame, SignWotsLeaf.frame, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact ha (0x1000, 0x1320) (by decide)
  · exact outside_leafStack a (ha (0xffe000, 0xfff5e0) (by decide))
  · exact ha (chainRange 3) (by decide)

end ShrincsGolfCandidate.F139_2846.Machine.SignHtComplete
