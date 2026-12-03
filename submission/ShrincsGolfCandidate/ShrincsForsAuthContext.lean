import ShrincsGolfCandidate.ShrincsForsAuthTyped

/-! Address fields at the authentication hash call after child selection. -/
namespace ShrincsGolfCandidate.ShrincsForsAuthContext
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsForsAuthSelect ShrincsForsAuthLoad ShrincsForsAuthPayload
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private theorem even_parent : readMem {} ⟨none, 16776112⟩ evenPayload.res.st.mem =
    some (parentExpr.res, []) := by rfl
private theorem odd_parent : readMem {} ⟨none, 16776112⟩ oddPayload.res.st.mem =
    some (parentExpr.res, []) := by rfl

theorem selected_parent (s : MachineState) :
    (selected s).getMem 16776112#64 =
      (((s.getReg .x14).setWidth 32 >>> 1).signExtend 64) := by
  have he := Result.toState_getMem_of_read evenPayload.res s even_parent (by simp [Oblig.all])
  have ho := Result.toState_getMem_of_read oddPayload.res s odd_parent (by simp [Oblig.all])
  change (evenPayload.res.toState s).getMem 16776112#64 = parentExpr.res.eval s at he
  change (oddPayload.res.toState s).getMem 16776112#64 = parentExpr.res.eval s at ho
  by_cases hb : s.getReg .x14 &&& 1 = 0
  · rw [selected, if_pos hb, he]; rfl
  · rw [selected, if_neg hb, ho]; rfl

theorem selected_height (s : MachineState) : (selected s).getReg .x23 = s.getReg .x23 := by
  by_cases hb : s.getReg .x14 &&& 1 = 0
  · rw [selected, if_pos hb]; rfl
  · rw [selected, if_neg hb]; rfl

theorem selected_query (s : MachineState) (tree : BitVec 36) (leaf : BitVec 9)
    (height : BitVec 6) (index : BitVec 17) (left right : Bytes 16)
    (hz : s.getMem 16776120#64 = 0)
    (ht : s.getMem 16776128#64 = tree.setWidth 64)
    (hy : ((s.getMem 16776136#64).setWidth 32).setWidth 64 = 3)
    (hl : (s.getMem 16776136#64 >>> 32) = leaf.setWidth 64)
    (hh : s.getReg .x23 = height.setWidth 64)
    (hi : ((s.getReg .x14).setWidth 32 >>> 1).signExtend 64 = index.setWidth 64)
    (hp : pairBytes (selected s) = right ++ left) :
    ShrincsForsAuthHashFrame.pairQuery (selected s) =
      ShrincsRawOracle.request (.publicHash (.thash ShrincsMachine.publicSeed
        (ShrincsRawOracle.addressBytes (ShrincsForsNodeAddress.nodeAddress tree leaf height index))
        [ShrincsBytes.unpack left, ShrincsBytes.unpack right])) := by
  have h1 := ShrincsForsAuthSaved.selected_saved s ⟨1, by decide⟩
  have h2 := ShrincsForsAuthSaved.selected_saved s ⟨2, by decide⟩
  have h3 := ShrincsForsAuthSaved.selected_saved s ⟨3, by decide⟩
  have h4 := ShrincsForsAuthSaved.selected_saved s ⟨4, by decide⟩
  change (selected s).getMem 16776120#64 = s.getMem 16776120#64 at h1
  change (selected s).getMem 16776128#64 = s.getMem 16776128#64 at h2
  change (selected s).getMem 16776136#64 = s.getMem 16776136#64 at h3
  replace h3 := congrArg (fun w : BitVec 64 => (w.setWidth 32).setWidth 64) h3
  change (selected s).getMem 16776136#64 = s.getMem 16776136#64 at h4
  replace h4 := congrArg (fun w : BitVec 64 => w >>> 32) h4
  exact ShrincsForsAuthTyped.typed_query (selected s) tree leaf height index left right
    (h1.trans hz) (h2.trans ht) (h3.trans hy) (h4.trans hl)
    ((selected_height s).trans hh) ((selected_parent s).trans hi) hp

end ShrincsGolfCandidate.ShrincsForsAuthContext
#print axioms ShrincsGolfCandidate.ShrincsForsAuthContext.selected_parent

#print axioms ShrincsGolfCandidate.ShrincsForsAuthContext.selected_query
