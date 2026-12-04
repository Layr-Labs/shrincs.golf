import ShrincsGolfCandidate.BigRung.Image.GroupedImages
import ShrincsGolfCandidate.BigRung.M.Dig.DECODE
import ShrincsGolfCandidate.BigRung.M.Lib.Block
namespace ShrincsGolfCandidate.BigRung.M.Grouped.VLayerBlocks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.Image (verifyImage)
open Lib (block)
open Rv (RegsPreserved)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

shrincs_block enter := pathRun {} verifyImage 0x1858 2 0x1688 SymState.init
shrincs_block accept := pathRun {} verifyImage 0x168c 2 0x185c SymState.init
shrincs_block increment := pathRun {} verifyImage 0x186c 4 0x1860 SymState.init
shrincs_block store := pathRun {} verifyImage 0x1138 6 0x1870 SymState.init
shrincs_block reject := pathRun {} verifyImage 0x174c 2 0x1878 SymState.init

theorem low_mask (n : Nat) (hn : n<2^62) :
    (BitVec.ofNat 64 n+1) &&& 63 = BitVec.ofNat 64 ((n+1)%64) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and,BitVec.toNat_add,BitVec.toNat_ofNat]
  change (((n%2^64+1)%2^64) &&& (2^6-1))=((n+1)%64)%2^64
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem judge (s : MachineState) (pc:s.pc=0x1688) :
    Steps verifyImage s 2 2 (s.setPC (if s.getReg .x10 ≠ 0 then 0x1860 else 0x185c)) := by
  let u := enter.res.toState s
  have a : Steps verifyImage s 1 1 u := (block enter s pc (by simp [enter.res])).1
  have pu : u.pc=0x1858 := rfl
  have f : fetch verifyImage u=some (.base (.BNE .x10 .x0 8)) := by unfold fetch; rw [pu]; rfl
  have b := Dig.DECODE.bne_steps f
  change Steps verifyImage u 1 1 (u.setPC (if s.getReg .x10 ≠ 0 then u.pc+signExtend13 8 else u.pc+4)) at b
  rw [pu] at b
  have hu : u = s.setPC 0x1858 := by
    apply MachineState.ext' <;> try rfl
    funext r; cases r <;> rfl
  rw [hu] at a b
  exact a.trans b

theorem accepted (s : MachineState) (pc:s.pc=0x1688) (ok:s.getReg .x10=0) :
    Steps verifyImage s 3 3 (s.setPC 0x168c) := by
  have j := judge s pc
  rw [if_neg (not_not_intro ok)] at j
  have e : accept.res.toState (s.setPC 0x185c) = s.setPC 0x168c := by
    apply MachineState.ext' <;> try rfl
    funext r; cases r <;> rfl
  exact e ▸ j.trans (block accept (s.setPC 0x185c) rfl (by simp [accept.res])).1

private theorem inspect (s : MachineState) (pc:s.pc=0x1688) (miss:s.getReg .x10≠0) :
    ∃ t, Steps verifyImage s 6 6 t ∧ t.pc=(if (s.getMem 328+1) &&& 63=0 then 0x1878 else 0x1870) ∧
      t.getReg .x6=s.getMem 328+1 ∧ RegsPreserved s t [.x6,.x7] ∧ ∀ a,t.getMem a=s.getMem a := by
  have a := judge s pc
  rw [if_pos miss] at a
  let v := s.setPC 0x1860
  let u := increment.res.toState v
  have b : Steps verifyImage v 3 3 u := (block increment v rfl (by simp [increment.res])).1
  have pu : u.pc=0x186c := rfl
  have f : fetch verifyImage u=some (.base (.BEQ .x7 .x0 12)) := by unfold fetch; rw [pu]; rfl
  have c := Rv.Steps.branch f
    (show classify (.base (.BEQ .x7 .x0 12))=some (.branch .eq .x7 .x0 (signExtend13 12)) from rfl) rfl
  refine ⟨_,(a.trans b).trans c,?_,rfl,?_,fun _ => rfl⟩
  · change (if CmpOp.eq.eval ((s.getMem 328+1) &&& 63) 0 then u.pc+signExtend13 12 else u.pc+4) = _
    rw [pu]; simp [CmpOp.eval]; split <;> rfl
  · intro r hr; cases r <;> first | exact absurd (by decide) hr | rfl

theorem exhausted (s : MachineState) (pc:s.pc=0x1688) (miss:s.getReg .x10≠0)
    (last:(s.getMem 328+1) &&& 63=0) :
    ∃ t, Steps verifyImage s 7 7 t ∧ t.pc=0x174c ∧ RegsPreserved s t [.x6,.x7] ∧
      ∀ a,t.getMem a=s.getMem a := by
  obtain ⟨u,a,pu,_,ur,um⟩ := inspect s pc miss
  rw [if_pos last] at pu
  refine ⟨_,a.trans (block reject u pu (by simp [reject.res])).1,rfl,?_,um⟩
  intro r hr
  exact (show (reject.res.toState u).getReg r = u.getReg r by cases r <;> rfl).trans (ur r hr)

theorem again (s : MachineState) (pc:s.pc=0x1688) (miss:s.getReg .x10≠0)
    (next:(s.getMem 328+1) &&& 63≠0) :
    ∃ t, Steps verifyImage s 11 11 t ∧ t.pc=0x1138 ∧ t.getReg .x10=320 ∧ t.getReg .x11=64 ∧
      t.getReg .x31=0x1680 ∧ RegsPreserved s t [.x6,.x7,.x10,.x11,.x31] ∧
      ∀ a,t.getMem a=if a=328 then s.getMem 328+1 else s.getMem a := by
  obtain ⟨u,a,pu,ux,ur,um⟩ := inspect s pc miss
  rw [if_neg next] at pu
  refine ⟨_,a.trans (block store u pu (by simp [store.res])).1,rfl,rfl,rfl,rfl,?_,?_⟩
  · intro r hr
    apply Eq.trans (b := u.getReg r)
    · cases r <;> first | exact absurd (by decide) hr | rfl
    · exact ur r (fun hm => hr (by simp at hm ⊢; tauto))
  · intro x
    change (if x=328 then u.getReg .x6 else u.getMem x)=_
    rw [ux,um]
end ShrincsGolfCandidate.BigRung.M.Grouped.VLayerBlocks
