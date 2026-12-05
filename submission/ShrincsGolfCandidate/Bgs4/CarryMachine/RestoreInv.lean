import ShrincsGolfCandidate.Bgs4.CarryMachine.WeakGate
import ShrincsGolfCandidate.Bgs4.CarryMachine.VerHtLoop

namespace ShrincsGolfCandidate.Bgs4.CarryMachine.RestoreInv
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4 Scheme Wire Codebook CarryRestore
open Machine.Rv Machine.Base Machine.BgsTree Machine.SigCodec Machine.TablesAndCtrs
open CarryMachine.Images CarryMachine.VerHtLoop
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

@[simp] theorem narr_last (p : ParsedSig) : narrNodeOf p 180 = p.merkle ⟨39,by decide⟩ := by
  simp [narrNodeOf]

theorem narr_other (p : ParsedSig) (c : BitVec 16) (i : Nat) (hi : i ≠ 180) :
    narrNodeOf (parsed p c) i = narrNodeOf p i := by
  have hne : i-141 ≠ 39 := by omega
  simp [narrNodeOf,parsed,hne]

def ranges : List (Nat × Nat) := [(0x1240,0x1250),(0x4688,0x4690)]

theorem mem_frame {s t : MachineState} {ans : BitVec 256} {n : Node}
    (hm : ∀ a, t.getMem a = WeakGate.memWord s ans n a) : MemEqOutside ranges s t := by
  intro a ha
  rw [hm]
  unfold WeakGate.memWord
  rw [if_neg,if_neg,if_neg]
  · intro he; have hh := ha (0x1240,0x1250) (by simp [ranges]); rw [he] at hh
    change 4672 < 4672 ∨ 4688 ≤ 4672 at hh; omega
  · intro he; have hh := ha (0x1240,0x1250) (by simp [ranges]); rw [he] at hh
    change 4680 < 4672 ∨ 4688 ≤ 4680 at hh; omega
  · intro he; have hh := ha (0x4688,0x4690) (by simp [ranges]); rw [he] at hh
    change 18056 < 18056 ∨ 18064 ≤ 18056 at hh; omega

theorem narr_restore {s t : MachineState} (p : ParsedSig) (ans : BitVec 256)
    (hn : NarrSigAtVer s p)
    (hm : ∀ a, t.getMem a = WeakGate.memWord s ans (p.merkle ⟨39,by decide⟩) a) :
    NarrSigAtVer t (parsed p (HMsgCarry.answerByte ans)) := by
  intro i hi
  by_cases he : i = 180
  · subst i
    have hs := hn 180 (by decide)
    change NarrAt s 180 (p.merkle ⟨39,by decide⟩) at hs
    change NarrAt t 180 (node (p.merkle ⟨39,by decide⟩) (HMsgCarry.answerByte ans))
    rcases hs with ⟨h0,h8,h16⟩
    refine ⟨?_,?_,?_⟩
    · rw [node_lo0,hm]; exact h0
    · rw [hm]; rfl
    · rw [hm]
      change s.getMem (narrW 180 16) = _
      simpa only [nodeHiBit,node_hi] using h16
  · rw [narr_other p _ i he]
    have hs := hn i hi
    have hkeep (off : Nat) (ho : off=0 ∨ off=8 ∨ off=16) :
        t.getMem (narrW i off) = s.getMem (narrW i off) := by
      rw [hm]
      unfold WeakGate.memWord
      have ha := narrW_toNat hi (show off < 32 by rcases ho with rfl | rfl | rfl <;> decide)
      rw [if_neg,if_neg,if_neg]
      · intro hh; have hh' := congrArg BitVec.toNat hh; rw [ha] at hh'
        change 12288+32*i+off=4672 at hh'; omega
      · intro hh; have hh' := congrArg BitVec.toNat hh; rw [ha] at hh'
        change 12288+32*i+off=4680 at hh'; omega
      · intro hh; have hh' := congrArg BitVec.toNat hh; rw [ha] at hh'
        change 12288+32*i+off=18056 at hh'
        rcases ho with rfl | rfl | rfl <;> omega
    unfold NarrAtVer at hs ⊢
    cases hc : narrCarryLayer i with
    | none =>
      dsimp only at hs ⊢
      unfold NarrAt at hs ⊢
      rw [hkeep 0 (Or.inl rfl),hkeep 8 (Or.inr (Or.inl rfl)),hkeep 16 (Or.inr (Or.inr rfl))]
      simpa only [hc] using hs
    | some l =>
      dsimp only at hs ⊢
      rw [hkeep 0 (Or.inl rfl),hkeep 8 (Or.inr (Or.inl rfl)),hkeep 16 (Or.inr (Or.inr rfl))]
      simpa only [hc] using hs

theorem ht_restore {s t : MachineState} (p : ParsedSig) (ans : BitVec 256)
    (hi : HtInv p s)
    (hm : ∀ a, t.getMem a = WeakGate.memWord s ans (p.merkle ⟨39,by decide⟩) a) :
    HtInv (parsed p (HMsgCarry.answerByte ans)) t := by
  refine ⟨narr_restore p ans hi.1 hm,?_,?_⟩
  · exact VerHtLoop.htParams_of_memEqOutside hi.2.1 (mem_frame hm) (by unfold ranges; decide)
  · intro l
    rw [(mem_frame hm) _ ?_]
    exact hi.2.2 l
    intro r hr
    have hl := l.isLt
    have ha : (BitVec.ofNat 64 (0x1350+8*(l.val+1))).toNat = 0x1350+8*(l.val+1) := by
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold D_LAYERS at hl; omega)]
    rw [ha]
    simp only [ranges,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl <;> (change _ < _ ∨ _ ≤ _; unfold D_LAYERS at hl; omega)

end ShrincsGolfCandidate.Bgs4.CarryMachine.RestoreInv
