import ShrincsGolfCandidate.BigRung.M.Grouped.DigestBlocks
import ShrincsGolfCandidate.BigRung.M.Ver.StartDigest

namespace ShrincsGolfCandidate.BigRung.M.Grouped.DigestFrame
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open Ver.Start (Inputs Keep W MdigMem Run Parsed)
open Spec (SigFlat digestInput randomizer Admissible)
open DigestBlocks (tag)

structure Frame (r : BitVec 128) (msg : Message) (n : Nat) (s : MachineState) : Prop where
  head : s.getMem 256 = tag n
  tail : s.readWords 264 7 = [Rv.lo64 r, Rv.hi64 r, Lib.word256 msg 0, Lib.word256 msg 1,
    Lib.word256 msg 2, Lib.word256 msg 3, 0]

private theorem tail_congr {s t : MachineState}
    (mem : ∀ a : Word, 264 ≤ a.toNat → a.toNat < 320 → t.getMem a=s.getMem a) :
    t.readWords 264 7 = s.readWords 264 7 :=
  Rv.readWords_congr _ _ fun j hj => by
    have eq : (264 + BitVec.ofNat 64 (8*j) : Word).toNat = (264+8*j)%2^64 := by
      interval_cases j <;> rfl
    exact mem _ (by rw [eq]; omega) (by rw [eq]; omega)

theorem Frame.move {r msg n s t} (h : Frame r msg n s)
    (mem : ∀ a : Word, 256 ≤ a.toNat → a.toNat < 320 → t.getMem a=s.getMem a) :
    Frame r msg n t := ⟨(mem 256 (by decide) (by decide)).trans h.head,
      (tail_congr (fun a lo hi=>mem a (by omega) hi)).trans h.tail⟩

theorem Frame.next {r msg n s t} (h : Frame r msg n s)
    (mem : ∀ a, t.getMem a=if a=256 then s.getMem 256+256 else s.getMem a) :
    Frame r msg (n+1) t := by
  refine ⟨?_, (tail_congr ?_).trans h.tail⟩
  · rw [mem, if_pos rfl, h.head, DigestBlocks.tag_next]
  · intro a lo hi
    have ne : a ≠ 256 := by rintro rfl; contradiction
    rw [mem, if_neg ne]

theorem tag_eq (n : Nat) : tag n = BitVec.ofNat 56 n ++ 14#8 := by
  apply BitVec.eq_of_toNat_eq
  simp only [tag, Lib.toNat_append_add, BitVec.toNat_ofNat]
  change (256*n+14)%2^64 = 256*(n%2^56)+14
  omega

theorem Frame.query {r msg n s} (h : Frame r msg n s) (a0 : s.getReg .x10=256)
    (a1 : s.getReg .x11=64) : Lib.HN.query s = digestInput r msg n := by
  have bl : Lib.HN.blocks s=0 := by unfold Lib.HN.blocks; rw [a1]; rfl
  rw [Lib.HN.query, bl, a0]
  change queryOfWords 0 (s.getMem 256 :: s.readWords 264 7) = _
  rw [h.head,h.tail,tag_eq]
  exact Lib.mdig_words _ _ _

theorem of_mdig {v : Inputs} {s t : MachineState} {flat : SigFlat} (hs : Keep v s)
    (hu : Spec.unpack v.sig = some flat) (ctr : s.getReg .x10 = W (Spec.digestCounter flat))
    (mem : MdigMem s t) : Frame (randomizer flat) v.msg (Spec.digestCounter flat) t := by
  obtain ⟨lo,hi⟩ := Sig.words_of_read128 ((hs.fields hu).rand)
  change s.getMem 2056 = _ at hi
  have msg (i : ℕ) (b : i<4) : s.getMem (W (8*i)) = Lib.word256 v.msg i := by
    rw [hs.mem _ (by left; change (8*i)%2^64 < 128; omega) (by unfold Lib.CntInit.InTab; change ¬ (_ ≤ (8*i)%2^64 ∧ _); simp only [Rv.DATA]; omega)]
    exact Ver.Input.mem_msg _ _ _ i b
  have m0 := msg 0 (by decide); have m1 := msg 1 (by decide)
  have m2 := msg 2 (by decide); have m3 := msg 3 (by decide)
  change s.getMem 0 = _ at m0; change s.getMem 8 = _ at m1
  change s.getMem 16 = _ at m2; change s.getMem 24 = _ at m3
  refine ⟨?_,?_⟩
  · rw [mem, if_pos rfl]
    simp only [BitVec.reduceEq, ite_false]
    rw [Ver.Start.mdigTag,ctr,BitVec.setWidth_ofNat_of_le (by decide : 56 ≤ 64),tag_eq]
  · change [t.getMem 264,t.getMem 272,t.getMem 280,t.getMem 288,t.getMem 296,t.getMem 304,t.getMem 312] = _
    rw [mem 264,mem 272,mem 280,mem 288,mem 296,mem 304,mem 312]
    simp only [BitVec.reduceEq, ite_false, ite_true]
    rw [lo,hi,m0,m1,m2,m3,hs.zero 312 (by decide) (by decide) (by decide)]

end ShrincsGolfCandidate.BigRung.M.Grouped.DigestFrame
#print axioms ShrincsGolfCandidate.BigRung.M.Grouped.DigestFrame.of_mdig
