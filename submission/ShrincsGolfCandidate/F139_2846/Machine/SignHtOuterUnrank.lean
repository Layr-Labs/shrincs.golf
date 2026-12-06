import ShrincsGolfCandidate.F139_2846.Machine.SignHtOuterRunTrial

namespace ShrincsGolfCandidate.F139_2846.Machine.SignHtOuter

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Requests Digits DigitsCarry Simplex Spec
open Rv Base Images AutoLayout SignGlue
open SignStart (stack)

set_option maxRecDepth 15000
set_option maxHeartbeats 1500000

structure Unranked (s : MachineState) (seed : Node) (a : Accepted) (l : Fin 4)
    (used : Nat) (node : NodeM) (j : Nat) (dig : BitVec 256) : Prop where
  live : Persistent s seed a used
  pc : s.pc = 0x14bc#64
  layer : s.getReg .x23 = word l.val
  leaf : s.getReg .x9 = leafWord (position a) l
  tree : s.getReg .x19 = treeWord (position a) l
  sig : s.getReg .x22 = 0x3000#64
  digits : DigitsAt s l (wotsRank l dig)
  counter : s.getReg .x21 = word j
  step : s.getMem stepSlot = word (Simplex.step l)
  len : s.getMem lengthSlot = word (htL l)
  last : s.getMem lastSlot = word (htW l - 1)
  authLow : s.getMem authLowSlot = (packNodeM node).1
  authHigh : s.getMem authHighSlot = (packNodeM node).2
  quot : QuotAt s (quotSlot l) (carryQuot l node).val
  ctr : s.getWord32 (WireSlots.counterAddr l) = BitVec.ofNat 32 j

theorem unrank (hSub : OuterSubroutines) (s : MachineState) (seed : Node) (a : Accepted)
    (l : Fin 4) (used : Nat) (node : NodeM) (j : Nat) (dig : BitVec 256)
    (h : HitAt s a l used node j dig) (hLive : Persistent s seed a used)
    (child : BitVec 256) (hCh : ChildAt s child) :
    ∃ k c t, k ≤ 10_000_304 ∧ c ≤ 10_000_304 ∧ Steps signImage s k c t ∧
      Unranked t seed a l used node j dig ∧ LayerChange l s t ∧ ChildAt t child := by
  obtain ⟨k, u, hk, hsu, huRa, huA, huLeaf, huSig, huLayer, hu8, huStep, huReg, huMem, hctr⟩ :=
    hit s l (position a) j (digestLimit l used) dig h.pc h.bound (limit_bound l used)
      hLive.sp hLive.answerPtr h.layer h.leaf h.counter h.limit h.stride h.offset h.answer h.accepted hLive.rodata
  have hu := hLive.of_frame (widen huMem (by decide)) (StackKeep.of_frame huMem (by decide))
    huA.sp hu8 ((huReg _ (by decide)).trans hLive.queryPtr)
  obtain ⟨k', c', t, hk', hc', hut, htp, hD, htReg, htMem⟩ :=
    hSub.unrank_wots u l (wotsRank l dig) huA hu.factorials hu.rodata
  have hm := (widen huMem (by fin_cases l <;> decide : Covers hitFrame (layerRanges l))).trans
    (widen htMem (by fin_cases l <;> decide))
  have hl := hu.of_frame (widen htMem (by decide)) (StackKeep.of_frame htMem (by decide))
    ((htReg _ (by decide)).trans hu.sp) ((htReg _ (by decide)).trans hu.answerPtr)
    ((htReg _ (by decide)).trans hu.queryPtr)
  have hc := counters_of_frame htMem (by decide)
  refine ⟨k+k', k+c', t, by omega, by omega, hsu.trans hut, ⟨hl, htp.trans (by rw [huRa]; rfl),
    (htReg _ (by decide)).trans huLayer, (htReg _ (by decide)).trans huLeaf,
    (htReg _ (by decide)).trans ((huReg _ (by decide)).trans h.tree),
    (htReg _ (by decide)).trans huSig, hD, (htReg _ (by decide)).trans ((huReg _ (by decide)).trans h.counter),
    (htMem _ (by decide)).trans huStep, (htMem _ (by decide)).trans ((huMem _ (by decide)).trans h.len),
    (htMem _ (by decide)).trans ((huMem _ (by decide)).trans h.last),
    (htMem _ (by decide)).trans ((huMem _ (by decide)).trans h.authLow),
    (htMem _ (by decide)).trans ((huMem _ (by decide)).trans h.authHigh), ?_, ?_⟩, ⟨hm, ?_⟩,
    (hCh.of_regs huReg (by decide) (by decide) (by decide) (by decide)).of_regs htReg
      (by decide) (by decide) (by decide) (by decide)⟩
  · exact quotient_of_frame
      (quotient_of_frame h.quot huMem (by fin_cases l <;> decide) (by fin_cases l <;> decide))
      htMem (by fin_cases l <;> decide) (by fin_cases l <;> decide)
  · exact (hc l).trans (by simpa only [if_pos rfl, if_true] using hctr l)
  · intro i hi
    exact (hc i).trans (by simpa only [if_neg hi] using hctr i)

end ShrincsGolfCandidate.F139_2846.Machine.SignHtOuter
