import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunGuardLeaf
import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLoop

namespace ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLeaves

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEntry (treeStack digest)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLeaf (Cursor guardless_leaf guardlessFrame)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLeafStore (nodeSlot nodeSlot_valid)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunGuardStop (round)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunMem (slot_frame widen_frame)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunQueries (hashFrame)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt SlotValid)

open private capPointer digitPointer leafBase from
  ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunGuardStop

set_option maxHeartbeats 1500000
set_option maxRecDepth 18000
set_option maxErrors 5

abbrev scratch : List (Nat × Nat) :=
  hashFrame ++ [(0xfff168, 0xfff170), (0xfff210, 0xfff258)]

private abbrev nodeRange (i : Nat) := ((nodeSlot i).toNat, (nodeSlot i).toNat + 24)

private abbrev leafFrame (i : Nat) (out : Word) (save : Bool) : List (Nat × Nat) :=
  scratch ++ [nodeRange i] ++ if save then [(out.toNat, out.toNat + 24)] else []

abbrev frame (out : Word) (track : Prop) [Decidable track] : List (Nat × Nat) :=
  scratch ++ [(0xfff258, 0xfff3d8)] ++ if track then [(out.toNat, out.toNat + 24)] else []

private theorem node_nat (i : Nat) (hi : i < 16) :
    (nodeSlot i).toNat = 0xfff258 + 24 * i := by
  unfold nodeSlot
  exact bv_ofNat_toNat_of_lt (by omega)

private theorem widen_leaf {s t : MachineState} {out : Word} {i : Nat} {save : Bool} {track : Prop} [Decidable track]
    (hi : i < 16) (hs : save = true → track) (h : MemEqOutside (leafFrame i out save) s t) :
    MemEqOutside (frame out track) s t := by
  apply widen_frame h
  intro rg hrg
  simp only [leafFrame, scratch, hashFrame, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hrg
  rcases hrg with rfl | rfl | rfl | rfl | rfl | hsave
  · exact ⟨_, by simp [frame, scratch, hashFrame], le_rfl, le_rfl⟩
  · exact ⟨_, by simp [frame, scratch, hashFrame], le_rfl, le_rfl⟩
  · exact ⟨_, by simp [frame, scratch, hashFrame], le_rfl, le_rfl⟩
  · exact ⟨_, by simp [frame, scratch, hashFrame], le_rfl, le_rfl⟩
  · refine ⟨(0xfff258, 0xfff3d8), by simp [frame, scratch, hashFrame], ?_, ?_⟩ <;>
      simp only [nodeRange, Prod.fst, Prod.snd, node_nat i hi] <;> omega
  · cases save
    · simp at hsave
    · simp only [if_true, List.mem_singleton] at hsave
      subst rg
      exact ⟨_, by simp [frame, hs rfl], le_rfl, le_rfl⟩

private theorem prefix_inputs {s t : MachineState} {b : Bool} {o ow l d : Nat} {p : Word} {seed : Node} {track : Prop} [Decidable track]
    (h : SignBgsRunGuardLeaf.Inputs s b o ow l d p seed)
    (hm : MemEqOutside (frame p track) s t) (hlo : 0x2000 ≤ p.toNat) (hhi : p.toNat + 24 ≤ 0x24b8) :
    SignBgsRunGuardLeaf.Inputs t b o ow l d p seed := by
  have he (a : Word) (ha : a.toNat < 0x1000 ∨
      0xfff170 ≤ a.toNat ∧ a.toNat < 0xfff210 ∨ 0xfff3d8 ≤ a.toNat) :
      ∀ rg ∈ frame p track, a.toNat < rg.1 ∨ rg.2 ≤ a.toNat := by
    intro rg hrg
    by_cases ht : track <;>
      simp only [frame, scratch, hashFrame, ht, if_true, if_false, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hrg <;>
      (rcases hrg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Prod.fst, Prod.snd] <;> omega)
  have hb (a : Word) (e : (alignToDword a).toNat ≥ 0xfff3d8) : t.getByte a = s.getByte a := by
    unfold MachineState.getByte
    rw [hm _ (he _ (.inr (.inr e)))]
  exact ⟨(hm _ (he _ (by decide))).trans h.seedLo, (hm _ (he _ (by decide))).trans h.seedHi,
    (hm _ (he _ (by decide))).trans h.owner, (hm _ (he _ (by decide))).trans h.selectedOwner,
    (hm _ (he _ (by decide))).trans h.leafPtr, (hb _ (by cases b <;> decide)).trans h.leafByte,
    (hm _ (he _ (by decide))).trans h.capPtr, (hb _ (by cases b <;> decide)).trans h.capByte,
    (hm _ (he _ (by decide))).trans h.digitPtr, (hb _ (by cases b <;> decide)).trans h.digitByte,
    (hm _ (he _ (by decide))).trans h.digestMem, (hm _ (he _ (by decide))).trans h.save⟩

private theorem keep_child {s t : MachineState} {p out : Word} {x : NodeC} {track : Prop} [Decidable track]
    (h : SlotAt s p x) (hp : SlotValid p) (hlo : 0x5000 ≤ p.toNat) (hhi : p.toNat + 24 ≤ 0x8000)
    (hout : out.toNat + 24 ≤ 0x24b8) (hm : MemEqOutside (frame out track) s t) : SlotAt t p x := by
  apply slot_frame hp h hm
  intro rg hrg
  by_cases ht : track <;>
    simp only [frame, scratch, hashFrame, ht, if_true, if_false, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hrg <;>
    (rcases hrg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Prod.fst, Prod.snd] <;> omega)

private theorem keep_written {s t : MachineState} {out : Word} {i j : Nat} {save : Bool}
    {x : NodeC} (hi : i < 16) (hj : j < i) (h : SlotAt s (nodeSlot j) x)
    (hlo : 0x2000 ≤ out.toNat) (hhi : out.toNat + 24 ≤ 0x24b8)
    (hm : MemEqOutside (leafFrame i out save) s t) : SlotAt t (nodeSlot j) x := by
  apply slot_frame (nodeSlot_valid j (by omega)) h hm
  intro rg hrg
  have hnat := node_nat j (by omega)
  simp only [leafFrame, scratch, hashFrame, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hrg
  rcases hrg with rfl | rfl | rfl | rfl | rfl | hsave <;>
    simp only [nodeRange, Prod.fst, Prod.snd, hnat] <;>
    first
    | omega
    | (rw [node_nat i hi]; omega)
    | (cases save <;> simp_all <;> omega)

/-- Execute every leaf of an owner tree. The retained guard prefix is
associated with the selected leaf even after the later iterations finish. -/
theorem run (s : MachineState) (r : Fin 12) (seed : Node) (o ow leaf digit : Nat)
    (next p ta out : Word) (child : Nat → NodeC)
    (ho : o < 256) (how : ow < 256) (hl : leaf < 2 ^ rowDepth r.val)
    (hd : digit ≤ rowCap r.val (rowDepth r.val))
    (hlo : 0x2000 ≤ out.toNat) (hhi : out.toNat + 24 ≤ 0x24b8) (hout : SlotValid out)
    (hs : Cursor s r o 0 next p ta)
    (hg : ∀ b, r = SignBgsRunGuardStop.round b → SignBgsRunGuardLeaf.Inputs s b o ow leaf digit out seed)
    (hx : ∀ j < 2 ^ rowDepth r.val, if next = 0#64 then child j = zeroNodeC else
      let q := p + BitVec.ofNat 64 (24 * j)
      SlotValid q ∧ 0x5000 ≤ q.toNat ∧ q.toNat + 24 ≤ 0x8000 ∧ SlotAt s q (child j)) :
    let n := 2 ^ rowDepth r.val
    SimRun signImage s (SignBgsLeaf.leafRow seed ta r.val o leaf digit (o == ow) child) (n * 1072)
      (fun t xs c => Cursor t r o n next (p + BitVec.ofNat 64 (24 * n)) ta ∧
        (∀ j : Fin n, SlotAt t (nodeSlot j.val) (xs j).1) ∧
        (rowHasGuard r.val = true → o = ow → SlotAt t out (xs ⟨leaf, hl⟩).2) ∧
        MemEqOutside (frame out (o = ow)) s t ∧ c.cycles ≤ n * 3000 ∧
        c.blocks = n * SignBgsLeaf.leafCost r.val ∧ c.calls = n * SignBgsLeaf.leafCost r.val) := by
  let n := 2 ^ rowDepth r.val
  change leaf < n at hl
  have hn : n ≤ 16 := by fin_cases r <;> decide
  let addr (i : Nat) := p + BitVec.ofNat 64 (24 * i)
  let C (i : Nat) (t : MachineState) := Cursor t r o i next (addr i) ta ∧ MemEqOutside (frame out (o = ow)) s t
  let W (i : Nat) (t : MachineState) (x : NodeC × NodeC) :=
    SlotAt t (nodeSlot i) x.1 ∧ (rowHasGuard r.val = true → o = ow → i = leaf → SlotAt t out x.2)
  have hc : C 0 s := ⟨by simpa only [addr, Nat.mul_zero, BitVec.add_zero] using hs, MemEqOutside.refl _ _⟩
  dsimp only
  unfold SignBgsLeaf.leafRow
  refine (SignBgsRunLoop.run_row signImage _ C W (frame out (o = ow)) n 1072 3000
    (SignBgsLeaf.leafCost r.val) ?_ n 0 s (by simp) hc).conseq le_rfl ?_
  · intro i hi u hu
    have hi' : i < 16 := by omega
    have hchild : if next = 0#64 then child i = zeroNodeC else SlotValid (addr i) ∧
        ((addr i).toNat + 24 ≤ 0xfff240 ∨ 0xfff258 ≤ (addr i).toNat) ∧ SlotAt u (addr i) (child i) := by
      have hh := hx i hi
      by_cases hzero : next = 0#64
      · simpa only [hzero, if_true] using hh
      · simp only [hzero, if_false] at hh ⊢
        obtain ⟨hp, hlo', hhi', hm⟩ := hh
        have hAddrLo : 0x5000 ≤ (addr i).toNat := hlo'
        have hAddrHi : (addr i).toNat + 24 ≤ 0x8000 := hhi'
        exact ⟨hp, .inl (by omega), keep_child hm hp hAddrLo hAddrHi hhi hu.2⟩
    have haddr : addr i + 24#64 = addr (i + 1) := by
      simp only [addr, BitVec.add_assoc, bv_ofNat_add]
      congr 2
    have hj : ∀ j < i, j < 16 := fun _ h => by omega
    by_cases hguard : rowHasGuard r.val = true
    · have hround : ∃ b, r = SignBgsRunGuardStop.round b := by
        rcases of_decide_eq_true hguard with h5 | h11
        · exact ⟨false, Fin.ext h5⟩
        · exact ⟨true, Fin.ext h11⟩
      obtain ⟨b, hb⟩ := hround
      have hiG : i < 2 ^ rowDepth (SignBgsRunGuardStop.round b).val := by rwa [← hb]
      have hcap : rowCap r.val (rowDepth r.val) ≤ 12 := by rw [hb]; cases b <;> decide
      have hsG := SignBgsRunGuardLeaf.run u b seed o ow i leaf digit next (addr i) ta out (child i)
        ho how hiG (by omega) (by rwa [← hb]) hout hlo hhi (hb ▸ hu.1)
        (prefix_inputs (hg b hb) hu.2 hlo hhi) hchild
      have hstop : (if (o == ow) && (i == leaf) then digit else 0) =
          if o = ow ∧ i = leaf then digit else 0 := by
        simp
      simp only [hstop]
      rw [← hb] at hsG
      refine hsG.conseq le_rfl ?_
      rintro t x c ⟨ht, htSlot, hsave, hm, hcy, hblocks, hcalls⟩ _
      have hm' : MemEqOutside (leafFrame i out (decide (o = ow ∧ i = leaf))) u t := by
        by_cases he : o = ow ∧ i = leaf <;>
          simpa [leafFrame, scratch, nodeRange, SignBgsRunGuardLeaf.frame, he, List.append_assoc] using hm
      have hf := widen_leaf (track := o = ow) hi' (fun h => (of_decide_eq_true h).1) hm'
      refine ⟨⟨haddr ▸ ht, hu.2.trans hf⟩, ⟨htSlot, fun _ ho' hl' => hsave ⟨ho', hl'⟩⟩, hf,
        ?_, by omega, ?_, ?_⟩
      · rintro j hj x' ⟨hjSlot, hjSave⟩
        refine ⟨keep_written hi' hj hjSlot hlo hhi hm', ?_⟩
        intro hh ho' he
        have hno : ¬ (o = ow ∧ i = leaf) := by omega
        have hpres : MemEqOutside (scratch ++ [nodeRange i]) u t := by
          simpa [leafFrame, hno] using hm'
        apply slot_frame hout (hjSave hh ho' he) hpres
        intro rg hrg
        simp only [scratch, hashFrame, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at hrg
        rcases hrg with rfl | rfl | rfl | rfl | rfl <;> simp only [nodeRange, Prod.fst, Prod.snd] <;>
          first | omega | (rw [node_nat i hi']; omega)
      · simp only [SignBgsLeaf.leafCost, hguard, if_true]; omega
      · simp only [SignBgsLeaf.leafCost, hguard, if_true]; omega
    · have hfalse : rowHasGuard r.val = false := Bool.eq_false_iff.mpr hguard
      refine (guardless_leaf u seed r o i _ next (addr i) ta (child i) ho hi hfalse hu.1 hchild).conseq
        (by decide) ?_
      rintro t x c ⟨ht, htSlot, _, hm, hcy, hblocks, hcalls⟩ _
      have hm' : MemEqOutside (leafFrame i out false) u t := by
        apply widen_frame hm
        intro rg hrg
        simp only [guardlessFrame, SignBgsRunLeaf.prefixFrame, SignBgsRunLeaf.tailFrame,
          hashFrame, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hrg
        rcases hrg with rfl | rfl | rfl | rfl | rfl <;>
          first
          | exact ⟨(0xfff210, 0xfff258), by simp [leafFrame, scratch, hashFrame], by decide, by decide⟩
          | exact ⟨_, by simp [leafFrame, scratch, hashFrame, nodeRange], le_rfl, le_rfl⟩
      have hf := widen_leaf (track := o = ow) hi' (by simp) hm'
      exact ⟨⟨haddr ▸ ht, hu.2.trans hf⟩, ⟨htSlot, fun hg => False.elim (hguard hg)⟩, hf,
        fun j hj x' hp => ⟨keep_written hi' hj hp.1 hlo hhi hm', fun hg => False.elim (hguard hg)⟩,
        by omega, by simpa only [SignBgsLeaf.leafCost, hfalse, Bool.false_eq_true, if_false, Nat.add_zero] using hblocks,
        by simpa only [SignBgsLeaf.leafCost, hfalse, Bool.false_eq_true, if_false, Nat.add_zero] using hcalls⟩
  · rintro t xs c ⟨hCur, hWritten, hm, _, hcy, hb, ha⟩ _
    simp only [Nat.zero_add] at hCur hWritten
    exact ⟨hCur.1, fun j => (hWritten j).1, fun hg ho' => (hWritten ⟨leaf, hl⟩).2 hg ho' rfl,
      hm, hcy, hb, ha⟩

/-- Take the loop exit to the sibling-edge passes once every leaf slot
has been filled. -/
theorem finish (s : MachineState) (r : Fin 12) (o : Nat) (next p ta : Word)
    (h : Cursor s r o (2 ^ rowDepth r.val) next p ta) :
    let t := SignBgsRunLeafInput.leafBranch.res.toState s
    Steps signImage s 2 2 t ∧ t.pc = 0x2eb8#64 ∧
      RegsPreserved [.x10] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨hs, hp, hr, hm⟩ :=
    SignBgsRunLeafInput.leaf_branch s r.val _ le_rfl h.pc h.counter h.depth
  rw [if_neg (Nat.lt_irrefl _)] at hp
  exact ⟨hs, hp, hr, hm⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLeaves
