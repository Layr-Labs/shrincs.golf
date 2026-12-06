import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEdgeWalk
import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLoop
import ShrincsGolfCandidate.F139_2846.Machine.SignBgsLevel

namespace ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEdgeRow

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEntry (digest)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLeafStore (nodeSlot nodeSlot_valid)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEdgeFirst (Hits stop Cursor Digit ownerPtr selectedPtr digitPtr)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEdgeTail (digestPtr storeFrame)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEdgeWalk (scratch)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunMem (widen_frame slot_frame)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsSchedule (walk)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunQueries (hashFrame)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsLevel (sibling cell edgeRow)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt SlotValid)

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

abbrev frame (p : Word) (tracked : Prop) [Decidable tracked] : List (Nat × Nat) :=
  scratch ++ [(0xfff258, 0xfff3d8)] ++ if tracked then [(p.toNat, p.toNat + 24)] else []

private theorem node_nat (i : Nat) (hi : i < 16) :
    (nodeSlot i).toNat = 0xfff258 + 24 * i := by
  exact bv_ofNat_toNat_of_lt (by omega)

private theorem widen_iteration {s t : MachineState} {p : Word} {o ow i target : Nat}
    (hi : i < 16) (hm : MemEqOutside (SignBgsRunEdgeWalk.frame i p (Hits o ow i target)) s t) :
    MemEqOutside (frame p (o = ow)) s t := by
  apply widen_frame hm
  intro rg hrg
  simp only [SignBgsRunEdgeWalk.frame, scratch, hashFrame, storeFrame, List.cons_append,
    List.nil_append, List.mem_cons, node_nat i hi] at hrg
  rcases hrg with rfl | rfl | rfl | rfl | rfl | hp
  · exact ⟨_, by simp [frame, scratch, hashFrame], le_rfl, le_rfl⟩
  · exact ⟨_, by simp [frame, scratch, hashFrame], le_rfl, le_rfl⟩
  · exact ⟨_, by simp [frame, scratch, hashFrame], le_rfl, le_rfl⟩
  · exact ⟨_, by simp [frame, scratch, hashFrame], le_rfl, le_rfl⟩
  · refine ⟨(0xfff258, 0xfff3d8), by simp [frame, scratch, hashFrame], ?_, ?_⟩ <;>
      simp only [Prod.fst, Prod.snd] <;> omega
  · by_cases hh : Hits o ow i target
    · simp only [if_pos hh, List.mem_singleton] at hp
      subst rg
      exact ⟨_, by simp [frame, hh.1], le_rfl, le_rfl⟩
    · simp [hh] at hp

private theorem keep_node {s t : MachineState} {p : Word} {o ow i j target : Nat} {x : NodeC}
    (hi : i < 16) (hj : j < 16) (hne : j ≠ i) (hhi : p.toNat + 24 ≤ 0x24b8)
    (hx : SlotAt s (nodeSlot j) x)
    (hm : MemEqOutside (SignBgsRunEdgeWalk.frame i p (Hits o ow i target)) s t) :
    SlotAt t (nodeSlot j) x := by
  apply slot_frame (nodeSlot_valid j hj) hx hm
  intro rg hrg
  simp only [SignBgsRunEdgeWalk.frame, scratch, hashFrame, storeFrame, List.cons_append,
    List.nil_append, List.mem_cons, node_nat i hi] at hrg
  rw [node_nat j hj]
  rcases hrg with rfl | rfl | rfl | rfl | rfl | hp
  all_goals try (simp only [Prod.fst, Prod.snd]; omega)
  split at hp
  · rw [List.mem_singleton] at hp
    subst rg
    simp only [Prod.fst, Prod.snd]
    omega
  · exact (List.not_mem_nil hp).elim

private theorem keep_prefix {s t : MachineState} {p : Word} {o ow i target : Nat} {x : NodeC}
    (hi : i < 16) (hmiss : ¬ Hits o ow i target) (hp : SlotValid p)
    (hlo : 0x2000 ≤ p.toNat) (hhi : p.toNat + 24 ≤ 0x24b8)
    (hx : SlotAt s p x)
    (hm : MemEqOutside (SignBgsRunEdgeWalk.frame i p (Hits o ow i target)) s t) :
    SlotAt t p x := by
  apply slot_frame hp hx hm
  intro rg hrg
  simp only [SignBgsRunEdgeWalk.frame, scratch, hashFrame, storeFrame, if_neg hmiss,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, node_nat i hi] at hrg
  rcases hrg with rfl | rfl | rfl | rfl | rfl <;> simp only [Prod.fst, Prod.snd] <;> omega

private theorem outside {p a : Word} {tracked : Prop} [Decidable tracked]
    (hp : 0x2000 ≤ p.toNat) (hq : p.toNat + 24 ≤ 0x24b8)
    (ha : 0xfff170 ≤ a.toNat ∧ a.toNat < 0xfff1f8 ∨ 0xfff3d8 ≤ a.toNat) :
    ∀ rg ∈ frame p tracked, a.toNat < rg.1 ∨ rg.2 ≤ a.toNat := by
  intro rg hrg
  simp only [frame, scratch, hashFrame, List.cons_append, List.nil_append, List.mem_cons] at hrg
  rcases hrg with rfl | rfl | rfl | rfl | rfl | hr
  all_goals try (simp only [Prod.fst, Prod.snd]; omega)
  split at hr
  · rw [List.mem_singleton] at hr
    subst rg
    simp only [Prod.fst, Prod.snd]
    omega
  · exact (List.not_mem_nil hr).elim

/-- Process the in-place edge row in address order, saving the prefix only
for the selected owner's sibling. -/
theorem run (s : MachineState) (r o ow d leaf digit : Nat) (p ta addr : Word)
    (xs : Fin (2 ^ (d + 1)) → NodeC)
    (hr : r < 12) (ho : o < 256) (hos : ow < 256) (hd : d < 4)
    (ht : sibling r d leaf < 2 ^ (d + 1)) (hcap : rowCap r d ≤ 12)
    (hDigit : digit ≤ rowCap r d) (ha : accessValid addr 1 = true)
    (hAddr : 0xfff3d8 ≤ (alignToDword addr).toNat)
    (hp : SlotValid p) (hlo : 0x2000 ≤ p.toNat) (hhi : p.toNat + 24 ≤ 0x24b8)
    (hs : Cursor s r o d 0 (sibling r d leaf) (rowCap r d) (2 ^ (d + 1)) p ta)
    (hz : Digit s o ow digit addr) (hptr : s.getMem digestPtr = digest)
    (hx : ∀ j, SlotAt s (nodeSlot j.val) (xs j)) :
    SimRun signImage s (edgeRow ta r o d leaf digit (o == ow) xs) (2 ^ (d + 1) * 540)
      (fun t ys c =>
        Cursor t r o d (2 ^ (d + 1)) (sibling r d leaf) (rowCap r d) (2 ^ (d + 1)) p ta ∧
        (∀ j, SlotAt t (nodeSlot j.val) (ys j).2) ∧
        (o = ow → SlotAt t p (cell ys (sibling r d leaf)).1) ∧
        MemEqOutside (frame p (o = ow)) s t ∧
        c.cycles ≤ 2 ^ (d + 1) * 2200 ∧ c.blocks = 2 ^ (d + 1) * rowCap r d ∧
        c.calls = 2 ^ (d + 1) * rowCap r d) := by
  let n := 2 ^ (d + 1)
  let target := sibling r d leaf
  let cap := rowCap r d
  let C (i : Nat) (t : MachineState) : Prop :=
    Cursor t r o d i target cap n p ta ∧ MemEqOutside (frame p (o = ow)) s t ∧
      ∀ j : Fin n, i ≤ j.val → SlotAt t (nodeSlot j.val) (xs j)
  let W (i : Nat) (t : MachineState) (x : NodeC × NodeC) : Prop :=
    SlotAt t (nodeSlot i) x.2 ∧ (Hits o ow i target → SlotAt t p x.1)
  have hn : n ≤ 16 := pow_le_pow_right₀ (by decide) (by omega : d + 1 ≤ 4)
  have hc : C 0 s := ⟨hs, MemEqOutside.refl _ _, fun j _ => hx j⟩
  unfold edgeRow
  refine (SignBgsRunLoop.run_row signImage _ C W (frame p (o = ow)) n 540 2200 cap
    ?_ n 0 s (by simp) hc).conseq le_rfl ?_
  · intro i hi u hu
    have huMem (a : Word) (ha : 0xfff170 ≤ a.toNat ∧ a.toNat < 0xfff1f8 ∨ 0xfff3d8 ≤ a.toNat) :=
      hu.2.1 a (outside hlo hhi ha)
    have hDigit' : Digit u o ow digit addr := by
      refine ⟨(huMem ownerPtr (by decide)).trans hz.owner,
        (huMem selectedPtr (by decide)).trans hz.selectedOwner, (huMem digitPtr (by decide)).trans hz.pointer, ?_⟩
      unfold MachineState.getByte
      rw [huMem _ (.inr hAddr)]
      exact hz.value
    have hstop : stop o ow i target cap digit =
        cap - if (o == ow) && i == target then digit else 0 := by
      by_cases hh : Hits o ow i target
      · simp [stop, Hits, hh.1, hh.2]
      · have hb : ((o == ow) && i == target) = false := by
          apply Bool.eq_false_iff.mpr
          simpa [Hits, Bool.and_eq_true, beq_iff_eq] using hh
        simp [stop, hh, hb]
    have hrun := SignBgsRunEdgeWalk.run u r o ow d i target cap n digit p ta addr
      (cell xs i) hr ho hos hd hi hn (by omega) hcap hDigit ha hp hlo hhi hu.1 hDigit'
      ((huMem digestPtr (by decide)).trans hptr)
      (by
        change SlotAt u (nodeSlot i) (xs ⟨i % n, _⟩)
        simpa only [Nat.mod_eq_of_lt hi] using hu.2.2 ⟨i, hi⟩ le_rfl)
    rw [hstop] at hrun
    refine hrun.conseq le_rfl ?_
    intro t yz c h _
    have hf := widen_iteration (by omega : i < 16) h.mem
    exact ⟨⟨h.cursor, hu.2.1.trans hf, fun j hj =>
        keep_node (by omega) (by have := j.isLt; omega) (by omega) hhi (hu.2.2 j (by omega)) h.mem⟩,
      ⟨h.node, h.saved⟩, hf, fun j hj x hslot =>
        ⟨keep_node (by omega) (by omega) (by omega) hhi hslot.1 h.mem,
          fun hh => keep_prefix (by omega) (fun hh' => by have := hh.2; have := hh'.2; omega)
            hp hlo hhi (hslot.2 hh) h.mem⟩,
      by have := h.cycles; omega, h.blocks, h.calls⟩
  · rintro t ys c ⟨hCur, hWritten, hm, _, hc, hb, ha'⟩ _
    simp only [Nat.zero_add] at hCur hWritten
    refine ⟨hCur.1, fun j => (hWritten j).1, ?_, hm, hc, hb, ha'⟩
    intro he
    simpa only [cell, Nat.mod_eq_of_lt ht] using (hWritten ⟨target, ht⟩).2 ⟨he, rfl⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEdgeRow
