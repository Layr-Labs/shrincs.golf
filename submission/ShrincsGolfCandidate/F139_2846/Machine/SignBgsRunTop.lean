import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunTopLevels

namespace ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunTop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEntry (signStack digest)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLayout (ownerSlot ownerSlot_valid rowBase)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunTopC (At nodeSlot)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunTopM (at_frame)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunTopLevels
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunQueries (hashFrame)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunMem (widen_frame no_stores slot_frame)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer (AnswerAt)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsTopIdeal (Top top)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsLevel (cell)

open private mergeM mergeC siblings from ShrincsGolfCandidate.F139_2846.Machine.SignBgsTopIdeal

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000
set_option maxErrors 5

private def upper (ta : Word) (u : Fin 32) (c : NodeC) (m0 : Fin 16 → NodeM) :
    OracleComp HashSpec Top := do
  let m1 ← mergeM ta 3 m0
  let m2 ← mergeM ta 2 m1
  let m3 ← mergeM ta 1 m2
  let ans ← qQuery (reqBgsTopMerge 0 0 ta (m3 0) (m3 1))
  return ⟨ans, c, siblings u m0 m1 m2 m3⟩

abbrev coreFrame : List (Nat × Nat) := hashFrame ++ [(0xfff448, 0xfff578), (0x2cd8, 0x2d18)]

abbrev frame : List (Nat × Nat) := [(0x2498, 0x24b0)] ++ coreFrame

private theorem widen_level {s t : MachineState} {d : Nat} (hd : d < 4)
    (hm : MemEqOutside (levelFrame d) s t) : MemEqOutside coreFrame s t := by
  apply widen_frame hm
  intro rg hrg
  simp only [levelFrame, SignBgsRunTopM.rowFrame, hashFrame, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hrg
  rcases hrg with rfl | rfl | rfl | rfl
  · exact ⟨(0x2cd8, 0x2d18), by simp [coreFrame, hashFrame],
      by interval_cases d <;> decide, by interval_cases d <;> decide⟩
  · exact ⟨_, by simp [coreFrame, hashFrame], le_rfl, le_rfl⟩
  · exact ⟨_, by simp [coreFrame, hashFrame], le_rfl, le_rfl⟩
  · exact ⟨(0xfff448, 0xfff578), by simp [coreFrame, hashFrame], by decide, le_rfl⟩

private theorem keep_sibling {s t : MachineState} {d e : Nat} {x : NodeM}
    (hd : d < 4) (he : e < 4) (hne : d ≠ e)
    (hx : At s (siblingSlot d) x) (hm : MemEqOutside (levelFrame e) s t) :
    At t (siblingSlot d) x := by
  apply at_frame hx hm (by interval_cases d <;> decide)
  interval_cases d <;> interval_cases e <;> first | contradiction | decide

def ReadyOutput (t : MachineState) (x : Top) : Prop :=
  t.pc = 0x1d80#64 ∧ t.getReg .x2 = signStack ∧ AnswerAt t x.root ∧
  ∀ j : Fin 4, At t (siblingSlot (3 - j.val)) (x.siblingsM j)

private theorem run_upper (s : MachineState) (ta : Word) (u : Fin 32) (c : NodeC)
    (m0 : Fin 16 → NodeM) (hs : Ready s 4 u.val ta) (hx : ∀ j, At s (nodeSlot j.val) (m0 j)) :
    SimRun signImage s (upper ta u c m0) 924
      (fun t x cost => ReadyOutput t x ∧ x.siblingC = c ∧ MemEqOutside coreFrame s t ∧
        cost.cycles ≤ 3000 ∧ cost.blocks = 15 ∧ cost.calls = 15) := by
  have hu := u.isLt
  unfold upper
  refine (run_level s 3 u.val ta m0 (by decide) (by decide) hu hs hx).bind_accumulate (m₂ := 455) ?_
  rintro s1 m1 c1 ⟨h1, hn1, hsb1, hm1, hc1, hb1, ha1⟩ _
  refine (run_level s1 2 (u.val / 2) ta m1 (by decide) (by decide) (by change u.val / 2 < 16; omega)
    h1 hn1).bind_accumulate (m₂ := 210) ?_
  rintro s2 m2 c2 ⟨h2, hn2, hsb2, hm2, hc2, hb2, ha2⟩ _
  refine (run_level s2 1 (u.val / 2 / 2) ta m2 (by decide) (by decide)
    (by change u.val / 2 / 2 < 8; omega) h2 hn2).bind_accumulate (m₂ := 77) ?_
  rintro s3 m3 c3 ⟨h3, hn3, hsb3, hm3, hc3, hb3, ha3⟩ _
  change SimRun signImage s3 (qQuery (reqBgsTopMerge 0 0 ta (m3 0) (m3 1)) >>=
    pure ∘ (fun ans => (⟨ans, c, siblings u m0 m1 m2 m3⟩ : Top))) _ _
  rw [← map_eq_bind_pure_comp]
  refine ((finish_top s3 (u.val / 2 / 2 / 2) ta m3
    (by omega) h3 hn3).map (fun ans => (⟨ans, c, siblings u m0 m1 m2 m3⟩ : Top))).conseq le_rfl ?_
  rintro t x c4 ⟨a, ⟨hp, hsp, hsb4, hr, hm4, rfl⟩, rfl⟩ _
  refine ⟨⟨hp, hsp, hr, ?_⟩, rfl,
    ((widen_level (by decide) hm1).trans (widen_level (by decide) hm2)).trans
      ((widen_level (by decide) hm3).trans (widen_level (by decide) hm4)), ?_, ?_, ?_⟩
  · have k1 := keep_sibling (by decide) (by decide) (by decide) hsb1 hm2
    have k1 := keep_sibling (by decide) (by decide) (by decide) k1 hm3
    have k1 := keep_sibling (by decide) (by decide) (by decide) k1 hm4
    have k2 := keep_sibling (by decide) (by decide) (by decide) hsb2 hm3
    have k2 := keep_sibling (by decide) (by decide) (by decide) k2 hm4
    have k3 := keep_sibling (by decide) (by decide) (by decide) hsb3 hm4
    intro j
    fin_cases j <;> simp only [siblings, siblingIndex, Nat.div_div_eq_div_mul] at * <;>
      first | exact k1 | exact k2 | exact k3 | exact hsb4
  · simp only [ExecCost.add] at *
    omega
  · simp [ExecCost.add, hb1, hb2, hb3]
  · simp [ExecCost.add, ha1, ha2, ha3]

private theorem widen_c {s t : MachineState} (hm : MemEqOutside SignBgsRunTopC.rowFrame s t) :
    MemEqOutside coreFrame s t := by
  apply widen_frame hm
  intro rg hrg
  simp only [SignBgsRunTopC.rowFrame, SignBgsRunTopC.copyFrame, hashFrame,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hrg
  rcases hrg with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(0xfff448, 0xfff578), by simp [coreFrame, hashFrame], by decide, by decide⟩
  · exact ⟨(0xfff448, 0xfff578), by simp [coreFrame, hashFrame], by decide, by decide⟩
  · exact ⟨_, by simp [coreFrame, hashFrame], le_rfl, le_rfl⟩
  · exact ⟨_, by simp [coreFrame, hashFrame], le_rfl, le_rfl⟩
  · exact ⟨(0xfff448, 0xfff578), by simp [coreFrame, hashFrame], by decide, le_rfl⟩

/-- Execute all owner-tree merges, retaining the packed siblings in the
signature buffer and the full-width root in the hash answer buffer. -/
theorem run (s : MachineState) (d : HMsgDecoded) (xs : Fin 32 → NodeC)
    (hpc : s.pc = 0x1b88#64) (hsp : s.getReg .x2 = signStack) (h8 : s.getReg .x8 = digest)
    (h21 : s.getReg .x21 = 0x1180#64) (hd : SignDecodeHMsgFields.At s d)
    (hx : ∀ j, SlotAt s (ownerSlot 0 j.val) (xs j)) :
    let ta := BitVec.ofNat 64 d.pos.val
    SimRun signImage s (top ta d.uInit xs) 1991
      (fun t x c => ReadyOutput t x ∧ SlotAt t SignBgsRunTopStart.siblingSlot x.siblingC ∧
        MemEqOutside frame s t ∧ c.cycles ≤ 6300 ∧ c.blocks = 31 ∧ c.calls = 31) := by
  dsimp only
  let ta := BitVec.ofNat 64 d.pos.val
  let u := d.uInit
  let sib := cell (n := 5) xs (u.val ^^^ 1)
  have hlt : u.val ^^^ 1 < 32 := Nat.xor_lt_two_pow (n := 5) u.isLt (by decide)
  obtain ⟨hs, hp, hs2, hs8, hs9, hs18, hs19, hs20, hs22, hs23, hs24, hs25, hs21, hSlot, hm⟩ :=
    SignBgsRunTopStart.start s d sib hpc hsp h8 hd
      (by
      change SlotAt s (ownerSlot 0 (u.val ^^^ 1)) (xs ⟨(u.val ^^^ 1) % 32, _⟩)
      simpa only [Nat.mod_eq_of_lt hlt] using hx ⟨_, hlt⟩)
  let v := SignBgsRunTopStart.setup.res.toState s
  obtain ⟨hb, hwpc, hwreg, hwmem⟩ := SignBgsRunTopC.first_branch v hp hs22
  let w := SignBgsRunTopC.test.res.toState v
  have hkeep := (hm.trans (no_stores hwmem _))
  have hcur : SignBgsRunTopC.Cursor w 0 ta :=
    ⟨hwpc, (hwreg _ (by decide)).trans hs2, (hwreg _ (by decide)).trans hs8,
      (hwreg _ (by decide)).trans hs9, (hwreg _ (by decide)).trans hs19,
      (hwreg _ (by decide)).trans hs20, (hwreg _ (by decide)).trans (hs21.trans h21),
      (hwreg _ (by decide)).trans hs22, (hwreg _ (by decide)).trans hs23,
      (hwreg _ (by decide)).trans hs24, (hwreg _ (by decide)).trans hs25,
      (hkeep _ (by decide)).trans hd.pos⟩
  have hw (j : Fin 32) : SlotAt w (ownerSlot 0 j.val) (xs j) := by
    apply slot_frame (ownerSlot_valid 0 j.val j.isLt) (hx j) hkeep
    have he : (ownerSlot 0 j.val).toNat = 0x5000 + 24 * j.val := by
      unfold ownerSlot
      have := j.isLt
      exact bv_ofNat_toNat_of_lt (by unfold rowBase; omega)
    simp only [List.mem_singleton, forall_eq, he, Prod.fst, Prod.snd]
    omega
  change SimRun signImage s (mergeC ta xs >>= upper ta u sib) _ _
  refine (SimRun.steps_then (hs.trans hb) (SignBgsRunTopC.run_row w ta xs hcur hw)).bind_accumulate (m₂ := 930) ?_
  rintro v' m0 co ⟨co', ⟨hv, hvNodes, hvm, hv18, hc, hbl, hca⟩, _, rfl⟩ _
  obtain ⟨hi, hready, hmi⟩ := start_levels v' u.val ta hv
    (hv18.trans ((hwreg _ (by decide)).trans hs18))
  let t0 := init.res.toState v'
  have ht0 (j : Fin 16) : At t0 (nodeSlot j.val) (m0 j) :=
    ⟨(hmi _).trans (hvNodes j).1, (hmi _).trans (hvNodes j).2⟩
  refine (SimRun.steps_then hi (run_upper t0 ta u sib m0 hready ht0)).conseq (by decide) ?_
  rintro t x c' ⟨cu, ⟨hout, hSibEq, hm2, hcy, hb2, ha2⟩, _, rfl⟩ _
  have htMem : MemEqOutside coreFrame v t :=
    (((no_stores hwmem _).trans (widen_c hvm)).trans (no_stores hmi _)).trans hm2
  refine ⟨hout, ?_, hm.append htMem, ?_, ?_, ?_⟩
  · rw [hSibEq]
    exact slot_frame (by unfold KeygenChainStep.SlotValid MEMORY_BYTES; decide) hSlot htMem (by decide)
  · simp only [ExecCost.add]
    omega
  · simpa [ExecCost.add, hbl, hb2]
  · simpa [ExecCost.add, hca, ha2]

end ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunTop
