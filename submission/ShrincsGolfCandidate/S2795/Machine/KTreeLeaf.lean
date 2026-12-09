import ShrincsGolfCandidate.S2795.Machine.FieldRun
import ShrincsGolfCandidate.S2795.Machine.KTreeLeafPos
import ShrincsGolfCandidate.S2795.Machine.KTreeLeafRun

/-! # Lane T1: `leaf_pos` and `ht_leaf` (keygen and sign) -/

namespace ShrincsGolfCandidate.S2795.Machine.Specs

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds

set_option maxRecDepth 8000

/-- `leaf_pos`: index of a leaf among the nodes of its height, and that height. -/
theorem leafPosK_spec {image : Image} {b : Word} (hc : CodeAt image b CODE_leaf_pos) (s : MachineState) (hpc : s.pc = b) (l lf : Nat)
    (hl : l < 4) (hlf : lf < htN l) (ha0 : s.getReg .x10 = BitVec.ofNat 64 lf) (ha1 : s.getReg .x11 = BitVec.ofNat 64 (htDeep l)) :
    ∃ t, Steps image s 7 7 t ∧ t.getReg .x10 = BitVec.ofNat 64 (leafIdx l lf) ∧ t.getReg .x11 = BitVec.ofNat 64 (shallow l lf) ∧
      Ret s t [.x5, .x10, .x11] [] := TreeK.leafPos_run hc s hpc l lf hl hlf ha0 ha1

/-- `ht_leaf`: all chains of one leaf and the leaf hash. With `sv ≠ 0` it also saves the values that the word `ds` opens. -/
theorem htLeafK_spec {image : Image} {E : TreeEnt} (hT : TreeAtK image E) (s : MachineState) (hpc : s.pc = E.ht_leaf)
    (l tree lf : Nat) (cs ds : List Nat) (cb : Word) (sv : Nat) (hl : l < 4) (hlf : lf < htN l) (hcb : cb = ADDR_COEF_A ∨ cb = ADDR_COEF_B)
    (hcs : CoefAt s cb cs) (hds : ∀ c, ds.getD c 0 < htW l) (hsv : sv = 0 ∨ sv = slotA (1 + htChainOff l) ∧ WDigs s ds (htL l))
    (hsp : StackOK s 160) (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 lf) (ha3 : s.getReg .x13 = BitVec.ofNat 64 sv) (ha4 : s.getReg .x14 = BitVec.ofNat 64 (htL l))
    (ha5 : s.getReg .x15 = BitVec.ofNat 64 (htW l - 1)) (ha6 : s.getReg .x16 = cb)
    (hfin : LeafFinOk E l := by first | exact Or.inl (by decide) | exact Or.inr ⟨rfl, rfl⟩)
    (hop : sv = 0 ∨ E.ht_leaf2 = E.ht_leaf + 0x104#64 := by first | exact Or.inl rfl | exact Or.inr (by decide)) :
    SimRun image s (htLeafM l tree lf cs ds) 46000 (fun t r c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1600, 0x1780), if sv = 0 then (0, 0) else (sv, sv + 32 * htL l), stk s 160] ∧
      NodeRegs t .x10 .x11 .x12 r.1 ∧ r.1.toNat < CARRY_RADIX ∧ (sv ≠ 0 → ∀ c < htL l, NodeAt t (BitVec.ofNat 64 (sv + 32 * c)) (r.2.getD c 0)) ∧
      Cost c 44000 (htL l * (htW l - 1) + 6 + htLeafExtra l)) := by
  obtain ⟨hL1, hL2, hW1, hW2, hK⟩ := TreeK.htL_bd hl
  obtain ⟨sp8, splo, sphi⟩ := hsp
  have hN := TreeK.htN_bd hl
  have hso : htChainOff l + htL l ≤ 132 := by rcases TreeK.layer_cases hl with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨F, hF⟩ : ∃ F, (s.getReg .x2).toNat = F + 128 := ⟨(s.getReg .x2).toNat - 128, by omega⟩
  have hx2 : s.getReg .x2 = BitVec.ofNat 64 (F + 128) := by rw [← hF, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hmb : MEMORY_BYTES = 16777216 := rfl
  rw [hF] at sp8 splo sphi
  have hsv8 : sv % 8 = 0 := by rcases hsv with rfl | ⟨rfl, _⟩ <;> (try simp only [slotA]) <;> omega
  have hsvh : sv + 704 ≤ 0x4000 := by rcases hsv with rfl | ⟨rfl, _⟩ <;> (try simp only [slotA]) <;> omega
  have hw : sv ≠ 0 → 0x2000 ≤ sv ∧ WDigs s ds (htL l) := by
    rcases hsv with rfl | ⟨rfl, h⟩
    · exact fun h => absurd rfl h
    · exact fun _ => ⟨by simp only [slotA]; omega, h⟩
  obtain ⟨t, a1, p1, r1, m1, R1, x24, S1, z1⟩ := TreeK.lfP_spec hT s hpc hx2 (by omega) (by omega) sphi ha0 ha1 ha2 ha3 ha4 ha5 ha6
  have I0 : TreeK.LeafInv E F l tree lf sv cb s 0 [] t := by
    refine ⟨by rw [p1, if_pos (by omega)], R1, rfl, x24, r1, m1.mono fun a ha => ?_, S1, fun _ h => absurd h (by omega), fun n h1 h2 h3 => z1 n (by omega) h2 h3,
      fun _ _ h => absurd h (by omega)⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha ⊢
    omega
  have loop := TreeK.seqM_run (TreeK.leafLoop_step hT cs ds s hl (by omega) (by omega) (by omega) sphi hsv8 hsvh hcb hcs hds hw hop.resolve_left) (htL l) 0 [] t (by omega) I0
  have hst : htL l * (710 + 19 * (htW l - 1)) ≤ 45000 := by rcases TreeK.layer_cases hl with rfl | rfl | rfl | rfl <;> decide
  have e : htLeafM l tree lf cs ds = seqM (TreeK.oneChainM l tree lf cs ds) (htL l) 0 >>= fun xs =>
      repHashM (htLeafExtra l) (wireWotsLeaf l tree lf (xs.map Prod.fst)) (wireWotsLeafRep l tree lf) >>= fun ans =>
        pure (merkleNodeOf (htLeafExtra l) ans, xs.map Prod.snd) := rfl
  rw [e]
  refine TreeK.steps_run (m := htL l * (710 + 19 * (htW l - 1)) + 65) a1 ?_ (by omega)
  refine VfCommonHelpers.SimRun.bind_flat loop ?_
  rintro u xs c ⟨I, hc⟩ _
  rw [List.nil_append] at I
  have tail := (TreeK.leafTail_spec hT s hl hfin (by omega) (by omega) (by omega) sphi hsvh (fun h => (hw h).1) hx2 xs u I).map
    (fun ans => (merkleNodeOf (htLeafExtra l) ans, xs.map Prod.snd))
  rw [map_eq_bind_pure_comp] at tail
  refine tail.conseq le_rfl ?_
  rintro v r c2 ⟨ans, ⟨q1, q2, q3, q4, q5, q6⟩, rfl⟩ _
  refine ⟨⟨q1, q2, q3.mono fun a ha => ?_⟩, q4, TreeK.merkle_lt (htLeafExtra l) ans, fun h0 c hc => ?_, ?_⟩
  · simp only [stk, hF, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha ⊢
    refine ⟨ha.1, ha.2.1, ha.2.2.1, by have := ha.2.2.2; omega⟩
  · have e : (xs.map Prod.snd).getD c 0 = (xs.getD c 0).2 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases xs[c]? <;> rfl
    rw [e]; exact q5 h0 c hc
  · exact TreeK.cost_mono (TreeK.cost_add (TreeK.cost_steps _ _) (TreeK.cost_add hc q6)) (by omega) (by omega)

end ShrincsGolfCandidate.S2795.Machine.Specs
