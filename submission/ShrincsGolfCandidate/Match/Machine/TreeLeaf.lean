import ShrincsGolfCandidate.Match.Machine.TreeLeafFieldRun
import ShrincsGolfCandidate.Match.Machine.TreeLeafPos
import ShrincsGolfCandidate.Match.Machine.TreeLeafRun

/-! # Lane T1: `leaf_pos` and `ht_leaf` (cold VM) -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.S2769.Fold (foldA foldM)
open ShrincsGolfCandidate.S2769.Scheme.Fold (wireFoldLeaf foldChainM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2795.Machine.TreeT
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.VmHybrid

set_option maxRecDepth 8000

/-- `ht_leaf` (cold VM): all chains of one leaf and the leaf hash. With `sv ≠ 0` it also saves the values that the word `ds` opens. -/
theorem htLeaf_spec {image : Image} {E : TreeEnt} (hT : TreeAt image E)
    (hrf_lt : E.run_fold.toNat < SG_PC_COLD_BASE.toNat) (hhout_lt : E.hout_nodem.toNat < SG_PC_COLD_BASE.toNat)
    (s : MachineState) (hpc : s.pc = E.leaf_in)
    (l tree lf : Nat) (cs ds : List Nat) (cb : Word) (sv : Nat) (hl : l < 4) (hlf : lf < htN l) (hcb : CBuf cb)
    (hcs : CoefAt s cb cs) (hds : ∀ c, ds.getD c 0 < htW l) (hsv : sv = 0 ∨ sv = slotA (1 + htChainOff l) ∧ WDigs s ds (htL l))
    (hsp : StackOK s 160) (hsp_vm : VM_HI + 160 ≤ (s.getReg .x2).toNat) (hgp : s.getReg .x3 = 0x1000#64)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 lf) (ha3 : s.getReg .x13 = BitVec.ofNat 64 sv) (ha4 : s.getReg .x14 = BitVec.ofNat 64 (htL l))
    (ha5 : s.getReg .x15 = BitVec.ofNat 64 (htW l - 1)) (ha6 : s.getReg .x16 = cb) :
    HybridSimRun s (htLeafM l tree lf cs ds) 75000 (fun t r c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), if sv = 0 then (0, 0) else (sv, sv + 32 * htL l), stk s 160] ∧
      NodeRegs t .x10 .x11 .x12 r.1 ∧ InLeaf l r.1 ∧ (sv ≠ 0 → ∀ c < htL l, NodeAt t (BitVec.ofNat 64 (sv + 32 * c)) (r.2.getD c 0)) ∧
      Cost c 82200 (htL l * (htW l - 1) + 2)) := by
  obtain ⟨hL1, hL2, hW1, hW2, hA, -⟩ := TreeT.htL_bd hl
  obtain ⟨sp8, splo, sphi⟩ := hsp
  have hN := TreeT.htN_bd hl
  have hso : htChainOff l + htL l ≤ 132 := by rcases TreeT.layer_cases hl with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨rfl, _⟩ := hT.field.isSG
  obtain ⟨F, hF⟩ : ∃ F, (s.getReg .x2).toNat = F + 128 := ⟨(s.getReg .x2).toNat - 128, by omega⟩
  have hx2 : s.getReg .x2 = BitVec.ofNat 64 (F + 128) := by rw [← hF, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hmb : MEMORY_BYTES = 16777216 := rfl
  rw [hF] at sp8 splo sphi hsp_vm
  have hsv8 : sv % 8 = 0 := by rcases hsv with rfl | ⟨rfl, _⟩ <;> (try simp only [slotA]) <;> omega
  have hsvh : sv + 704 ≤ 0x3600 := by rcases hsv with rfl | ⟨rfl, _⟩ <;> (try simp only [slotA]) <;> omega
  have hw : sv ≠ 0 → 0x2000 ≤ sv ∧ WDigs s ds (htL l) := by
    rcases hsv with rfl | ⟨rfl, h⟩
    · exact fun h => absurd rfl h
    · exact fun _ => ⟨by simp only [slotA]; omega, h⟩
  obtain ⟨t, k1, hk1, a1, p1, r1, m1, R1, x24, S1, S2, z1⟩ := TreeT.lfP_spec hT s hpc hx2 hgp (by omega) (by omega) sphi ha0 ha1 ha2 ha3 ha4 ha5 ha6
  have I0 : TreeT.LeafInv E F l tree lf sv cb s 0 [] t := by
    refine ⟨by rw [p1, if_pos (by omega)], R1, rfl, x24, r1, m1.mono fun a ha => ?_, S1, S2, fun _ h => absurd h (by omega), fun n h1 h2 h3 => z1 n (by omega) h2 h3,
      fun _ _ h => absurd h (by omega), fun h => absurd h (by omega)⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha ⊢
    omega
  have step := TreeT.leafLoop_step (F := F) (l := l) (tree := tree) (lf := lf) (sv := sv) (cb := cb) hT hrf_lt cs ds s hl (by omega) (by omega) (by omega) sphi hsv8 hsvh hcb hcs hds hw
  let f1 : Nat → OracleComp HashSpec (Node × Node) := fun c => do
    let mid ← htChainM l tree lf c 0 (htW l - 1 - ds.getD c 0) (startOf cs lf c)
    let fin ← htChainM l tree lf c (htW l - 1 - ds.getD c 0) (ds.getD c 0) mid
    pure (fin, mid)
  let f2 : List Node → Nat → OracleComp HashSpec (Node × Node) := fun es c => do
    let mid ← foldChainM l tree lf c es 0 (htW l - 1 - ds.getD c 0) (startOf cs lf c)
    let fin ← foldChainM l tree lf c es (htW l - 1 - ds.getD c 0) (ds.getD c 0) mid
    pure (fin, mid)
  have e1 : ∀ c < foldA l, f1 c = TreeT.oneChainM l tree lf cs ds [] c := fun c hc => by simp only [f1, TreeT.oneChainM, TreeT.runM, if_pos hc]
  have e2 : ∀ es c, foldA l ≤ c → f2 es c = TreeT.oneChainM l tree lf cs ds es c := fun es c hc => by simp only [f2, TreeT.oneChainM, TreeT.runM, if_neg (Nat.not_lt.2 hc)]
  have loop1 := HybridSimRun.seqM_run' (f := f1) (I := TreeT.LeafInv E F l tree lf sv cb s) (N := foldA l) (m := 1810 + 2 * 32 + 21 * (htW l - 1))
    (K := 2030 + 2 * 32 + 23 * (htW l - 1)) (B := htW l - 1)
    (fun i xs t hi I => by rw [e1 i hi]; exact step i xs t (by omega) I [] (fun h => absurd h (by omega)) (Or.inl ⟨hi, rfl, rfl, rfl⟩)) (foldA l) 0 [] t (by omega) I0
  have e : htLeafM l tree lf cs ds = seqM f1 (foldA l) 0 >>= fun xs => seqM (f2 (xs.map Prod.fst)) 3 (foldA l) >>= fun ys =>
      hQuery (wireFoldLeaf l tree lf (ys.map Prod.fst)) >>= fun ans =>
        Scheme.Fold.leafFinM l tree lf ans >>= fun nd => pure (nd, (xs ++ ys).map Prod.snd) := rfl
  have num : foldA l * (1810 + 2 * 32 + 21 * (htW l - 1)) + (1810 + 2 * 221 + 26 * (htW l - 1) + 2 * (1810 + 2 * 46 + 26 * (htW l - 1))) ≤ 67500 ∧
      foldA l * (2030 + 2 * 32 + 23 * (htW l - 1)) + (2030 + 2 * 221 + 28 * (htW l - 1) + 2 * (2030 + 2 * 46 + 28 * (htW l - 1))) ≤ 74700 ∧
      foldA l * (htW l - 1) + (2 + 1) * (htW l - 1) = htL l * (htW l - 1) := by rcases TreeT.layer_cases hl with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨num1, num2, num3⟩ := num
  rw [e]
  refine HybridSimRun.steps_run (m := foldA l * (1810 + 2 * 32 + 21 * (htW l - 1)) + ((1810 + 2 * 221 + 26 * (htW l - 1) + 2 * (1810 + 2 * 46 + 26 * (htW l - 1))) + 2140)) a1 ?_ (by omega)
  refine loop1.bind_flat ?_
  rintro t1 ws c1 ⟨I1, hc1⟩ _
  rw [List.nil_append, Nat.zero_add] at I1
  have hes : (ws.map Prod.fst).take (foldA l) = ws.map Prod.fst := List.take_of_length_le (by rw [List.length_map, I1.len])
  have step2 : ∀ {r a b : Nat} i xs t, i < htL l → TreeT.LeafInv E F l tree lf sv cb s i xs t ∧ foldA l ≤ i ∧ (xs.map Prod.fst).take (foldA l) = ws.map Prod.fst → TreeT.Rt l i r a b →
      HybridSimRun t (f2 (ws.map Prod.fst) i) (1810 + 2 * r + a * (htW l - 1)) (fun u y c =>
        (TreeT.LeafInv E F l tree lf sv cb s (i + 1) (xs ++ [y]) u ∧ foldA l ≤ i + 1 ∧ ((xs ++ [y]).map Prod.fst).take (foldA l) = ws.map Prod.fst) ∧
        Cost c (2030 + 2 * r + b * (htW l - 1)) (htW l - 1)) := fun i xs t hi ⟨I, h1, h2⟩ hR => by
    rw [e2 _ i h1]
    refine (step i xs t hi I _ (fun _ => h2.symm) hR).conseq le_rfl ?_
    rintro u y c ⟨J, hc⟩ _
    exact ⟨⟨J, by omega, by rw [List.map_append, List.take_append_of_le_length (by rw [List.length_map, I.len]; exact h1), h2]⟩, hc⟩
  have loop2 := TreeT.hyb_seqM_run_first (f := f2 (ws.map Prod.fst)) (n := htL l)
    (I := fun i xs t => foldA l < i ∧ TreeT.LeafInv E F l tree lf sv cb s i xs t ∧ foldA l ≤ i ∧ (xs.map Prod.fst).take (foldA l) = ws.map Prod.fst)
    (m := 1810 + 2 * 46 + 26 * (htW l - 1)) (K := 2030 + 2 * 46 + 28 * (htW l - 1)) (B := htW l - 1) (m0 := 1810 + 2 * 221 + 26 * (htW l - 1)) (K0 := 2030 + 2 * 221 + 28 * (htW l - 1))
    (fun i xs t hi ⟨h0, I⟩ => (step2 i xs t hi I (Or.inr (Or.inr ⟨h0, rfl, rfl, rfl⟩))).conseq le_rfl (by rintro u y c ⟨J, hc⟩ _; exact ⟨⟨by omega, J⟩, hc⟩)) 2 (foldA l) ws t1 (by omega)
    ((step2 (foldA l) ws t1 (by omega) ⟨I1, le_rfl, hes⟩ (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))).conseq le_rfl (by rintro u y c ⟨J, hc⟩ _; exact ⟨⟨by omega, J⟩, hc⟩))
  refine loop2.bind_flat ?_
  rintro u ys c ⟨⟨-, I, -, -⟩, hc⟩ _
  have hys : (ws ++ ys).drop (foldA l) = ys := by rw [← I1.len, List.drop_left]
  have tail := (TreeT.leafTail_spec hT hhout_lt s hl (by omega) (by omega) (by omega) sphi hsvh (fun h => (hw h).1) hx2 (ws ++ ys) u I).map
    (fun nd => (nd, (ws ++ ys).map Prod.snd))
  rw [map_eq_bind_pure_comp, bind_assoc, hys] at tail
  refine tail.conseq le_rfl ?_
  rintro v r c2 ⟨nd, ⟨q1, q2, q3, q4, qi, q5, q6⟩, rfl⟩ _
  refine ⟨⟨q1, q2, q3.mono fun a ha => ?_⟩, q4, qi, fun h0 c hc => ?_, ?_⟩
  · simp only [stk, hF, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha ⊢
    refine ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, by have := ha.2.2.2.2; omega⟩
  · have e : ((ws ++ ys).map Prod.snd).getD c 0 = ((ws ++ ys).getD c 0).2 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases (ws ++ ys)[c]? <;> rfl
    rw [e]; exact q5 h0 c hc
  · have hdb := HtVer.dblN_le l
    have hmul : ORACLE_QUERY_RISCV_CYCLES * (0 + (c1.blocks + (c.blocks + c2.blocks))) =
        ORACLE_QUERY_RISCV_CYCLES * c1.blocks + ORACLE_QUERY_RISCV_CYCLES * c.blocks + ORACLE_QUERY_RISCV_CYCLES * c2.blocks := by ring
    unfold Cost at hc1 hc q6 ⊢
    simp only [ExecCost.add] at hc1 hc q6 ⊢
    omega

end ShrincsGolfCandidate.S2769.Machine
