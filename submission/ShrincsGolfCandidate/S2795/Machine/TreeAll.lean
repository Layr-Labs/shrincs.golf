import ShrincsGolfCandidate.S2795.Machine.TreeLeaf
import ShrincsGolfCandidate.S2795.Machine.TreeAllRun
import ShrincsGolfCandidate.S2795.Machine.Rod

/-! # Lane T2: `ht_tree` (keygen and sign) -/

namespace ShrincsGolfCandidate.S2795.Machine.Specs

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds

set_option maxRecDepth 8000

/-- Register value for an optional leaf: -1 if there is none. -/
def optReg (o : Option Nat) : Word := match o with | none => -1 | some x => BitVec.ofNat 64 x

/-- `ht_tree`: a whole tree up to the two children of its root. `pre` is the leaf that is already known (node at `ADDR_AUTH0`, coefficients
at `ADDR_COEF_B`), `opn` the leaf whose opened chain values are saved. -/
theorem htTree_spec {image : Image} {E : TreeEnt} (hT : TreeAt image E) (s : MachineState) (hpc : s.pc = E.ht_tree)
    (seed : BitVec 128) (l tree : Nat) (pre : Option Pre) (opn : Option Nat) (ds : List Nat) (heap m : Word) (hl : l < 4)
    (hheap : heap = ADDR_L3_HEAP ∨ heap = ADDR_HT_HEAP) (hm : MetaAt s m l) (hm8 : m.toNat % 8 = 0) (hmlo : (s.getReg .x2).toNat ≤ m.toNat)
    (hmhi : m.toNat + 128 ≤ MEMORY_BYTES) (hseed : SkSeedInMem s seed)
    (hpre : ∀ p, pre = some p → p.lf < htN l ∧ p.nd.toNat < CARRY_RADIX ∧ NodeAt s ADDR_AUTH0 p.nd ∧ CoefAt s ADDR_COEF_B p.coefs)
    (hopn : ∀ lf, opn = some lf → lf < htN l ∧ (∀ p, pre = some p → p.lf ≠ lf) ∧ WDigs s ds (htL l))
    (hds : ∀ c, ds.getD c 0 < htW l) (hsp : StackOK s 272)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree) (ha2 : s.getReg .x12 = heap)
    (ha3 : s.getReg .x13 = optReg (pre.map Pre.lf)) (ha4 : s.getReg .x14 = optReg opn) (ha5 : s.getReg .x15 = m)
    (hfin : LeafFinOk E l := by first | exact Or.inl (by decide) | exact Or.inr ⟨rfl, rfl⟩)
    (hopv : opn = none ∨ E.ht_leaf2 = E.ht_leaf + 0x104#64 := by first | exact Or.inl rfl | exact Or.inr (by decide)) :
    SimRun image s (htTreeM seed l tree pre ds) 62000000 (fun t r c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x4000, 0x40a0), (0x4100, 0x4228),
        if opn = none then (0, 0) else (slotA (1 + htChainOff l), slotA (1 + htChainOff (l + 1))),
        (heap.toNat + 64, heap.toNat + 64 * 2 ^ htHeight l), stk s 272] ∧
      HeapAt t heap l r.1 ∧ (∀ lf, opn = some lf → ∀ c < htL l, NodeAt t (BitVec.ofNat 64 (slotA (1 + htChainOff l + c))) ((r.2.getD lf []).getD c 0)) ∧
      Cost c 60000000 910000) := by
  obtain ⟨hs8, hslo, hshi⟩ := hsp
  have hmb : MEMORY_BYTES = 16777216 := rfl
  obtain ⟨F, hF⟩ : ∃ F, (s.getReg .x2).toNat = F + 112 := ⟨(s.getReg .x2).toNat - 112, by omega⟩
  have hx2 : s.getReg .x2 = BitVec.ofNat 64 (F + 112) := by rw [← hF, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hMe : BitVec.ofNat 64 m.toNat = m := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hHe : BitVec.ofNat 64 heap.toNat = heap := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hN := TreeT.htN_bd hl
  have hng : ∀ i < 1000, BitVec.ofNat 64 i ≠ optReg none := fun i hi e => by
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, show (optReg none).toNat = 18446744073709551615 from rfl] at this
    omega
  have C : TreeT.TreeCtx s F l tree heap.toNat m.toNat (optReg (pre.map Pre.lf)) (optReg opn) seed pre opn ds := by
    refine ⟨hl, by omega, by omega, by omega, hm8, by omega, hmhi, ?_, ?_, hseed, hpre, hopn, hds, fun i hi => ?_, fun g hg => ?_, fun i hi => ?_⟩
    · rcases hheap with rfl | rfl
      exacts [Or.inl rfl, Or.inr rfl]
    · rw [← hMe] at hm
      exact ⟨(congrArg s.getMem (BitVec.add_zero _).symm).trans (hm.get hl (i := 0) (by decide)), hm.get hl (i := 1) (by decide), hm.get hl (i := 3) (by decide),
        hm.get hl (i := 4) (by decide), hm.get hl (i := 13) (by decide), hm.get hl (i := 14) (by decide)⟩
    · cases pre with
      | none => exact ⟨fun h => absurd h (hng i hi), by rintro ⟨p, h, _⟩; cases h⟩
      | some p =>
        have hp := (hpre p rfl).1
        refine ⟨fun h => ⟨p, rfl, ?_⟩, ?_⟩
        · by_contra hne
          exact TreeT.ofNat_ne (by omega) (by omega) (Ne.symm hne) h
        · rintro ⟨q, h, rfl⟩; cases h; rfl
    · cases pre with
      | none =>
        refine ⟨fun h => ?_, by rintro ⟨p, h, _⟩; cases h⟩
        have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, show (optReg (Option.map Pre.lf none) >>> 2).toNat = 4611686018427387903 from rfl] at this
        omega
      | some p =>
        have hp := (hpre p rfl).1
        have e : optReg (Option.map Pre.lf (some p)) >>> 2 = BitVec.ofNat 64 (p.lf / 4) := TreeT.shr_ofNat p.lf 2 (by omega)
        rw [e]
        refine ⟨fun h => ⟨p, rfl, ?_⟩, ?_⟩
        · by_contra hne
          exact TreeT.ofNat_ne (by omega) (by omega) (Ne.symm hne) h
        · rintro ⟨q, h, rfl⟩; cases h; rfl
    · cases opn with
      | none => exact ⟨fun h => absurd h (hng i hi), by rintro ⟨⟩⟩
      | some lf =>
        have hp := (hopn lf rfl).1
        refine ⟨fun h => ?_, by rintro ⟨⟩; rfl⟩
        by_contra hne
        exact TreeT.ofNat_ne (by omega) (by omega) (fun e => hne (congrArg some e.symm)) h
  refine (TreeT.tree_run hT C hpc hx2 ha0 ha1 (ha2.trans hHe.symm) ha3 ha4 (ha5.trans hMe.symm) hfin hopv).conseq le_rfl ?_
  rintro t r c ⟨h1, h2, h3, h4⟩ _
  rw [hHe] at h2
  refine ⟨?_, h2, h3, h4⟩
  rw [stk, hF, show F + 112 - 272 = F - 160 by omega]
  exact h1

end ShrincsGolfCandidate.S2795.Machine.Specs
