import ShrincsGolfCandidate.Bgs4.Machine.CarryCacheLeafStore

namespace ShrincsGolfCandidate.Bgs4.Machine.CarryCache
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4 Scheme Wire TopCache
open Machine.Rv Machine.Base Machine.BuildTree CarryCacheData
set_option maxRecDepth 4000
set_option maxHeartbeats 800000

structure LeavesPost (s : MachineState) (sp : Word) (rem : Nat)
    (t : MachineState) (cache : Table) (cost : ExecCost) : Prop where
  pc : t.pc = PC 161
  regs : RegsPreserved hbtBodyClob s t
  mem : MemEqOutside (workMem sp) s t
  cached : CacheAt t cache
  steps : cost.steps ≤ 55009 * rem
  cycles : cost.cycles ≤ 314009 * rem

theorem leafInput_of_pc (s : MachineState) (seed : BitVec 128) (sp : Word) (i : Nat)
    (hin : LeafInput (s.setPC (PC 10)) seed sp i) (hpc : s.pc = PC 10) : LeafInput s seed sp i :=
  ⟨hpc, hin.stack, hin.layer, hin.tree, hin.target, hin.ob, hin.idx, hin.len, hin.steps,
    hin.mode, hin.seed0, hin.seed1, hin.n⟩

theorem leaves_spec {image : Image} (lay : Layout image)
    (seed : BitVec 128) (sp : Word)
    (hal : sp.toNat % 8 = 0) (hlo : 0x6000 ≤ sp.toNat - 48) (hhi : sp.toNat ≤ MEMORY_BYTES)
    (hsp : 0x204000 ≤ sp.toNat - 8) :
    ∀ rem i cache (s : MachineState), i + rem = 512 → s.pc = leafNextPC i →
      LeafInput (s.setPC (PC 10)) seed sp i → s.getReg .x23 = 512#64 → CacheAt s cache →
      SimRun image s (TopCacheRows.row (fun i => merkleNodeOf <$> TopCacheScheme.cacheLeafM seed 3 0 i)
        0 rem i cache) (55009 * rem) (LeavesPost s sp rem) := by
  intro rem
  induction rem with
  | zero =>
    intro i cache s hsum hpc hin hn hc
    rw [TopCacheRows.row]
    apply (SimRun.of_steps_val cache (Steps.refl s)).conseq (by omega)
    rintro t out cost ⟨rfl, rfl, rfl⟩ _
    refine ⟨?_, RegsPreserved.refl _ _, (fun _ _ => rfl), hc, by simp, by simp⟩
    rw [hpc, leafNextPC, if_neg (by omega)]
  | succ rem ih =>
    intro i cache s hsum hpc hin hn hc
    have hi : i < 512 := by omega
    have hin' := leafInput_of_pc s seed sp i hin (by rw [hpc, leafNextPC, if_pos hi])
    have hs := leaf_store_spec lay seed sp i hi hal hlo hhi hsp cache s hin' hn hc
    have ht := SimRun.bind (m₂ := 55009 * rem)
      (P₂ := fun _ _ _ t cache cost => LeavesPost s sp rem t cache cost) hs
      (fun t cache' cost hp _ => by
        have hr := ih (i + 1) cache' t (by omega) hp.pc
          (hp.nextInput hin' (by omega)) (by rw [hp.regs .x23 (by decide), hn]) hp.cached
        apply hr.conseq le_rfl
        intro u cache'' c hpost _
        exact ⟨hpost.pc, hp.regs.trans hpost.regs (fun _ h => h) (fun _ h => h),
          hp.mem.trans hpost.mem, hpost.cached, hpost.steps, hpost.cycles⟩)
    rw [TopCacheRows.row]
    simp only [map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind] at ht ⊢
    apply ht.conseq (by omega)
    rintro t cache' cost ⟨u, mid, c1, c2, hp, _, hpost, _, rfl⟩ _
    exact ⟨hpost.pc, hpost.regs, hpost.mem, hpost.cached,
      by have := hp.steps; have := hpost.steps; simp only [ExecCost.add]; omega,
      by have := hp.cycles; have := hpost.cycles; simp only [ExecCost.add]; omega⟩

end ShrincsGolfCandidate.Bgs4.Machine.CarryCache
