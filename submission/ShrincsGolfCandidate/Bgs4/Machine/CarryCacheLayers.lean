import ShrincsGolfCandidate.Bgs4.Machine.CarryCacheRowLoop

namespace ShrincsGolfCandidate.Bgs4.Machine.CarryCache
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4 Scheme Wire TopCache
open Machine.Rv Machine.Base Machine.BuildTree Machine.Images CarryCacheData
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
set_option Elab.async false

def levelCount (level : Nat) : Nat := if level < 9 then 2^(8-level) else 0

theorem levelCount_next (level : Nat) (hl : level < 9) :
    2^(8-level)/2 = levelCount (level+1) := by
  interval_cases level <;> norm_num [levelCount]

structure LayersPost (s : MachineState) (rem : Nat)
    (t : MachineState) (cache : Table) (cost : ExecCost) : Prop where
  pc : t.pc = PC 209
  regs : RegsPreserved layersClob s t
  mem : MemEqOutside rowMem s t
  cached : CacheAt t cache
  steps : cost.steps ≤ 15000*rem
  cycles : cost.cycles ≤ 50000*rem

theorem layers_spec {image : Image} (lay : Layout image) :
    ∀ rem level cache (s : MachineState), level+rem = 9 →
      s.pc = nextRowPC (levelCount level) →
      s.getReg .x23 = BitVec.ofNat 64 (levelCount level) →
      s.getReg .x19 = BitVec.ofNat 64 level → CacheAt s cache →
      SimRun image s (TopCacheRows.layers pairAction 9 rem level cache)
        (15000*rem) (LayersPost s rem) := by
  intro rem
  induction rem with
  | zero =>
    intro level cache s hsum hpc h23 h19 hc
    rw [TopCacheRows.layers]
    apply (SimRun.of_steps_val cache (Steps.refl s)).conseq (by omega)
    rintro t out c ⟨rfl,rfl,rfl⟩ _
    refine ⟨?_,RegsPreserved.refl _ _,(fun _ _ => rfl),hc,by simp,by simp⟩
    have hl : level = 9 := by omega
    simpa [hl,levelCount,nextRowPC] using hpc
  | succ rem ih =>
    intro level cache s hsum hpc h23 h19 hc
    have hl : level < 9 := by omega
    have hs := row_loop_spec lay level hl cache s
      (by simpa [levelCount,hl,nextRowPC,Nat.two_pow_pos] using hpc)
      (by simpa [levelCount,hl] using h23) h19 hc
    have ht := SimRun.bind (m₂ := 15000*rem)
      (P₂ := fun _ _ _ t cache cost => LayersPost s rem t cache cost) hs
      (fun t cache' cost hp _ => by
        have hr := ih (level+1) cache' t (by omega)
          (by simpa only [levelCount_next level hl] using hp.pc)
          (by simpa only [levelCount_next level hl] using hp.count) hp.level hp.cached
        apply hr.conseq le_rfl
        intro u cache'' c hp' _
        exact ⟨hp'.pc,hp.regs.trans hp'.regs (fun _ h => h) (fun _ h => h),
          hp.mem.trans hp'.mem,hp'.cached,hp'.steps,hp'.cycles⟩)
    rw [TopCacheRows.layers]
    rw [show 9-(level+1) = 8-level by omega]
    apply ht.conseq (by omega)
    rintro t cache' c ⟨u,mid,c1,c2,hp,_,hp',_,rfl⟩ _
    exact ⟨hp'.pc,hp'.regs,hp'.mem,hp'.cached,
      by have := hp.steps; have := hp'.steps; simp only [ExecCost.add]; omega,
      by have := hp.cycles; have := hp'.cycles; simp only [ExecCost.add]; omega⟩

end ShrincsGolfCandidate.Bgs4.Machine.CarryCache
