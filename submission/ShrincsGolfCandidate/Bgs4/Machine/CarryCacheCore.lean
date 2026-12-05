import ShrincsGolfCandidate.Bgs4.Machine.CarryCacheLayers
import ShrincsGolfCandidate.Bgs4.Machine.CarryCacheLeaves

namespace ShrincsGolfCandidate.Bgs4.Machine.CarryCache
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4 Scheme Wire TopCache
open Machine.Rv Machine.Base Machine.BuildTree Machine.Images CarryCacheData
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
set_option Elab.async false

def coreClob : List Reg := hbtBodyClob ++ [.x19,.x23]

structure CorePost (s : MachineState) (sp : Word)
    (t : MachineState) (cache : Table) (cost : ExecCost) : Prop where
  pc : t.pc = PC 209
  regs : RegsPreserved coreClob s t
  mem : MemEqOutside (workMem sp) s t
  cached : CacheAt t cache
  steps : cost.steps ≤ 30000000
  cycles : cost.cycles ≤ 162000000

theorem cache_core_spec {image : Image} (lay : Layout image)
    (seed : BitVec 128) (sp : Word)
    (hal : sp.toNat % 8 = 0) (hlo : 0x6000 ≤ sp.toNat-48) (hhi : sp.toNat ≤ MEMORY_BYTES)
    (hsp : 0x204000 ≤ sp.toNat-8)
    (s : MachineState) (hin : LeafInput s seed sp 0) (hn : s.getReg .x23 = 512#64)
    (hc : CacheAt s (fun _ => 0)) :
    SimRun image s (TopCacheScheme.buildTopRowsM seed) 30000000 (CorePost s sp) := by
  have hleaf := leaves_spec lay seed sp hal hlo hhi hsp 512 0 (fun _ => 0) s (by decide)
    (by simpa [leafNextPC] using hin.pc)
    ⟨rfl,hin.stack,hin.layer,hin.tree,hin.target,hin.ob,hin.idx,hin.len,hin.steps,hin.mode,hin.seed0,hin.seed1,hin.n⟩ hn hc
  have hs := SimRun.bind (m₂ := 2+15000*9)
    (P₂ := fun _ _ _ t cache cost =>
      t.pc = PC 209 ∧ RegsPreserved coreClob s t ∧ MemEqOutside (workMem sp) s t ∧
      CacheAt t cache ∧ cost.steps ≤ 2+15000*9 ∧ cost.cycles ≤ 2+50000*9) hleaf
    (fun t cache cost hp _ => by
      obtain ⟨u,hinit,hpc,h23,h19,hr,hm⟩ := layers_init lay t hp.pc
      have hcu : CacheAt u cache := hp.cached.of_mem (fun _ _ _ _ _ => hm _)
      have hl := layers_spec lay 9 0 cache u (by decide) hpc h23 h19 hcu
      apply (SimRun.steps_then hinit hl).conseq le_rfl
      rintro v out c ⟨c',hp',_,rfl⟩ _
      refine ⟨hp'.pc,(hp.regs.trans (c := coreClob) hr (by decide) (by decide)).trans hp'.regs (by decide) (by decide),?_,
        hp'.cached,by have := hp'.steps; simp only [ExecCost.add]; omega,
        by have := hp'.cycles; simp only [ExecCost.add]; omega⟩
      intro a ha
      have hrowmem : ∀ rng ∈ rowMem, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat := by
        intro rng h
        simp only [rowMem,parentMem,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl | rfl | rfl
        · have hh := ha (0x1000,0x11c0) (by simp [workMem,leafMem])
          dsimp only at hh ⊢; omega
        · exact ha _ (by simp [workMem,leafMem])
        · exact ha _ (by simp [workMem,leafMem])
      rw [hp'.mem a hrowmem,hm a]
      exact hp.mem a ha)
  rw [TopCacheScheme.buildTopRowsM_def,TopCacheRows.buildRows]
  change SimRun image s _ 30000000 (CorePost s sp)
  apply hs.conseq (by decide)
  rintro t cache cost ⟨u,mid,c1,c2,hp,_,⟨hpc,hr,hm,hc',hst,hcy⟩,_,rfl⟩ _
  exact ⟨hpc,hr,hm,hc',by have := hp.steps; simp only [ExecCost.add]; omega,
    by have := hp.cycles; simp only [ExecCost.add]; omega⟩

end ShrincsGolfCandidate.Bgs4.Machine.CarryCache
