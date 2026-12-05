import ShrincsGolfCandidate.Bgs4.Machine.CarryCacheCore
import ShrincsGolfCandidate.Bgs4.Machine.CarryCacheFrame

namespace ShrincsGolfCandidate.Bgs4.Machine.CarryCache
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4 Scheme Wire TopCache
open Machine.Rv Machine.Base Machine.BuildTree Machine.Images CarryCacheData
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
set_option Elab.async false

def buildClob : List Reg := coreClob ++ [.x2,.x17]
def buildMem : List (Nat × Nat) := workMem SEL_BASE ++ [(SEL_BASE.toNat-48,SEL_BASE.toNat)]

structure BuildInput (s : MachineState) (seed : BitVec 128) : Prop where
  pc : s.pc = base
  sp : s.getReg .x2 = SEL_BASE
  layer : s.getReg .x9 = 3#64
  tree : s.getReg .x18 = 0#64
  height : s.getReg .x19 = 9#64
  target : s.getReg .x20 = -1#64
  ob : s.getReg .x21 = 0#64
  len : s.getReg .x26 = 22#64
  steps : s.getReg .x27 = 42#64
  seed0 : s.getMem 16#64 = seed.extractLsb' 0 64
  seed1 : s.getMem 24#64 = seed.extractLsb' 64 64
  n : s.getMem (htNAddr 3) = 416#64
  cached : CacheAt s (fun _ => 0)

structure BuildPost (s : MachineState) (t : MachineState) (cache : Table) (cost : ExecCost) : Prop where
  pc : t.pc = s.getReg .x1 &&& ~~~1#64
  sp : t.getReg .x2 = SEL_BASE
  regs : RegsPreserved buildClob s t
  mem : MemEqOutside buildMem s t
  cached : CacheAt t cache
  steps : cost.steps ≤ 31000000
  cycles : cost.cycles ≤ 163000000

theorem cache_build_spec {image : Image} (lay : Layout image) (seed : BitVec 128)
    (s : MachineState) (hin : BuildInput s seed) :
    SimRun image s (TopCacheScheme.buildTopRowsM seed) 31000000 (BuildPost s) := by
  have hcode : CodeAt image base hbtBlkPrologue := lay.slice 0 10 (by decide)
  obtain ⟨u,hs,hpc,hr,hm,hstack,hsp,h22,h23,h17⟩ := cache_prologue hcode 9 (by decide) (by decide)
    s hin.pc (by rw [hin.sp]; decide) (by rw [hin.sp]; decide) (by rw [hin.sp]; decide) hin.height
  rw [hin.sp] at hm hstack hsp
  have hkeep (a : Word) (ha : a.toNat < 0x6000) : u.getMem a = s.getMem a := by
    apply hm
    intro rng h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl
    left
    change a.toNat < 16775424
    omega
  have hcu : CacheAt u (fun _ => 0) := by
    apply hin.cached.of_mem
    intro i off _ hi ho
    apply hm
    intro rng h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl
    left
    rw [addr_nat hi (by rcases ho with rfl | rfl <;> decide)]
    change 2097152 + 16*i + off < 16775424
    rcases ho with rfl | rfl <;> omega
  have hinput : LeafInput u seed SEL_BASE 0 :=
    ⟨hpc,hsp,(hr .x9 (by decide)).trans hin.layer,(hr .x18 (by decide)).trans hin.tree,
      (hr .x20 (by decide)).trans hin.target,(hr .x21 (by decide)).trans hin.ob,h22,
      (hr .x26 (by decide)).trans hin.len,(hr .x27 (by decide)).trans hin.steps,h17,
      (hkeep 16#64 (by decide)).trans hin.seed0,(hkeep 24#64 (by decide)).trans hin.seed1,
      (hkeep (htNAddr 3) (by decide)).trans hin.n⟩
  have hcore := cache_core_spec lay seed SEL_BASE (by decide) (by decide) (by decide) (by decide) u hinput h23 hcu
  have hpref := SimRun.steps_then hs hcore
  have hfull := SimRun.bind (m₂ := 7) (ideal₂ := fun out => pure out)
    (P₂ := fun _ _ _ t cache cost =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x2 = SEL_BASE ∧
      RegsPreserved buildClob s t ∧ MemEqOutside buildMem s t ∧ CacheAt t cache ∧ cost = ⟨7,7,0,0⟩)
    hpref (fun t cache c ⟨c',hp,_,hcost⟩ _ => by
      obtain ⟨v,hepi,hpcv,hra,hspv,_,_,_,_,hrv,hmv⟩ := cache_epilogue lay SEL_BASE
        (by decide) (by decide) (by decide) t hp.pc (by rw [hp.regs .x2 (by decide),hsp])
      have hra' : t.getMem (SEL_BASE-48#64) = s.getReg .x1 := by
        rw [hp.mem (SEL_BASE-48#64) (by
          intro rng h
          simp only [workMem,leafMem,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at h
          rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
        exact hstack.1
      apply (SimRun.of_steps_val cache hepi).conseq le_rfl
      rintro w out cost ⟨rfl,rfl,rfl⟩ _
      refine ⟨by rw [hpcv,hra'],hspv,(hr.trans (c := buildClob) hp.regs (by decide) (by decide)).trans hrv (by decide) (by decide),?_,
        hp.cached.of_mem (fun _ _ _ _ _ => hmv _),rfl⟩
      intro a ha
      rw [hmv a,hp.mem a (fun rng h => ha rng (List.mem_append_left _ h))]
      exact hm a (fun rng h => ha rng (List.mem_append_right _ h)))
  rw [bind_pure] at hfull
  apply hfull.conseq (by decide)
  rintro t cache c ⟨u',mid,c1,c2,⟨c',hp,_,rfl⟩,_,⟨hpc',hsp',hr',hm',hc',rfl⟩,_,rfl⟩ _
  exact ⟨hpc',hsp',hr',hm',hc',by have := hp.steps; simp only [ExecCost.add]; omega,
    by have := hp.cycles; simp only [ExecCost.add]; omega⟩

end ShrincsGolfCandidate.Bgs4.Machine.CarryCache
