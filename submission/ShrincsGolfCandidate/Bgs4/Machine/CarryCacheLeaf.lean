import ShrincsGolfCandidate.Bgs4.Machine.CarryCacheMem

namespace ShrincsGolfCandidate.Bgs4.Machine.CarryCache
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4 Scheme Wire TopCache
open Machine.Rv Machine.Base Machine.BuildTree CarryCacheData
set_option maxRecDepth 4000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

def leafMem (sp : Word) : List (Nat × Nat) :=
  [(0x1000, 0x11c0), (0x1200, 0x1220), (0x2800, 0x2980), (0x2a00, 0x2a10), (sp.toNat - 8, sp.toNat)]

structure LeafInput (s : MachineState) (seed : BitVec 128) (sp : Word) (i : Nat) : Prop where
  pc : s.pc = PC 10
  stack : s.getReg .x2 = sp - 48#64
  layer : s.getReg .x9 = 3#64
  tree : s.getReg .x18 = 0#64
  target : s.getReg .x20 = -1#64
  ob : s.getReg .x21 = 0#64
  idx : s.getReg .x22 = BitVec.ofNat 64 i
  len : s.getReg .x26 = 22#64
  steps : s.getReg .x27 = 42#64
  mode : s.getReg .x17 = 1#64
  seed0 : s.getMem 16#64 = seed.extractLsb' 0 64
  seed1 : s.getMem 24#64 = seed.extractLsb' 64 64
  n : s.getMem (htNAddr 3) = 416#64

structure LeafPost (s : MachineState) (sp : Word) (i : Nat)
    (t : MachineState) (ans : BitVec 256) (cost : ExecCost) : Prop where
  pc : t.pc = PC 152
  lo0 : t.getReg .x14 = nodeLo0 (merkleNodeOf ans)
  lo1 : t.getReg .x15 = nodeLo1 (merkleNodeOf ans)
  idx : t.getReg .x22 = BitVec.ofNat 64 i
  regs : RegsPreserved hbtBodyClob s t
  mem : MemEqOutside (leafMem sp) s t
  steps : cost.steps ≤ 55000
  cycles : cost.cycles ≤ 314000

theorem LeafPost.cache {s t : MachineState} {sp : Word} {i : Nat} {ans : BitVec 256} {cost : ExecCost}
    (hp : LeafPost s sp i t ans cost) (hsp : 0x204000 ≤ sp.toNat - 8)
    {cache : Table} (hc : CacheAt s cache) : CacheAt t cache := by
  apply hc.of_mem
  intro idx off h1 hi ho
  apply hp.mem
  intro rng hr
  simp only [leafMem, List.mem_cons, List.not_mem_nil, or_false] at hr
  have ha := addr_nat hi (show off < 16 by rcases ho with rfl | rfl <;> decide)
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)

theorem leaf_spec {image : Image} (lay : Layout image)
    (seed : BitVec 128) (sp : Word) (i : Nat) (hi : i < 512)
    (hal : sp.toNat % 8 = 0) (hlo : 0x6000 ≤ sp.toNat - 48) (hhi : sp.toNat ≤ MEMORY_BYTES)
    (s : MachineState) (hin : LeafInput s seed sp i) :
    SimRun image s (TopCacheScheme.cacheLeafM seed 3 0 i) 55000 (LeafPost s sp i) := by
  by_cases hp : i < htN 3
  · have hh := hbtLeaf_spec lay.leaf seed 3 0 i 0 0 none none sp (by decide) (by omega)
      (by simp) (by simp) hp hal hlo hhi s hin.pc hin.stack hin.layer hin.tree hin.target
      hin.ob hin.idx hin.len hin.steps hin.mode hin.seed0 hin.seed1 hin.n (by simp)
    have hm := hh.map Prod.fst
    rw [TopCacheScheme.cacheLeafM, if_pos hp]
    rw [map_eq_bind_pure_comp] at hm
    apply hm.conseq le_rfl
    rintro t ans cost ⟨res, ⟨hpc, _, h0, h1, _, _, hidx, _, _, hr, hmem, hnarr, _, hst, hcy⟩, rfl⟩ _
    refine ⟨hpc, h0, h1, hidx, hr, ?_, hst, ?_⟩
    · intro a ha
      by_cases hn : a.toNat < 0x3000 ∨ 0x46c0 ≤ a.toNat
      · exact hmem a hn ha
      · exact hnarr a (by omega) (by omega) (by simp)
    · exact hcy
  · rw [TopCacheScheme.cacheLeafM, if_neg hp]
    have hh := hbtPadLeaf_spec lay.leaf seed 3 0 i (by decide) (by omega) hp s hin.pc hin.layer
      hin.tree hin.idx hin.len hin.seed0 hin.seed1 hin.n
    apply hh.conseq (by decide)
    rintro t ans cost ⟨hpc, h0, h1, _, _, hidx, _, _, hr, hmem, hst, hcy⟩ _
    refine ⟨hpc, h0, h1, hidx, hr, ?_, by omega, by omega⟩
    intro a ha
    exact hmem a (fun rng hr => ha rng (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> simp [leafMem]))

end ShrincsGolfCandidate.Bgs4.Machine.CarryCache
