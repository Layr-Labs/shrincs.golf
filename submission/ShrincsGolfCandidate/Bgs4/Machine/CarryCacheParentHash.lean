import ShrincsGolfCandidate.Bgs4.Machine.CarryCacheParentQuery

namespace ShrincsGolfCandidate.Bgs4.Machine.CarryCache
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4 Scheme Wire TopCache
open Machine.Rv Machine.Base Machine.BuildTree Machine.Images CarryCacheData
set_option maxRecDepth 4000
set_option maxHeartbeats 800000
set_option Elab.async false

def parentClob : List Reg := [.x1,.x5,.x6,.x7,.x10,.x11,.x12,.x14,.x15,.x16,.x28,.x29]
def parentMem : List (Nat × Nat) := [(0x1000,0x1040),(0x1200,0x1220)]

structure ParentPost (s : MachineState) (t : MachineState) (ans : BitVec 256) (cost : ExecCost) : Prop where
  pc : t.pc = PC 197
  lo0 : t.getReg .x14 = nodeLo0 (merkleNodeOf ans)
  lo1 : t.getReg .x15 = nodeLo1 (merkleNodeOf ans)
  regs : RegsPreserved parentClob s t
  mem : MemEqOutside parentMem s t
  steps : cost.steps = 48
  cycles : cost.cycles = 180

theorem parent_hash_spec {image : Image} (lay : Layout image)
    (level i : Nat) (hl : level < 9) (hi : i < 2 ^ (8-level))
    (cache : Table) (s : MachineState) (hpc : s.pc = PC 164)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 i)
    (h23 : s.getReg .x23 = BitVec.ofNat 64 (2 ^ (8-level)))
    (h19 : s.getReg .x19 = BitVec.ofNat 64 level) (hc : CacheAt s cache) :
    SimRun image s (hQuery (wireH 3 0 i level (cache (level,2*i)) (cache (level,2*i+1))))
      48 (ParentPost s) := by
  have hn : 2 ^ (8-level) ≤ 256 := by
    exact Nat.pow_le_pow_right (n := 2) (show 0 < 2 by decide) (show 8-level ≤ 8 by omega)
  obtain ⟨hs,hpc',h5,h10,h11,h12,hr,hm⟩ := parent_setup lay _ i level hn hi s hpc h22 h23 h19
  have hec : fetch image (parentState s) = some (.base .ECALL) := by
    rw [CodeAt.fetch_at lay.codeAt 194 _ (show code[194]? = some 0x00000073#32 from rfl) _ hpc', decode_ecall]
  have hv : hashArgumentsValid (parentState s) = true :=
    hashArgumentsValid_of _ ADDR_HBUF ADDR_HOUT 1 h10 h11 h12 le_rfl
      (by decide) (by decide) (by decide) (by decide)
  have hred : CodeAt image (PC 195) hbtBlkRed56 := lay.slice 195 1 (by decide)
  have hcall : ∀ t, t.pc = PC 196 → Steps image t 1 1 ((t.setReg .x1 (PC 197)).setPC 0x1d18#64) := by
    intro t ht
    exact jal_step_of_word (w := 0xa51fe0ef#32) (off := 0x1fea50#21)
      (CodeAt.fetch_at lay.codeAt 196 _ rfl t ht) rfl ht (by decide) (by decide)
  have hh := hbtHashRed56_spec (base := base) (by decide) 194 lay.houtRed hred hcall
    (parentState s) hpc' hec h5 hv (parent_query level i hl hi cache s h22 h23 h19 hc) h12
  apply (SimRun.steps_then hs hh).conseq (by decide)
  rintro t ans cost ⟨c,⟨hp,h0,h1,_,_,hregs,hmem,hstep,hcyc⟩,_,rfl⟩ _
  refine ⟨hp,h0,h1,hr.trans hregs (by decide) (by decide),?_,?_,?_⟩
  · intro a ha
    rw [hmem a (fun rng h => ha rng (by simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl; simp [parentMem]))]
    exact hm a (fun rng h => ha rng (by simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl; simp [parentMem]))
  · simp only [ExecCost.add,hstep]
  · simp only [ExecCost.add,hcyc,blocks_wireH,ORACLE_QUERY_RISCV_CYCLES]

theorem ParentPost.cache {s t : MachineState} {ans : BitVec 256} {cost : ExecCost}
    (hp : ParentPost s t ans cost) {cache : Table} (hc : CacheAt s cache) : CacheAt t cache := by
  apply hc.of_mem
  intro i off _ hi ho
  apply hp.mem
  intro rng hr
  have ha := addr_nat hi (show off < 16 by rcases ho with rfl | rfl <;> decide)
  simp only [parentMem,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl <;> (dsimp only; omega)

end ShrincsGolfCandidate.Bgs4.Machine.CarryCache
