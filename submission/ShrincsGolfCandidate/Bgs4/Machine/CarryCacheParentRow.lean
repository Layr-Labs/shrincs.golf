import ShrincsGolfCandidate.Bgs4.Machine.CarryCacheParentStep

namespace ShrincsGolfCandidate.Bgs4.Machine.CarryCache
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4 Scheme Wire TopCache
open Machine.Rv Machine.Base Machine.BuildTree Machine.Images CarryCacheData
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
set_option Elab.async false

def pairAction (i level : Nat) (left right : Node) : OracleComp HashSpec (BitVec 256) :=
  hQuery (wireH 3 0 i level left right)

structure ParentRowPost (s : MachineState) (rem : Nat)
    (t : MachineState) (cache : Table) (cost : ExecCost) : Prop where
  pc : t.pc = PC 206
  regs : RegsPreserved rowClob s t
  mem : MemEqOutside rowMem s t
  cached : CacheAt t cache
  steps : cost.steps = 57 * rem
  cycles : cost.cycles = 189 * rem

theorem parent_row_spec {image : Image} (lay : Layout image) (level : Nat) (hl : level < 9)
    (source : Table) :
    ∀ rem i cache (s : MachineState), i + rem = 2 ^ (8-level) →
      s.pc = parentNextPC (2^(8-level)) i →
      s.getReg .x22 = BitVec.ofNat 64 i →
      s.getReg .x23 = BitVec.ofNat 64 (2^(8-level)) →
      s.getReg .x19 = BitVec.ofNat 64 level →
      CacheAt s cache → (∀ j, cache (level,j) = source (level,j)) →
      SimRun image s (TopCacheRows.row (TopCacheRows.parentAction pairAction source level)
        (level+1) rem i cache) (57*rem) (ParentRowPost s rem) := by
  intro rem
  induction rem with
  | zero =>
    intro i cache s hsum hpc h22 h23 h19 hc he
    rw [TopCacheRows.row]
    apply (SimRun.of_steps_val cache (Steps.refl s)).conseq (by omega)
    rintro t out cost ⟨rfl,rfl,rfl⟩ _
    refine ⟨?_,RegsPreserved.refl _ _,(fun _ _ => rfl),hc,by simp,by simp⟩
    rw [hpc,parentNextPC,if_neg (by omega)]
  | succ rem ih =>
    intro i cache s hsum hpc h22 h23 h19 hc he
    have hi : i < 2^(8-level) := by omega
    have hh := parent_hash_spec lay level i hl hi cache s
      (by rw [hpc,parentNextPC,if_pos hi]) h22 h23 h19 hc
    have hs := parent_store_spec lay level i hl hi cache s
      (by rw [hpc,parentNextPC,if_pos hi]) h22 h23 h19 hc
    have ht := SimRun.bind (m₂ := 57*rem)
      (P₂ := fun _ _ _ t cache cost => ParentRowPost s rem t cache cost) hs
      (fun t cache' cost hp _ => by
        have hsame : ∀ j, cache' (level,j) = source (level,j) := by
          intro j
          exact (hp.unchanged j).trans (he j)
        have hr := ih (i+1) cache' t (by omega) hp.pc hp.idx
          (by rw [hp.regs .x23 (by decide),h23]) (by rw [hp.regs .x19 (by decide),h19]) hp.cached hsame
        apply hr.conseq le_rfl
        intro u cache'' c hp' _
        exact ⟨hp'.pc,hp.regs.trans hp'.regs (fun _ h => h) (fun _ h => h),
          hp.mem.trans hp'.mem,hp'.cached,hp'.steps,hp'.cycles⟩)
    rw [TopCacheRows.row]
    simp only [TopCacheRows.parentAction,pairAction,bind_assoc,pure_bind,he] at ht ⊢
    apply ht.conseq (by omega)
    rintro t cache' cost ⟨u,mid,c1,c2,hp,_,hp',_,rfl⟩ _
    exact ⟨hp'.pc,hp'.regs,hp'.mem,hp'.cached,
      by simp only [ExecCost.add,hp.steps,hp'.steps]; omega,
      by simp only [ExecCost.add,hp.cycles,hp'.cycles]; omega⟩

end ShrincsGolfCandidate.Bgs4.Machine.CarryCache
