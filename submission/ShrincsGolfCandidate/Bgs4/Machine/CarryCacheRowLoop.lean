import ShrincsGolfCandidate.Bgs4.Machine.CarryCacheParentRow
import ShrincsGolfCandidate.Bgs4.Machine.CarryCacheRowControl

namespace ShrincsGolfCandidate.Bgs4.Machine.CarryCache
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4 Scheme Wire TopCache
open Machine.Rv Machine.Base Machine.BuildTree Machine.Images CarryCacheData
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
set_option Elab.async false

def layersClob : List Reg := rowClob ++ [.x19,.x23]

structure RowDone (s : MachineState) (level : Nat)
    (t : MachineState) (cache : Table) (cost : ExecCost) : Prop where
  pc : t.pc = nextRowPC (2^(8-level)/2)
  count : t.getReg .x23 = BitVec.ofNat 64 (2^(8-level)/2)
  level : t.getReg .x19 = BitVec.ofNat 64 (level+1)
  regs : RegsPreserved layersClob s t
  mem : MemEqOutside rowMem s t
  cached : CacheAt t cache
  steps : cost.steps ≤ 15000
  cycles : cost.cycles ≤ 50000

theorem row_loop_spec {image : Image} (lay : Layout image)
    (level : Nat) (hl : level < 9) (cache : Table) (s : MachineState)
    (hpc : s.pc = PC 163) (h23 : s.getReg .x23 = BitVec.ofNat 64 (2^(8-level)))
    (h19 : s.getReg .x19 = BitVec.ofNat 64 level) (hc : CacheAt s cache) :
    SimRun image s (TopCacheRows.row (TopCacheRows.parentAction pairAction cache level)
      (level+1) (2^(8-level)) 0 cache) 15000 (RowDone s level) := by
  have hn : 2^(8-level) ≤ 256 := Nat.pow_le_pow_right (n := 2) (show 0 < 2 by decide) (show 8-level ≤ 8 by omega)
  obtain ⟨u,hs,hpcu,h22u,hru,hmu⟩ := row_init lay s hpc
  have hcu : CacheAt u cache := hc.of_mem (fun _ _ _ _ _ => hmu _)
  have hrow := parent_row_spec lay level hl cache (2^(8-level)) 0 cache u (by omega)
    (by rw [hpcu,parentNextPC,if_pos (Nat.two_pow_pos _)]) h22u
    (by rw [hru .x23 (by decide),h23]) (by rw [hru .x19 (by decide),h19]) hcu (fun _ => rfl)
  have hfull := (SimRun.steps_then hs hrow).bind (m₂ := 3)
    (ideal₂ := fun out => pure out)
    (P₂ := fun _ _ _ t cache cost =>
      t.pc = nextRowPC (2^(8-level)/2) ∧
      t.getReg .x23 = BitVec.ofNat 64 (2^(8-level)/2) ∧
      t.getReg .x19 = BitVec.ofNat 64 (level+1) ∧
      RegsPreserved layersClob s t ∧ MemEqOutside rowMem s t ∧ CacheAt t cache ∧ cost = ⟨3,3,0,0⟩)
    (fun t out c ⟨c',hp,_,hcost⟩ _ => by
      obtain ⟨v,hadv,hpcv,h23v,h19v,hrv,hmv⟩ := row_advance lay (2^(8-level)) level hn t hp.pc
        (by rw [hp.regs .x23 (by decide),hru .x23 (by decide),h23])
        (by rw [hp.regs .x19 (by decide),hru .x19 (by decide),h19])
      apply (SimRun.of_steps_val out hadv).conseq le_rfl
      rintro w out' c'' ⟨rfl,rfl,rfl⟩ _
      refine ⟨hpcv,h23v,h19v,(hru.trans (c := rowClob) hp.regs (by decide) (by decide)).trans hrv (by decide) (by decide),?_,
        hp.cached.of_mem (fun _ _ _ _ _ => hmv _),rfl⟩
      intro a ha
      rw [hmv a,hp.mem a ha,hmu a])
  rw [bind_pure] at hfull
  apply hfull.conseq (by omega)
  rintro t out c ⟨u',mid,c1,c2,⟨c',hp,_,rfl⟩,_,⟨hpc',hn',hl',hr,hm,hc',rfl⟩,_,rfl⟩ _
  refine ⟨hpc',hn',hl',hr,hm,hc',?_,?_⟩
  · simp only [ExecCost.add,hp.steps]; omega
  · simp only [ExecCost.add,hp.cycles]; omega

end ShrincsGolfCandidate.Bgs4.Machine.CarryCache
