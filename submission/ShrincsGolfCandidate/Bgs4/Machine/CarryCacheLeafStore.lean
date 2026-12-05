import ShrincsGolfCandidate.Bgs4.Machine.CarryCacheStore
import ShrincsGolfCandidate.Bgs4.Machine.CarryCacheLeaf

namespace ShrincsGolfCandidate.Bgs4.Machine.CarryCache
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4 Scheme Wire TopCache
open Machine.Rv Machine.Base Machine.BuildTree CarryCacheData
set_option maxRecDepth 4000
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false

def workMem (sp : Word) : List (Nat × Nat) := leafMem sp ++ [(0x200000, 0x204000)]
def leafNextPC (i : Nat) : Word := if i < 512 then PC 10 else PC 161

theorem leaf_branch {image : Image} (lay : Layout image) (i : Nat) (hi : i ≤ 512)
    (s : MachineState) (hpc : s.pc = PC 160) (hiReg : s.getReg .x22 = BitVec.ofNat 64 i)
    (hn : s.getReg .x23 = 512#64) : Steps image s 1 1 (s.setPC (leafNextPC i)) := by
  have hf : fetch image s = some (.base (.BLTU .x22 .x23 0x1da8#13)) := by
    rw [CodeAt.fetch_at lay.codeAt 160 _ (show code[160]? = some 0xdb7b64e3#32 from rfl) s hpc]
    rfl
  have hu : BitVec.ult (s.getReg .x22) (s.getReg .x23) = decide (i < 512) := by
    rw [hiReg, hn, BitVec.ult, bv_ofNat_toNat_of_lt (by omega)]
    rfl
  have hs : ordinaryStep s (.base (.BLTU .x22 .x23 0x1da8#13)) = some (s.setPC (leafNextPC i)) := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hu, hpc,
      show PC 160 + 4#64 = PC 161 by decide,
      show PC 160 + signExtend13 0x1da8#13 = PC 10 by decide, leafNextPC]
    by_cases h : i < 512 <;> simp [h, show PC 160 + 4#64 = PC 161 by decide]
  exact Steps.step hf hs (Steps.refl _)

structure LeafStored (s : MachineState) (sp : Word) (i : Nat)
    (t : MachineState) (cache : Table) (cost : ExecCost) : Prop where
  pc : t.pc = leafNextPC (i + 1)
  idx : t.getReg .x22 = BitVec.ofNat 64 (i + 1)
  regs : RegsPreserved hbtBodyClob s t
  mem : MemEqOutside (workMem sp) s t
  cached : CacheAt t cache
  steps : cost.steps ≤ 55009
  cycles : cost.cycles ≤ 314009

theorem leaf_store_spec {image : Image} (lay : Layout image)
    (seed : BitVec 128) (sp : Word) (i : Nat) (hi : i < 512)
    (hal : sp.toNat % 8 = 0) (hlo : 0x6000 ≤ sp.toNat - 48) (hhi : sp.toNat ≤ MEMORY_BYTES)
    (hsp : 0x204000 ≤ sp.toNat - 8) (cache : Table)
    (s : MachineState) (hin : LeafInput s seed sp i) (hn : s.getReg .x23 = 512#64) (hc : CacheAt s cache) :
    SimRun image s (do
      let ans ← TopCacheScheme.cacheLeafM seed 3 0 i
      pure (Function.update cache (0, i) (merkleNodeOf ans))) 55009 (LeafStored s sp i) := by
  have hleaf := leaf_spec lay seed sp i hi hal hlo hhi s hin
  refine (SimRun.bind (m₂ := 9)
    (P₂ := fun _ _ _ t cache cost =>
      t.pc = leafNextPC (i + 1) ∧ t.getReg .x22 = BitVec.ofNat 64 (i + 1) ∧
      RegsPreserved hbtBodyClob s t ∧ MemEqOutside (workMem sp) s t ∧ CacheAt t cache ∧
      cost = ⟨9,9,0,0⟩) hleaf ?_).conseq (by decide) ?_
  · intro t ans cost hp _
    obtain ⟨u, hs, hpc, hidx, hr, hc', hm⟩ := store_leaf lay i hi cache (merkleNodeOf ans) (merkle_hi ans) (inMerkle_merkleNodeOf ans)
      t hp.pc hp.idx hp.lo0 hp.lo1 (hp.cache hsp hc)
    have hbr := leaf_branch lay (i + 1) (by omega) u hpc hidx
      (by rw [hr .x23 (by decide), hp.regs .x23 (by decide), hn])
    have steps : Steps image t 9 9 (u.setPC (leafNextPC (i + 1))) :=
      Steps.of_eq (hs.trans hbr) rfl rfl
    apply (SimRun.of_steps_val (Function.update cache (0,i) (merkleNodeOf ans)) steps).conseq le_rfl
    rintro v out c ⟨rfl, rfl, rfl⟩ _
    refine ⟨rfl, hidx, ?_, ?_, hc', rfl⟩
    · exact hp.regs.trans (hr.mono (by decide)) (fun _ h => h) (fun _ h => h)
    · intro a ha
      change u.getMem a = s.getMem a
      rw [hm a (fun rng hr => ha rng (List.mem_append_right _ hr))]
      exact hp.mem a (fun rng hr => ha rng (List.mem_append_left _ hr))
  · rintro t out c ⟨u, ans, c1, c2, hp, _, ⟨hpc, hidx, hr, hm, hc', rfl⟩, _, rfl⟩ _
    exact ⟨hpc, hidx, hr, hm, hc', by have := hp.steps; simp only [ExecCost.add]; omega,
      by have := hp.cycles; simp only [ExecCost.add]; omega⟩

theorem LeafStored.nextInput {s t : MachineState} {seed : BitVec 128} {sp : Word}
    {i : Nat} {cache : Table} {cost : ExecCost} (hp : LeafStored s sp i t cache cost)
    (hin : LeafInput s seed sp i) (hsp : 0x6000 ≤ sp.toNat - 8) :
    LeafInput (t.setPC (PC 10)) seed sp (i + 1) := by
  have keep (a : Word) (ha : a.toNat < 0x1000 ∨ (0x2c00 ≤ a.toNat ∧ a.toNat < 0x3000)) :
      t.getMem a = s.getMem a := by
    apply hp.mem
    intro rng hr
    simp only [workMem, leafMem, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)
  exact ⟨rfl, (hp.regs .x2 (by decide)).trans hin.stack,
    (hp.regs .x9 (by decide)).trans hin.layer, (hp.regs .x18 (by decide)).trans hin.tree,
    (hp.regs .x20 (by decide)).trans hin.target, (hp.regs .x21 (by decide)).trans hin.ob,
    hp.idx, (hp.regs .x26 (by decide)).trans hin.len, (hp.regs .x27 (by decide)).trans hin.steps,
    (hp.regs .x17 (by decide)).trans hin.mode, (keep 16#64 (by decide)).trans hin.seed0,
    (keep 24#64 (by decide)).trans hin.seed1, (keep (htNAddr 3) (by decide)).trans hin.n⟩

end ShrincsGolfCandidate.Bgs4.Machine.CarryCache
