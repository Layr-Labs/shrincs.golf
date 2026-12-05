import ShrincsGolfCandidate.Bgs4.Machine.CarryCacheParentHash

namespace ShrincsGolfCandidate.Bgs4.Machine.CarryCache
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4 Scheme Wire TopCache
open Machine.Rv Machine.Base Machine.BuildTree Machine.Images CarryCacheData
set_option maxRecDepth 4000
set_option maxHeartbeats 800000
set_option Elab.async false

def parentNextPC (n i : Nat) : Word := if i < n then PC 164 else PC 206
def rowClob : List Reg := parentClob ++ [.x22]
def rowMem : List (Nat × Nat) := parentMem ++ [(0x200000,0x204000)]

theorem parent_branch {image : Image} (lay : Layout image) (n i : Nat) (hn : n ≤ 256) (hi : i ≤ n)
    (s : MachineState) (hpc : s.pc = PC 205) (h22 : s.getReg .x22 = BitVec.ofNat 64 i)
    (h23 : s.getReg .x23 = BitVec.ofNat 64 n) : Steps image s 1 1 (s.setPC (parentNextPC n i)) := by
  have hf : fetch image s = some (.base (.BLTU .x22 .x23 0x1f5c#13)) := by
    rw [CodeAt.fetch_at lay.codeAt 205 _ (show code[205]? = some 0xf57b6ee3#32 from rfl) s hpc]
    rfl
  have hu : BitVec.ult (s.getReg .x22) (s.getReg .x23) = decide (i < n) := by
    rw [h22,h23,BitVec.ult,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]
  have hs : ordinaryStep s (.base (.BLTU .x22 .x23 0x1f5c#13)) = some (s.setPC (parentNextPC n i)) := by
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,hu,hpc,
      show PC 205 + 4#64 = PC 206 by decide,
      show PC 205 + signExtend13 0x1f5c#13 = PC 164 by decide,parentNextPC]
    by_cases h : i < n <;> simp [h, show PC 205 + 4#64 = PC 206 by decide]
  exact Steps.step hf hs (Steps.refl _)

structure ParentStored (s : MachineState) (level i : Nat) (input : Table)
    (t : MachineState) (cache : Table) (cost : ExecCost) : Prop where
  pc : t.pc = parentNextPC (2^(8-level)) (i+1)
  idx : t.getReg .x22 = BitVec.ofNat 64 (i+1)
  regs : RegsPreserved rowClob s t
  mem : MemEqOutside rowMem s t
  cached : CacheAt t cache
  unchanged : ∀ j, cache (level,j) = input (level,j)
  steps : cost.steps = 57
  cycles : cost.cycles = 189

theorem parent_store_spec {image : Image} (lay : Layout image)
    (level i : Nat) (hl : level < 9) (hi : i < 2 ^ (8-level))
    (cache : Table) (s : MachineState) (hpc : s.pc = PC 164)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 i)
    (h23 : s.getReg .x23 = BitVec.ofNat 64 (2 ^ (8-level)))
    (h19 : s.getReg .x19 = BitVec.ofNat 64 level) (hc : CacheAt s cache) :
    SimRun image s (do
      let ans ← hQuery (wireH 3 0 i level (cache (level,2*i)) (cache (level,2*i+1)))
      pure (Function.update cache (level+1,i) (merkleNodeOf ans))) 57 (ParentStored s level i cache) := by
  have hh := parent_hash_spec lay level i hl hi cache s hpc h22 h23 h19 hc
  have hn : 2 ^ (8-level) ≤ 256 := Nat.pow_le_pow_right (n := 2) (show 0 < 2 by decide) (show 8-level ≤ 8 by omega)
  refine (SimRun.bind (m₂ := 9)
    (P₂ := fun _ _ _ t out cost =>
      t.pc = parentNextPC (2^(8-level)) (i+1) ∧ t.getReg .x22 = BitVec.ofNat 64 (i+1) ∧
      RegsPreserved rowClob s t ∧ MemEqOutside rowMem s t ∧ CacheAt t out ∧ (∀ j, out (level,j) = cache (level,j)) ∧ cost = ⟨9,9,0,0⟩) hh ?_).conseq (by decide) ?_
  · intro t ans cost hp _
    obtain ⟨u,hs,hpc',hidx,hr,hc',hm⟩ := store_parent lay level i hl hi cache (merkleNodeOf ans) (merkle_hi ans) (inMerkle_merkleNodeOf ans)
      t hp.pc (by rw [hp.regs .x22 (by decide),h22])
      (by rw [hp.regs .x23 (by decide),h23]) hp.lo0 hp.lo1 (hp.cache hc)
    have hb := parent_branch lay _ (i+1) hn (by omega) u hpc' hidx
      (by rw [hr .x23 (by decide),hp.regs .x23 (by decide),h23])
    have hs' : Steps image t 9 9 (u.setPC (parentNextPC (2^(8-level)) (i+1))) :=
      Steps.of_eq (hs.trans hb) rfl rfl
    apply (SimRun.of_steps_val (Function.update cache (level+1,i) (merkleNodeOf ans)) hs').conseq le_rfl
    rintro v out c ⟨rfl,rfl,rfl⟩ _
    refine ⟨rfl,hidx,hp.regs.trans hr (by decide) (by decide),?_,hc',?_,rfl⟩
    · intro a ha
      change u.getMem a = s.getMem a
      rw [hm a (fun rng h => ha rng (List.mem_append_right _ h))]
      exact hp.mem a (fun rng h => ha rng (List.mem_append_left _ h))
    · intro j
      apply Function.update_of_ne
      intro he
      have := congrArg Prod.fst he
      simp only at this
      omega
  · rintro t out c ⟨u,ans,c1,c2,hp,_,⟨hpc',hidx,hr,hm,hc',hu,rfl⟩,_,rfl⟩ _
    exact ⟨hpc',hidx,hr,hm,hc',hu,by simp only [ExecCost.add,hp.steps],by simp only [ExecCost.add,hp.cycles]⟩

end ShrincsGolfCandidate.Bgs4.Machine.CarryCache
