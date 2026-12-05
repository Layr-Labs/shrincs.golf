import ShrincsGolfCandidate.Bgs4.Machine.CarryCachedLayerLoop
import ShrincsGolfCandidate.Bgs4.Machine.BuildTreeSkip

namespace ShrincsGolfCandidate.Bgs4.Machine.CarryCachedLayer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4 Scheme Wire TopCache
open Machine.Rv Machine.Base Machine.BuildTree Machine.Images CarryCachedLayerData
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
set_option Elab.async false

def layerClob : List Reg := hbtBodyClob ++ [.x23]

structure CoreInput (s : MachineState) (seed : BitVec 128) (leaf ob ab sI : Nat) (vf : Nat → Nat) : Prop where
  pc : s.pc = PC 10
  sp : s.getReg .x2 = SEL_BASE-48#64
  authbase : s.getReg .x8 = BitVec.ofNat 64 ab
  layer : s.getReg .x9 = 3#64
  tree : s.getReg .x18 = 0#64
  target : s.getReg .x20 = BitVec.ofNat 64 leaf
  otherbase : s.getReg .x21 = BitVec.ofNat 64 ob
  leafidx : s.getReg .x22 = BitVec.ofNat 64 leaf
  len : s.getReg .x26 = 22#64
  maxStep : s.getReg .x27 = 42#64
  mode : s.getReg .x17 = 1#64
  seed0 : s.getMem 16#64 = seed.extractLsb' 0 64
  seed1 : s.getMem 24#64 = seed.extractLsb' 64 64
  n : s.getMem (htNAddr 3) = 416#64
  step1 : s.getMem (ADDR_CTRS+48#64) = BitVec.ofNat 64 sI
  digits : ∀ ci < htL 3, (s.getByte (ADDR_DIGITS+BitVec.ofNat 64 ci)).toNat = vf ci

structure CoreState (s : MachineState) (leaf ob ab sI : Nat) (cache : Table)
    (t : MachineState) (res : (Node × Node) × List Node × List Node) : Prop where
  pc : t.pc = PC 209
  root : res.1 = (0,0)
  auth : res.2.1 = TopCache.auth cache leaf
  savedLength : res.2.2.length = htL 3
  regs : RegsPreserved layerClob s t
  high : HighMemEqOutside (hbtLeafFineMem SEL_BASE) s t
  narr : NarrEqExcept (fun j => (∃ ci < htL 3, j = chainIdxNat 3 ob sI ci) ∨ (∃ h < 9, j = ab+h)) s t
  chains : ∀ ci < htL 3, NarrAt t (chainIdxNat 3 ob sI ci) (res.2.2.getD ci 0)
  authNodes : ∀ h < 9, NarrAt t (ab+h) (res.2.1.getD h 0)
  cached : CarryCache.CacheAt t cache

theorem cache_of_leaf_high {s t : MachineState} {cache : Table} (hc : CarryCache.CacheAt s cache)
    (hm : HighMemEqOutside (hbtLeafFineMem SEL_BASE) s t) : CarryCache.CacheAt t cache := by
  apply hc.of_mem
  intro i off _ hi ho
  have ha := CarryCache.addr_nat hi (show off < 16 by rcases ho with rfl | rfl <;> decide)
  apply hm
  · right; rw [ha]; omega
  · intro rng hr
    simp only [hbtLeafFineMem,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> (dsimp only; rw [ha])
    all_goals change _ < _ ∨ _ ≤ _
    all_goals norm_num [SEL_BASE]
    all_goals omega

theorem cached_layer_core {image : Image} (lay : Layout image)
    (seed : BitVec 128) (leaf ob ab sI : Nat) (vf : Nat → Nat) (cache : Table)
    (hf : leaf < 416) (hab : ab+9 ≤ N_NARR)
    (hlt : ∀ ci < htL 3, chainIdxNat 3 ob sI ci < N_NARR)
    (hinj : ∀ a b, a < htL 3 → b < htL 3 → chainIdxNat 3 ob sI a = chainIdxNat 3 ob sI b → a = b)
    (hdisj : ∀ ci < htL 3, ∀ h < 9, chainIdxNat 3 ob sI ci ≠ ab+h)
    (hob : ob < 2^32) (hsI : sI < 2^32) (hv : ∀ ci < htL 3, vf ci ≤ htW 3-1)
    (s : MachineState) (hin : CoreInput s seed leaf ob ab sI vf) (hc : CarryCache.CacheAt s cache) :
    SimRun image s (TopCacheScheme.cachedLayerM seed cache leaf vf) 55212
      (fun t res cost => CoreState s leaf ob ab sI cache t res ∧
        cost.steps ≤ 55212 ∧ cost.cycles ≤ 314212) := by
  have hleaf := hbtLeafSkip_spec lay.leaf seed 3 0 leaf ob sI vf SEL_BASE
    (by decide) rfl (by omega) hf (by decide) (by decide) (by decide) hlt hinj hob hsI hv
    s hin.pc hin.sp hin.layer hin.tree hin.target hin.otherbase hin.leafidx hin.len hin.maxStep hin.mode
    hin.seed0 hin.seed1 hin.n hin.step1 hin.digits
  have hs := SimRun.bind (m₂ := 212) (ideal₂ := fun saved => pure ((0,0),TopCache.auth cache leaf,saved))
    (P₂ := fun _ _ _ t res cost => CoreState s leaf ob ab sI cache t res ∧ cost = ⟨212,212,0,0⟩)
    hleaf (fun u saved cost ⟨⟨hpc,hlen,_,_,_,_,_,_,hr,hm,hn,hchains⟩,hst,hcy⟩ _ => by
      obtain ⟨t,hs,hpct,_,_,_,hrt,hmt,hnt,hauth,hct⟩ := copy_auth lay leaf ab (by omega) hab cache u hpc
        (by rw [hr .x20 (by decide),hin.target]) (by rw [hr .x8 (by decide),hin.authbase])
        (cache_of_leaf_high hc hm)
      apply (SimRun.of_steps_val ((0,0),TopCache.auth cache leaf,saved) hs).conseq le_rfl
      rintro v out c ⟨rfl,rfl,rfl⟩ _
      refine ⟨⟨hpct,rfl,rfl,hlen,hr.trans hrt (by decide) (by decide),
        hm.trans (hmt.mono (by simp)),
        (hn.mono (fun _ h => Or.inl h)).trans (hnt.mono (fun _ h => Or.inr h)),?_,hauth,hct⟩,rfl⟩
      intro ci hci
      apply hnt.narrAt (hlt ci hci) _ (hchains ci hci)
      rintro ⟨h,hh,he⟩
      exact hdisj ci hci h hh he)
  unfold TopCacheScheme.cachedLayerM
  apply hs.conseq le_rfl
  rintro t res cost ⟨u,saved,c1,c2,⟨_,hst,hcy⟩,_,⟨hp,rfl⟩,_,rfl⟩ _
  exact ⟨hp,by simp only [ExecCost.add]; omega,by simp only [ExecCost.add]; omega⟩

end ShrincsGolfCandidate.Bgs4.Machine.CarryCachedLayer
