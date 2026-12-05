import ShrincsGolfCandidate.Bgs4.Machine.CarryCachedLayerCore
import ShrincsGolfCandidate.Bgs4.Machine.CarryCachedLayerFrame

namespace ShrincsGolfCandidate.Bgs4.Machine.CarryCachedLayer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4 Scheme Wire TopCache
open Machine.Rv Machine.Base Machine.BuildTree Machine.Images CarryCachedLayerData
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
set_option Elab.async false

structure CallInput (s : MachineState) (seed : BitVec 128) (leaf ob ab sI : Nat) (vf : Nat → Nat) : Prop where
  pc : s.pc = PC 257
  sp : s.getReg .x2 = SEL_BASE
  authbase : s.getReg .x8 = BitVec.ofNat 64 ab
  layer : s.getReg .x9 = 3#64
  tree : s.getReg .x18 = 0#64
  height : s.getReg .x19 = 9#64
  target : s.getReg .x20 = BitVec.ofNat 64 leaf
  otherbase : s.getReg .x21 = BitVec.ofNat 64 ob
  len : s.getReg .x26 = 22#64
  maxStep : s.getReg .x27 = 42#64
  seed0 : s.getMem 16#64 = seed.extractLsb' 0 64
  seed1 : s.getMem 24#64 = seed.extractLsb' 64 64
  n : s.getMem (htNAddr 3) = 416#64
  step1 : s.getMem (ADDR_CTRS+48#64) = BitVec.ofNat 64 sI
  digits : ∀ ci < htL 3, (s.getByte (ADDR_DIGITS+BitVec.ofNat 64 ci)).toNat = vf ci

theorem cached_layer_call {image : Image} (lay : Layout image)
    (seed : BitVec 128) (leaf ob ab sI : Nat) (vf : Nat → Nat) (cache : Table)
    (hf : leaf < 416) (hab : ab+9 ≤ N_NARR) (hsI : sI < htL 3)
    (hob : 11 < ob) (hsep : ob+htL 3-1 ≤ ab)
    (hv : ∀ ci < htL 3, vf ci ≤ htW 3-1)
    (hcm : ∀ h < 9, InMerkle ((TopCache.auth cache leaf).getD h 0))
    (s : MachineState) (hin : CallInput s seed leaf ob ab sI vf) (hc : CarryCache.CacheAt s cache) :
    SimRun image s (TopCacheScheme.cachedLayerM seed cache leaf vf) 55230
      (fun t res cost => HbtSkipPost s 3 ob ab sI 9 leaf t res.2 ∧ res.1 = (0,0) ∧
        CarryCache.CacheAt t cache ∧ cost.steps ≤ 55230 ∧ cost.cycles ≤ 314230) := by
  have hcfg : (∀ ci < htL 3, chainIdxNat 3 ob sI ci < N_NARR) ∧
      (∀ a b, a < htL 3 → b < htL 3 → chainIdxNat 3 ob sI a = chainIdxNat 3 ob sI b → a = b) ∧
      (∀ ci < htL 3, ∀ h < 9, chainIdxNat 3 ob sI ci ≠ ab+h) ∧ ob < 2^32 ∧ sI < 2^32 := by
    have hL := htL_le_24 3
    unfold N_NARR at hab ⊢
    refine ⟨fun ci hci => ?_,fun a b ha hb h => ?_,fun ci hci h hh => ?_,by omega,by omega⟩
    · unfold chainIdxNat; split_ifs <;> omega
    · unfold chainIdxNat at h; split_ifs at h <;> omega
    · unfold chainIdxNat; split_ifs <;> omega
  obtain ⟨hlt,hinj,hdisj,hob32,hsI32⟩ := hcfg
  obtain ⟨u,hpro,hpcu,hru,hmu,hstack,hsp,h22,_,hmode⟩ := layer_prologue
    (lay.slice 257 10 (by decide)) 9 (by decide) (by decide) s hin.pc
    (by rw [hin.sp]; decide) (by rw [hin.sp]; decide) (by rw [hin.sp]; decide) hin.height
  rw [hin.sp] at hmu hstack hsp
  have hpcu' : u.pc = PC 267 := by simpa only [PC,BitVec.add_assoc,bv_ofNat_add] using hpcu
  have hjf : fetch image u = some (.base (.JAL .x0 0x1ffbfc#21)) := by
    rw [CodeAt.fetch_at lay.codeAt 267 _ (show code[267]? = some 0xbfdff06f#32 from rfl) u hpcu']; rfl
  have hj := Steps.of_j0 hjf
  rw [hpcu',show PC 267+signExtend21 0x1ffbfc#21 = PC 10 by decide] at hj
  let v := u.setPC (PC 10)
  have hrv : RegsPreserved [.x2,.x17,.x22,.x23] s v := hru
  have hmv : MemEqOutside [(SEL_BASE.toNat-48,SEL_BASE.toNat)] s v := hmu
  have hhighpro : HighMemEqOutside (htBuildTreeMem SEL_BASE) s v :=
    (HighMemEqOutside.of_memEqOutside hmv).mono (fun r hr => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr; rcases hr with rfl
      exact ⟨_,by simp [htBuildTreeMem],le_rfl,le_rfl⟩)
  have hnarrpro : ∀ W, NarrEqExcept W s v := fun W =>
    NarrEqExcept.of_memEqOutside hmv (fun r hr => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr; rcases hr with rfl; right; decide)
  have hcv : CarryCache.CacheAt v cache := hc.of_mem (fun i off _ hi ho => by
    apply hmv
    intro rng hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr; rcases hr with rfl
    left
    rw [CarryCache.addr_nat hi (by rcases ho with rfl | rfl <;> decide)]
    change 2097152+16*i+off < 16775424
    rcases ho with rfl | rfl <;> omega)
  have hinput : CoreInput v seed leaf ob ab sI vf :=
    ⟨rfl,hsp,(hrv .x8 (by decide)).trans hin.authbase,(hrv .x9 (by decide)).trans hin.layer,
      (hrv .x18 (by decide)).trans hin.tree,(hrv .x20 (by decide)).trans hin.target,
      (hrv .x21 (by decide)).trans hin.otherbase,h22.trans hin.target,
      (hrv .x26 (by decide)).trans hin.len,(hrv .x27 (by decide)).trans hin.maxStep,hmode,
      (hhighpro.getMem_low (by decide) 16#64 (by decide)).trans hin.seed0,
      (hhighpro.getMem_low (by decide) 24#64 (by decide)).trans hin.seed1,
      (hhighpro.getMem_htN (by decide) 3 (by decide)).trans hin.n,
      (hhighpro.getMem_ctrs6 (by decide)).trans hin.step1,
      fun ci hci => by rw [hhighpro.getByte_digits (by decide) (by have := htL_le_24 3; omega)]; exact hin.digits ci hci⟩
  have hcore := cached_layer_core lay seed leaf ob ab sI vf cache hf hab hlt hinj hdisj hob32 hsI32 hv v hinput hcv
  have hfull := SimRun.bind (m₂ := 7) (ideal₂ := fun res => pure res)
    (P₂ := fun _ _ _ t res cost => HbtSkipPost s 3 ob ab sI 9 leaf t res.2 ∧ res.1 = (0,0) ∧
      CarryCache.CacheAt t cache ∧ cost = ⟨7,7,0,0⟩)
    (SimRun.steps_then (Steps.of_eq (hpro.trans hj) rfl rfl) hcore)
    (fun w res c ⟨c',⟨hp,hst,hcy⟩,_,hcost⟩ _ => by
      obtain ⟨t,hepi,hpct,hra,hspt,h22t,h23t,h24t,h25t,hrt,hmt⟩ := layer_epilogue lay SEL_BASE
        (by decide) (by decide) (by decide) w hp.pc (by rw [hp.regs .x2 (by decide),hinput.sp])
      have hstk : ∀ off ∈ ([0#64,8#64,16#64,24#64,32#64] : List Word),
          w.getMem (SEL_BASE-48#64+off) = u.getMem (SEL_BASE-48#64+off) := by
        intro off ho
        apply hp.high
        · simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
          rcases ho with rfl | rfl | rfl | rfl | rfl <;> decide
        · intro rng hr
          simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
          simp only [hbtLeafFineMem,List.mem_cons,List.not_mem_nil,or_false] at hr
          rcases ho with rfl | rfl | rfl | rfl | rfl <;>
            rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
      have hstk0 : w.getMem (SEL_BASE-48#64) = u.getMem (SEL_BASE-48#64) := by
        simpa only [BitVec.add_zero] using hstk 0#64 (by simp)
      apply (SimRun.of_steps_val res hepi).conseq le_rfl
      rintro t' out cost ⟨rfl,rfl,rfl⟩ _
      refine ⟨⟨by rw [hpct,hstk0,hstack.1],
        by rw [hrt .x17 (by decide),hp.regs .x17 (by decide),hinput.mode],?_,
        ⟨?_,?_⟩,by rw [hp.auth]; exact TopCache.auth_length _ _,hp.savedLength,?_,?_⟩,
        hp.root,hp.cached.of_mem (fun _ _ _ _ _ => hmt _),rfl⟩
      · intro r hr
        by_cases h1 : r = .x1; · subst r; rw [hra,hstk0,hstack.1]
        by_cases h2 : r = .x2; · subst r; exact hspt.trans hin.sp.symm
        by_cases h22 : r = .x22; · subst r; rw [h22t,hstk 8#64 (by simp),hstack.2.1]
        by_cases h23 : r = .x23; · subst r; rw [h23t,hstk 16#64 (by simp),hstack.2.2.1]
        by_cases h24 : r = .x24; · subst r; rw [h24t,hstk 24#64 (by simp),hstack.2.2.2.1]
        by_cases h25 : r = .x25; · subst r; rw [h25t,hstk 32#64 (by simp),hstack.2.2.2.2]
        have he : r ∉ ([.x1,.x2,.x22,.x23,.x24,.x25] : List Reg) := by simp [h1,h2,h22,h23,h24,h25]
        have hb : r ∉ layerClob := by
          simp only [layerClob,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,not_or]
          exact ⟨hbtBodyClob_of_htBuildTreeClob r hr h1 h2 h22 h23 h24 h25,h23⟩
        have h17 : r ≠ .x17 := fun h => hr (by subst r; decide)
        rw [hrt r he,hp.regs r hb,hrv r (by simp [h2,h17,h22,h23])]
      · rw [hin.sp]
        exact (hhighpro.trans (hp.high.mono (fine5_sub _))).trans (HighMemEqOutside.of_eq hmt)
      · exact ((hnarrpro _).trans (hp.narr.mono (fun j hj => ⟨by simp,hj⟩))).trans (NarrEqExcept.of_eq hmt)
      · intro ci hci
        have hn := hp.chains ci hci
        exact ⟨(hmt _).trans hn.1,(hmt _).trans hn.2.1,(hmt _).trans hn.2.2⟩
      · intro h hh
        have hn := hp.authNodes h hh
        exact ⟨⟨(hmt _).trans hn.1,(hmt _).trans hn.2.1,(hmt _).trans hn.2.2⟩,by rw [hp.auth]; exact hcm h hh⟩)
  rw [bind_pure] at hfull
  apply hfull.conseq le_rfl
  rintro t res c ⟨u',mid,c1,c2,⟨c',⟨hp,hst,hcy⟩,_,rfl⟩,_,⟨hp',hr,hc',rfl⟩,_,rfl⟩ _
  exact ⟨hp',hr,hc',by simp only [ExecCost.add]; omega,by simp only [ExecCost.add]; omega⟩

end ShrincsGolfCandidate.Bgs4.Machine.CarryCachedLayer
