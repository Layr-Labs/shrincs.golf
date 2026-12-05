import ShrincsGolfCandidate.Bgs4.CarryMachine.Layouts
import ShrincsGolfCandidate.Bgs4.CarryMachine.SignStart

namespace ShrincsGolfCandidate.Bgs4.CarryMachine.CacheEntry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4 Scheme Wire
open Machine.Rv Machine.Base Machine.BuildTree Machine.CodebookHelpers Machine.TablesAndCtrs
open CarryMachine.Images CarryMachine.SignStart
abbrev PC (i : Nat) : Word := 0x2fb8#64 + BitVec.ofNat 64 (4*i)
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
set_option Elab.async false

def block (i n : Nat) : List (BitVec 32) := (Machine.CarryCacheData.code.drop i).take n
shrincs_block preSym := symRun {} (block 257 2) 0x1000#64 6
shrincs_block postSym := symRun {} (block 260 10) 0x1000#64 14

def mem : List (Nat × Nat) := Machine.CarryCache.buildMem ++ [(0x1400,0x1600)]

structure Post (s t : MachineState) (cache : TopCache.Table) (cost : ExecCost) : Prop where
  pc : t.pc = s.getReg .x1 &&& ~~~1#64
  sp : t.getReg .x2 = SEL_BASE
  dp : BgsDpTableAt t
  cached : Machine.CarryCache.CacheAt t cache
  mem : MemEqOutside mem s t
  steps : cost.steps ≤ 31016000
  cycles : cost.cycles ≤ 163016000

theorem entry (seed : BitVec 128) (s : MachineState) (hpc : s.pc = PC 257)
    (hsp : s.getReg .x2 = SEL_BASE) (hcc : CCapTableAt s)
    (hseed0 : s.getMem 16#64 = seed.extractLsb' 0 64)
    (hseed1 : s.getMem 24#64 = seed.extractLsb' 64 64)
    (hN : s.getMem (htNAddr 3) = 416#64)
    (hcache : Machine.CarryCache.CacheAt s (fun _ => 0)) :
    SimRun signImage s (TopCacheScheme.buildTopRowsM seed) 31016000 (Post s) := by
  have hob : preSym.res.obligs s := by
    simp only [Result.obligs,preSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,hsp]; decide
  have hs1 := symRun_reloc preSym (show allPcIndep (block 257 2) = true from rfl)
    (CarryMachine.Layouts.cache.slice 257 2 (by decide)) s hpc hob
  set u := preSym.res.st.toState s (preSym.res.pc.eval s+(PC 257-0x1000#64))
  have hpu : u.pc = PC 259 := by change 0x1008#64+(PC 257-0x1000#64)=PC 259; decide
  have hsu : u.getReg .x2 = SEL_BASE-8#64 := by
    simp only [u,SymState.toState_getReg,preSym.res,RegFile.get,E.eval,BinOp.eval,hsp]; rfl
  have hmu : ∀ a, u.getMem a = if a = SEL_BASE-8#64 then s.getReg .x1 else s.getMem a := by
    intro a
    simp only [u,SymState.toState_getMem,preSym.res,memEval,Addr.eval,E.eval,BinOp.eval,hsp]
    rfl
  have hj : Steps signImage u 1 1 ((u.setReg .x1 (PC 260)).setPC Machine.AutoLayout.SG_PC_bgs_build_dp) :=
    Machine.BgsTree.Steps.of_jal_ra_code CarryMachine.Layouts.cache.codeAt 259 0xcd4fe0ef#32 _ rfl rfl _ _ rfl (by decide) u hpu
  set v := (u.setReg .x1 (PC 260)).setPC Machine.AutoLayout.SG_PC_bgs_build_dp
  have hmv : ∀ a, v.getMem a = if a = SEL_BASE-8#64 then s.getReg .x1 else s.getMem a := hmu
  have hcv : CCapTableAt v := by
    intro j hj
    rw [← hcc j hj]
    apply getByte_of_getMem
    rw [hmv,if_neg]
    intro he
    have ha : (alignToDword (ADDR_CCAP+BitVec.ofNat 64 j)).toNat = 0x1320 := by
      rw [alignToDword_toNat]
      simp only [ADDR_CCAP,BitVec.toNat_add,BitVec.toNat_ofNat]
      omega
    have hn := congrArg BitVec.toNat he
    rw [ha] at hn
    change 4896 = 16775464 at hn
    omega
  obtain ⟨k,c,w,hk,hc,hdp,hpw,htab,hrw,hmw⟩ :=
    bgsBuildDp_spec CarryMachine.CodeAt.codeAt_bgsBuildDp_sign v rfl hcv
  have hpw' : w.pc = PC 260 := by
    rw [hpw]
    change (PC 260 &&& ~~~1#64)=PC 260; decide
  have hsw : w.getReg .x2 = SEL_BASE-8#64 := (hrw .x2 (by decide)).trans hsu
  have hmwkeep (a : Word) (ha : a.toNat < 0x1400 ∨ 0x1600 ≤ a.toNat) :
      w.getMem a = if a = SEL_BASE-8#64 then s.getReg .x1 else s.getMem a := by
    rw [hmw a (by intro rng hr; simp [bgsBuildDpMem] at hr; subst rng; exact ha),hmv]
  have hstack : w.getMem (SEL_BASE-8#64) = s.getReg .x1 := by rw [hmwkeep _ (by right; decide),if_pos rfl]
  have hop : postSym.res.obligs w := by
    simp only [Result.obligs,postSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,hsw]; decide
  have hs2 := symRun_reloc postSym (show allPcIndep (block 260 10) = true from rfl)
    (CarryMachine.Layouts.cache.slice 260 10 (by decide)) w hpw' hop
  set x := postSym.res.st.toState w (postSym.res.pc.eval w+(PC 260-0x1000#64))
  have hpx : x.pc = PC 270 := by change 0x1028#64+(PC 260-0x1000#64)=PC 270; decide
  have hmx : ∀ a, x.getMem a = w.getMem a :=
    SymState.memEq_of_nil (show postSym.res.st.mem = [] from rfl) w _
  have hax : x.getReg .x1 = s.getReg .x1 := by
    simp only [x,SymState.toState_getReg,postSym.res,RegFile.get,E.eval,BinOp.eval,hsw]
    exact hstack
  have hxs : x.getReg .x2 = SEL_BASE := by
    simp only [x,SymState.toState_getReg,postSym.res,RegFile.get,E.eval,BinOp.eval,hsw]; rfl
  have hfj : fetch signImage x = some (.base (.JAL .x0 0x1ffbc8#21)) := by
    rw [CodeAt.fetch_at CarryMachine.Layouts.cache.codeAt 270 _ (show Machine.CarryCacheData.code[270]? = some 0xbc9ff06f#32 from rfl) x hpx]; rfl
  have hj2 : Steps signImage x 1 1 (x.setPC Machine.CarryCacheData.base) := by
    have hh := Steps.of_j0 hfj
    rwa [hpx,show PC 270+signExtend21 0x1ffbc8#21=Machine.CarryCacheData.base by decide] at hh
  set y := x.setPC Machine.CarryCacheData.base
  have hmy : ∀ a, y.getMem a = w.getMem a := hmx
  have hkeep (a : Word) (ha : a.toNat < 0x1400 ∨ 0x1600 ≤ a.toNat)
      (hne : a ≠ SEL_BASE-8#64) : y.getMem a = s.getMem a := by
    rw [hmy,hmwkeep a ha,if_neg hne]
  have hcy : Machine.CarryCache.CacheAt y (fun _ => 0) := by
    apply hcache.of_mem
    intro i off hlo hi ho
    apply hkeep
    · right; rw [Machine.CarryCache.addr_nat hi (by rcases ho with rfl | rfl <;> decide)]; omega
    · intro he
      have hn := congrArg BitVec.toNat he
      rw [Machine.CarryCache.addr_nat hi (by rcases ho with rfl | rfl <;> decide)] at hn
      change 2097152+16*i+off=16775464 at hn
      rcases ho with rfl | rfl <;> omega
  have hin : Machine.CarryCache.BuildInput y seed := by
    refine ⟨rfl,hxs,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,hcy⟩
    all_goals try { rfl }
    · exact (hkeep _ (by left; decide) (by decide)).trans hseed0
    · exact (hkeep _ (by left; decide) (by decide)).trans hseed1
    · exact (hkeep _ (by right; decide) (by decide)).trans hN
  have hb := Machine.CarryCache.cache_build_spec CarryMachine.Layouts.cache seed y hin
  have hpref : Steps signImage s (14+k) (14+c) y :=
    Steps.of_eq (hs1.trans (hj.trans (hdp.trans (hs2.trans hj2)))) (by simp [preSym.res,postSym.res]; omega)
      (by simp [preSym.res,postSym.res]; omega)
  apply (SimRun.steps_then hpref hb).conseq (by omega)
  rintro t cache cost ⟨c',hp,_,rfl⟩ _
  refine ⟨by rw [hp.pc]; change x.getReg .x1 &&& ~~~1#64 = _; rw [hax],hp.sp,?_,hp.cached,?_,
    by have := hp.steps; simp only [ExecCost.add]; omega,by have := hp.cycles; simp only [ExecCost.add]; omega⟩
  · intro m hm7 rem hrem
    rw [← htab m hm7 rem hrem]
    apply congrArg BitVec.toNat
    apply getHalfword_of_getMem
    rw [hp.mem _ ?_,hmy]
    intro rng hr
    simp only [Machine.CarryCache.buildMem,Machine.CarryCache.workMem,Machine.CarryCache.leafMem,
      List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hr
    have ha : (alignToDword (ADDR_DP+BitVec.ofNat 64 (64*m+2*rem))).toNat = 0x1400+(64*m+2*rem)/8*8 := by
      rw [alignToDword_toNat]
      simp only [ADDR_DP,BitVec.toNat_add,BitVec.toNat_ofNat]
      have : rem ≤ 16 := hrem
      omega
    have : rem ≤ 16 := hrem
    rw [ha]
    have hsel : SEL_BASE.toNat = 16775472 := rfl
    rcases hr with ((rfl | rfl | rfl | rfl | rfl) | rfl) | rfl <;> (change _ < _ ∨ _ ≤ _; omega)
  · intro a ha
    rw [hp.mem a (fun rng hr => ha rng (List.mem_append_left _ hr)),hmy,
      hmw a (by intro rng hr; simp [bgsBuildDpMem] at hr; subst rng; exact ha _ (by simp [mem])),hmv,if_neg]
    intro he
    have hh := ha (SEL_BASE.toNat-48,SEL_BASE.toNat) (by simp [mem,Machine.CarryCache.buildMem])
    rw [he] at hh
    change 16775464 < 16775424 ∨ 16775472 ≤ 16775464 at hh
    omega

end ShrincsGolfCandidate.Bgs4.CarryMachine.CacheEntry
