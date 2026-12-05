import ShrincsGolfCandidate.Bgs4.CarryMachine.PrfStart
import ShrincsGolfCandidate.Bgs4.CarryMachine.CacheEntry

namespace ShrincsGolfCandidate.Bgs4.CarryMachine.SignBegin

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.CarryMachine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
open ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers
open ShrincsGolfCandidate.Bgs4.CarryMachine.SignMemo
open ShrincsGolfCandidate.Bgs4.CarryMachine.SignHMsg
open ShrincsGolfCandidate.Bgs4.CarryMachine.BgsOwnerBase (SkSeedAt)
open ShrincsGolfCandidate.Bgs4.CarryMachine.BgsTree (Steps.of_jal_ra_code)

variable {cache : TopCache.Table}

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

open CarryMachine.SignStart
open CarryMachine.PrfStart
open Machine.BuildTree

def CACHE_STEPS : Nat := 247+31016000
def CACHE_CYCLES : Nat := 271+163016000

theorem cache_start_spec (sk : SecretKey) (msg : Message) :
    SimRun signImage (initialState submission .sign (sk,msg)) (TopCacheScheme.buildTopRowsM (skSeedOf sk)) CACHE_STEPS
      (fun t cache c => t.pc = 0x1008#64 ∧ SignStatic cache sk msg t ∧ MemoAt t MemoPR.empty ∧
        t.getMem 0x1D038#64 = 0#64 ∧
        t.getMem 0#64 = (skPrfOf sk).extractLsb' 0 64 ∧ t.getMem 8#64 = (skPrfOf sk).extractLsb' 64 64 ∧
        c.steps ≤ CACHE_STEPS ∧ c.cycles ≤ CACHE_CYCLES) := by
  obtain ⟨hpc0, hinit⟩ := initialState_sign_props sk msg
  set s0 := initialState submission .sign (sk, msg)
  -- 1. `call init_tables`
  have hj0 : Steps signImage s0 1 1 ((s0.setReg .x1 0x1004#64).setPC Machine.AutoLayout.SG_PC_init_tables) :=
    Steps.of_jal_ra_code codeAt_c0 0 0x4c4000ef#32 _ rfl rfl _ _ rfl (by decide) s0 (by rw [hpc0]; rfl)
  set s1 := (s0.setReg .x1 0x1004#64).setPC Machine.AutoLayout.SG_PC_init_tables
  obtain ⟨s2, hst2, hpc2, hccap2, hht2, hregs2, hmem2⟩ := initTables_spec CarryMachine.CodeAt.codeAt_initTables_sign s1 rfl
  have hpc2' : s2.pc = 0x1004#64 := by
    rw [hpc2]; simp only [s1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide)]; decide
  -- 2. Cache entry constructs DP and all top-tree nodes.
  have hj1 : Steps signImage s2 1 1 ((s2.setReg .x1 0x1008#64).setPC (CacheEntry.PC 257)) :=
    Steps.of_jal_ra_code codeAt_c1 0 0x3b8020ef#32 _ rfl rfl _ _ rfl (by decide) s2 (by rw [hpc2']; rfl)
  set s3 := (s2.setReg .x1 0x1008#64).setPC (CacheEntry.PC 257)
  have hm03 (a : Word) (ha : ∀ r ∈ initTablesMem, a.toNat < r.1 ∨ r.2 ≤ a.toNat) :
      s3.getMem a = s0.getMem a := hmem2 a ha
  have hccap3 : CCapTableAt s3 := hccap2
  have hht3 : HtParamsTableAt s3 := hht2
  have hlow3 (a : Word) (ha : a.toNat < 80) : s3.getMem a = s0.getMem a :=
    hm03 a (by intro r hr; simp [initTablesMem] at hr; rcases hr with rfl | rfl <;> (left; simp; omega))
  have hsp3 : s3.getReg .x2 = SEL_BASE := by
    change (s2.setReg .x1 0x1008#64).getReg .x2 = _
    rw [MachineState.getReg_setReg_ne _ .x1 .x2 _ (by decide),hregs2 .x2 (by decide)]
    exact hinit.sp
  have hcache3 : Machine.CarryCache.CacheAt s3 (fun _ => 0) := by
    intro k hk
    have hb := Machine.CarryCache.index_bound k hk
    have hz (off : Nat) (ho : off = 0 ∨ off = 8) :
        s3.getMem (Machine.CarryCache.addr (Machine.CarryCache.index k) off) = 0#64 := by
      have ha := Machine.CarryCache.addr_nat hb.2 (show off < 16 by rcases ho with rfl | rfl <;> decide)
      rw [hm03 _ (by intro r hr; simp [initTablesMem] at hr; rcases hr with rfl | rfl <;> (right; simp; omega))]
      exact hinit.zero _ (by omega) (by rcases ho with rfl | rfl <;> omega)
    change Machine.CarryCache.NodeAt s3 (Machine.CarryCache.index k) (0 : Node)
    refine ⟨by decide,?_,?_,inMerkle_zero⟩
    · simpa only [nodeLo0_zero] using hz 0 (Or.inl rfl)
    · simpa only [nodeLo1_zero] using hz 8 (Or.inr rfl)
  have hN3 : s3.getMem (htNAddr 3) = 416#64 := by
    have hh := hht3 3 (by decide)
    exact hh.2.2.2.2.2.2.2.2.2.2.1
  have hent := CacheEntry.entry (skSeedOf sk) s3 rfl hsp3 hccap3
    ((hlow3 _ (by decide)).trans hinit.seed.1) ((hlow3 _ (by decide)).trans hinit.seed.2) hN3 hcache3
  have hpref : Steps signImage s0 247 271 s3 := hj0.trans (hst2.trans hj1)
  apply (SimRun.steps_then hpref hent).conseq (by unfold CACHE_STEPS; omega)
  rintro s4 cache c ⟨c',hp,_,rfl⟩ _
  have hkeep (a : Word) (ha : a.toNat < 80 ∨ (0x1320 ≤ a.toNat ∧ a.toNat < 0x1328) ∨
      (0x2c00 ≤ a.toNat ∧ a.toNat < 0x2e00) ∨ (0x10000 ≤ a.toNat ∧ a.toNat < 0x1D040)) :
      s4.getMem a = s3.getMem a := by
    apply hp.mem
    intro r hr
    simp only [CacheEntry.mem,Machine.CarryCache.buildMem,Machine.CarryCache.workMem,Machine.CarryCache.leafMem,
      List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hr
    have hsel : SEL_BASE.toNat = 16775472 := rfl
    rcases hr with (((rfl | rfl | rfl | rfl | rfl) | rfl) | rfl) | rfl <;>
      (change _ < _ ∨ _ ≤ _; rcases ha with ha | ha | ha | ha <;> omega)
  have hlow4 (a : Word) (ha : a.toNat < 80) : s4.getMem a = s0.getMem a :=
    (hkeep a (Or.inl ha)).trans (hlow3 a ha)
  have hccap4 : CCapTableAt s4 := by
    intro j hj; rw [← hccap3 j hj]; apply getByte_of_getMem
    apply hkeep; right; left
    have ha : (ADDR_CCAP + BitVec.ofNat 64 j).toNat = 0x1320+j := by
      simp only [ADDR_CCAP,BitVec.toNat_add,BitVec.toNat_ofNat]; omega
    rw [alignToDword_toNat,ha]; omega
  have hht4 : HtParamsTableAt s4 := by
    intro l hl
    have hb := hht3 l hl
    simp only at hb ⊢
    have key : ∀ c : Word, c.toNat ≤ 120 →
        s4.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + c) =
          s3.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + c) := by
      intro c hc; apply hkeep; right; right; left
      have ha : (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + c).toNat = 0x2c00+128*l+c.toNat := by
        simp only [ADDR_HT_PARAMS,BitVec.toNat_add,BitVec.toNat_ofNat]; omega
      rw [ha]; omega
    have key0 := key 0#64 (by decide)
    rw [BitVec.add_zero] at key0
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16⟩ := hb
    exact ⟨key0.trans h1,(key _ (by decide)).trans h2,(key _ (by decide)).trans h3,
      (key _ (by decide)).trans h4,(key _ (by decide)).trans h5,(key _ (by decide)).trans h6,
      (key _ (by decide)).trans h7,(key _ (by decide)).trans h8,(key _ (by decide)).trans h9,
      (key _ (by decide)).trans h10,(key _ (by decide)).trans h11,(key _ (by decide)).trans h12,
      (key _ (by decide)).trans h13,(key _ (by decide)).trans h14,(key _ (by decide)).trans h15,
      (key _ (by decide)).trans h16⟩
  have hsel3 : SelTableAt s3 := hinit.sel.of_memEqOutside hmem2
    (by intro r hr; simp [initTablesMem] at hr; rcases hr with rfl | rfl <;> decide)
  have hsel4 : SelTableAt s4 := hsel3.of_memEqOutside hp.mem (by
    intro r hr
    simp only [CacheEntry.mem,Machine.CarryCache.buildMem,Machine.CarryCache.workMem,Machine.CarryCache.leafMem,
      List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with (((rfl | rfl | rfl | rfl | rfl) | rfl) | rfl) | rfl <;> decide)
  have hz4 (a : Word) (ha : 0x10000 ≤ a.toNat) (hb : a.toNat < 0x1D040) : s4.getMem a = 0#64 := by
    rw [hkeep a (Or.inr (Or.inr (Or.inr ⟨ha,hb⟩))),hm03 a (by
      intro r hr; simp [initTablesMem] at hr; rcases hr with rfl | rfl <;> (right; simp; omega))]
    exact hinit.zero a ha (by omega)
  refine ⟨?_,⟨hp.sp,hsel4,?_,?_,hccap4,hht4,hp.dp,hp.cached⟩,?_,hz4 _ (by decide) (by decide),
    (hlow4 _ (by decide)).trans hinit.prf.1,(hlow4 _ (by decide)).trans hinit.prf.2,?_,?_⟩
  · rw [hp.pc]; change 0x1008#64 &&& ~~~1#64 = 0x1008#64; decide
  · exact ⟨(hlow4 _ (by decide)).trans hinit.seed.1,(hlow4 _ (by decide)).trans hinit.seed.2⟩
  · exact ⟨(hlow4 _ (by decide)).trans hinit.msg.1,(hlow4 _ (by decide)).trans hinit.msg.2.1,
      (hlow4 _ (by decide)).trans hinit.msg.2.2.1,(hlow4 _ (by decide)).trans hinit.msg.2.2.2⟩
  · exact MemoAt.empty fun a h1 h2 => hz4 a h1 (by omega)
  · have := hp.steps; simp only [ExecCost.add]; unfold CACHE_STEPS; omega
  · have := hp.cycles; simp only [ExecCost.add]; unfold CACHE_CYCLES; omega

def START_STEPS : Nat := CACHE_STEPS + PRF_STEPS
def START_CYCLES : Nat := CACHE_CYCLES + PRF_CYCLES

def startIdeal (sk : SecretKey) (msg : Message) : OracleComp HashSpec (TopCache.Table × BitVec 256) := do
  let cache ← TopCacheScheme.buildTopRowsM (skSeedOf sk)
  Prod.mk cache <$> hQuery (wirePrfMsg (skPrfOf sk) msg)

theorem start_spec (sk : SecretKey) (msg : Message) :
    SimRun signImage (initialState submission .sign (sk,msg)) (startIdeal sk msg) START_STEPS
      (fun t ca c =>
        t.pc = Machine.AutoLayout.SG_PC_sign_hmsg_loop ∧ SignStatic ca.1 sk msg t ∧ MemoAt t MemoPR.empty ∧
        t.getMem 0x1D038#64 = 0#64 ∧ RRegs t (rAt (rOfAns ca.2) 0) ∧ t.getReg .x19 = BitVec.ofNat 64 0 ∧
        t.getReg .x18 = 0x1000#64 ∧ t.getReg .x20 = BitVec.ofNat 64 M_FTS ∧ t.getReg .x21 = 0#64 ∧ HBufMsg t msg ∧
        c.steps ≤ START_STEPS ∧ c.cycles ≤ START_CYCLES) := by
  unfold startIdeal
  apply (SimRun.bind (cache_start_spec sk msg) (m₂ := PRF_STEPS)
    (P₂ := fun _ cache _ t ca c => ca.1 = cache ∧
      t.pc = Machine.AutoLayout.SG_PC_sign_hmsg_loop ∧ SignStatic ca.1 sk msg t ∧ MemoAt t MemoPR.empty ∧
      t.getMem 0x1D038#64 = 0#64 ∧ RRegs t (rAt (rOfAns ca.2) 0) ∧ t.getReg .x19 = BitVec.ofNat 64 0 ∧
      t.getReg .x18 = 0x1000#64 ∧ t.getReg .x20 = BitVec.ofNat 64 M_FTS ∧ t.getReg .x21 = 0#64 ∧ HBufMsg t msg ∧
      c.steps ≤ PRF_STEPS ∧ c.cycles ≤ PRF_CYCLES) ?_).conseq le_rfl ?_
  · rintro t cache c ⟨hpc,hs,hm,hcnt,h0,h8,_⟩ _
    apply (SimRun.map (Prod.mk cache) (prf_spec sk msg t hpc hs h0 h8 hm hcnt)).conseq le_rfl
    rintro u ca cost ⟨ans,⟨hpc,hs,hm,hcnt,hr,h19,h18,h20,h21,hbuf,hst,hcy,_,_⟩,rfl⟩ _
    exact ⟨rfl,hpc,hs,hm,hcnt,hr,h19,h18,h20,h21,hbuf,hst,hcy⟩
  · rintro t ca cost ⟨u,cache,c1,c2,⟨_,_,_,_,_,_,h1,hc1⟩,_,⟨_,hpc,hs,hm,hcnt,hr,h19,h18,h20,h21,hbuf,h2,hc2⟩,_,rfl⟩ _
    refine ⟨hpc,hs,hm,hcnt,hr,h19,h18,h20,h21,hbuf,?_,?_⟩
    · simp only [ExecCost.add]; unfold START_STEPS; omega
    · simp only [ExecCost.add]; unfold START_CYCLES; omega

end ShrincsGolfCandidate.Bgs4.CarryMachine.SignBegin
