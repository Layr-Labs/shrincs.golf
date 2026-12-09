import ShrincsGolfCandidate.M167_2832.Machine.L3HeapProof

/-!
# `M167_2832` RV64IM Keygen Bisimulation Proof (`KeygenProof.lean`)

Proves exact RV64IM refinement of `keygenImage` (`1,768 B`) to `M167_2832.Scheme.keygenIdeal`:
- `keygen_execSim` (exact lockstep `ExecSim`, `388,895` blocks = `KEYGEN_COMPS`, `386,335` calls, `< CYCLE_LIMIT`)
- `keygen_output`, `keygen_compressions`, `keygen_calls`, `keygen_cycles`, `keygen_bounded`, `keygen_termination`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.KeygenProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.HtLeafChain
open ShrincsGolfCandidate.M167_2832.Machine.L3HeapLeaves
open ShrincsGolfCandidate.M167_2832.Machine.L3HeapProof

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

def KEYGEN_CALLS : Nat := 392483

/-! ### Basic Blocks of `CODE_kg_start` (11 insns at `0x1000#64`) -/

private def kgPre : List (BitVec 32) := CODE_kg_start.take 1
private def kgEp  : List (BitVec 32) := (CODE_kg_start.drop 2).take 8

shrincs_block kgPreSym := symRun {} kgPre 0x1000#64 5
shrincs_block kgEpSym  := symRun {} kgEp  0x1000#64 15

private theorem kgIndepPre : allPcIndep kgPre = true := rfl
private theorem kgIndepEp  : allPcIndep kgEp  = true := rfl

private theorem kgPresPre : regFilePreserved [.x10] kgPreSym.res.st.regs = true := rfl
private theorem kgMemPre  : kgPreSym.res.st.mem = [] := rfl

/-! ### `initialState` Loading & `AllQueriesBounded` for `keygenIdeal` -/

private theorem initialState_keygen_skSeed (sk : SecretKey) :
    SkSeedInMem (initialState submission .keygen sk) (skSeedOf sk) := by
  set s0 := initialState submission .keygen sk
  have hbytes : ∀ i < 32, s0.getByte (0x0#64 + BitVec.ofNat 64 i) = sk.extractLsb' (8 * i) 8 := by
    intro i hi
    unfold s0 initialState inputBuffers
    dsimp only [submission, m167Layout, m167Images, List.foldl]
    unfold MachineState.getByte; rw [MachineState.getMem_setReg]
    exact getByte_writeBytesAsWords_bytes _ 0#64 sk (by decide) (by decide) i hi
  have hw2 := getMem_of_getByte s0 0x0#64 sk (by decide) (by decide) hbytes 2 (by decide)
  have hw3 := getMem_of_getByte s0 0x0#64 sk (by decide) (by decide) hbytes 3 (by decide)
  have h10 : (0x0#64 : Word) + BitVec.ofNat 64 (8 * 2) = 0x10#64 := by decide
  have h18 : (0x0#64 : Word) + BitVec.ofNat 64 (8 * 3) = 0x18#64 := by decide
  rw [h10] at hw2; rw [h18] at hw3
  refine ⟨hw2.trans ?_, hw3.trans ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h128 : i < 128 := by omega
    simp [skSeedOf, hi, h128]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h128 : 64 + i < 128 := by omega
    have h192 : 128 + (64 + i) = 192 + i := by omega
    simp [skSeedOf, hi, h128, h192]

theorem pc_writeBytesAsWords (s : MachineState) (base : Word) (bs : List (BitVec 8)) :
    (s.writeBytesAsWords base bs).pc = s.pc := by
  induction bs using WellFounded.induction (measure List.length).wf generalizing s base with
  | h bs ih =>
    cases bs with
    | nil => unfold MachineState.writeBytesAsWords; rfl
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords]
      have hlen : ((b :: bs').drop 8).length < (b :: bs').length := by simp
      rw [ih _ hlen]; rfl

theorem allQueriesBounded_bind' {α β : Type} {p : OracleComp HashSpec α}
    {k : α → OracleComp HashSpec β}
    (hp : AllQueriesBounded p) (hk : ∀ a, AllQueriesBounded (k a)) :
    AllQueriesBounded (p >>= k) := by
  induction p using OracleComp.inductionOn with
  | pure a => simpa using hk a
  | query_bind q f ih =>
    rw [bind_assoc]
    exact ⟨hp.1, fun v => ih v (hp.2 v)⟩

theorem allQueriesBounded_hQuery (q : Query) (hq : q.blocks ≤ MEMORY_BYTES / 64) :
    AllQueriesBounded (hQuery q) := ⟨hq, fun _ => trivial⟩

private theorem allQueriesBounded_htChainM (layer tree lf ch : Nat) :
    ∀ steps start nd, AllQueriesBounded (htChainM layer tree lf ch start steps nd) := by
  intro steps
  induction steps with
  | zero => intro _ _; trivial
  | succ steps ih =>
    intro start nd
    rw [htChainM]
    exact allQueriesBounded_bind'
      (allQueriesBounded_hQuery _ (by rw [blocks_wireF]; decide))
      (fun ans => ih (start + 1) (chainRed start ans))

private theorem allQueriesBounded_htLeafOneChainM (layer tree lf ch : Nat) (digs : Option WotsDigits) (sd : Node) :
    AllQueriesBounded (htLeafOneChainM layer tree lf ch digs sd) := by
  unfold htLeafOneChainM
  cases digs with
  | none => exact allQueriesBounded_bind' (allQueriesBounded_htChainM _ _ _ _ _ _ _) (fun _ => trivial)
  | some v =>
    exact allQueriesBounded_bind' (allQueriesBounded_htChainM _ _ _ _ _ _ _)
      (fun _ => allQueriesBounded_bind' (allQueriesBounded_htChainM _ _ _ _ _ _ _) (fun _ => trivial))

private theorem allQueriesBounded_htLeafChainsM (layer tree lf : Nat) (a0 a1 a2 a3 : BitVec 128)
    (digs : Option WotsDigits) :
    ∀ rem c endsAcc midsAcc, AllQueriesBounded (htLeafChainsM layer tree lf a0 a1 a2 a3 digs rem c endsAcc midsAcc) := by
  intro rem
  induction rem with
  | zero => intro _ _ _; trivial
  | succ rem ih =>
    intro c endsAcc midsAcc
    rw [htLeafChainsM]
    exact allQueriesBounded_bind' (allQueriesBounded_htLeafOneChainM _ _ _ _ _ _) (fun _ => ih _ _ _)

private theorem allQueriesBounded_htLeafPairsM (skSeed : BitVec 128) (layer tree lf : Nat)
    (digs : Option WotsDigits) :
    AllQueriesBounded (htLeafPairsM skSeed layer tree lf digs) := by
  unfold htLeafPairsM
  refine allQueriesBounded_bind'
    (allQueriesBounded_hQuery _ (by rw [blocks_wirePrfHt]; decide)) (fun _ => ?_)
  refine allQueriesBounded_bind'
    (allQueriesBounded_hQuery _ (by rw [blocks_wirePrfHt]; decide)) (fun _ => ?_)
  exact allQueriesBounded_htLeafChainsM _ _ _ _ _ _ _ _ _ _ _ _

private theorem allQueriesBounded_repStepsM (f : Nat → BitVec 256 → Query)
    (hf : ∀ s x, (f s x).blocks ≤ MEMORY_BYTES / 64) :
    ∀ rem s raw, AllQueriesBounded (repStepsM f rem s raw) := by
  intro rem; induction rem with
  | zero => intro _ _; trivial
  | succ rem ih =>
    intro s raw; rw [repStepsM]
    exact allQueriesBounded_bind' (allQueriesBounded_hQuery _ (hf s raw)) (fun ans => ih (s + 1) ans)

private theorem allQueriesBounded_htLeafHashM (layer tree lf : Nat) (ends : List Node) :
    AllQueriesBounded (htLeafHashM layer tree lf ends) := by
  unfold htLeafHashM repHashM
  exact allQueriesBounded_bind'
    (allQueriesBounded_hQuery _ (by rw [blocks_wireWotsLeaf]; decide))
    (fun raw => allQueriesBounded_repStepsM _ (fun _ _ => by rw [blocks_wireWotsLeafRep]; decide) _ _ raw)

private theorem allQueriesBounded_htNodeHashM (layer tree idx h : Nat) (l r : Node) :
    AllQueriesBounded (htNodeHashM layer tree idx h l r) := by
  unfold htNodeHashM repHashM
  exact allQueriesBounded_bind'
    (allQueriesBounded_hQuery _ (by rw [blocks_wireH]; decide))
    (fun raw => allQueriesBounded_repStepsM _ (fun _ _ => by rw [blocks_wireHRep]; decide) _ _ raw)

theorem allQueriesBounded_htLeafM (skSeed : BitVec 128) (layer tree lf : Nat) (digs : Option WotsDigits) :
    AllQueriesBounded (htLeafM skSeed layer tree lf digs) := by
  unfold htLeafM
  exact allQueriesBounded_bind' (allQueriesBounded_htLeafPairsM _ _ _ _ _)
    (fun _ => allQueriesBounded_bind' (allQueriesBounded_htLeafHashM _ _ _ _) (fun _ => trivial))

theorem allQueriesBounded_htPadSubtreeM (skSeed : BitVec 128) (layer tree h idx : Nat) :
    AllQueriesBounded (htPadSubtreeM skSeed layer tree h idx) := by
  unfold htPadSubtreeM
  exact allQueriesBounded_bind'
    (allQueriesBounded_hQuery _ (by rw [blocks_wirePrfHt]; decide))
    (fun _ => allQueriesBounded_htNodeHashM _ _ _ _ _ _)

private theorem allQueriesBounded_buildL3LeavesM (skSeed : BitVec 128) :
    ∀ rem acc, AllQueriesBounded (buildL3LeavesM skSeed rem acc) := by
  intro rem
  induction rem with
  | zero => intro _; trivial
  | succ rem ih =>
    intro acc
    rw [buildL3LeavesM]; dsimp only
    exact allQueriesBounded_bind' (allQueriesBounded_htLeafM _ _ _ _ _) (fun _ => ih _)

private theorem allQueriesBounded_htMerklePairL3M (h : Nat) :
    ∀ cur idx acc, AllQueriesBounded (htMerklePairL3M h idx cur acc) := by
  intro cur
  induction cur using List.twoStepInduction with
  | nil => intro _ _; trivial
  | singleton _ => intro _ _; trivial
  | cons_cons l r rest ih =>
    intro idx acc
    rw [htMerklePairL3M]
    exact allQueriesBounded_bind' (allQueriesBounded_htNodeHashM _ _ _ _ _ _) (fun ans => ih (idx + 1) _)

private theorem allQueriesBounded_buildL3LevelsM (skSeed : BitVec 128) :
    ∀ rem h cur acc, AllQueriesBounded (buildL3LevelsM skSeed rem h cur acc) := by
  intro rem
  induction rem with
  | zero => intro _ _ _; trivial
  | succ rem ih =>
    intro h cur acc
    rw [buildL3LevelsM]
    refine allQueriesBounded_bind' (allQueriesBounded_htMerklePairL3M _ _ _ _) (fun nxt => ?_)
    split_ifs
    · exact allQueriesBounded_bind' (allQueriesBounded_htPadSubtreeM _ _ _ _ _)
        (fun _ => allQueriesBounded_bind' trivial (fun nxt' => ih (h + 1) nxt' _))
    · exact allQueriesBounded_bind' trivial (fun nxt' => ih (h + 1) nxt' _)

theorem allQueriesBounded_buildL3HeapM (skSeed : BitVec 128) (computeRoot : Bool) :
    AllQueriesBounded (buildL3HeapM skSeed computeRoot) := by
  unfold buildL3HeapM
  apply allQueriesBounded_bind' (allQueriesBounded_buildL3LeavesM _ _ _)
  intro lvl0
  apply allQueriesBounded_bind' (allQueriesBounded_buildL3LevelsM _ _ _ _ _)
  intro lvls
  cases computeRoot
  · trivial
  · exact allQueriesBounded_bind' (allQueriesBounded_htNodeHashM _ _ _ _ _ _) (fun _ => trivial)

theorem keygenIdeal_bounded (sk : SecretKey) : AllQueriesBounded (keygenIdeal sk) := by
  unfold keygenIdeal
  exact allQueriesBounded_bind' (allQueriesBounded_buildL3HeapM _ true) (fun _ => trivial)

/-! ### Top-Level `keygen_execSim` & Required Exports -/

theorem keygen_execSim (sk : SecretKey) :
    ExecSim
      (fun e pk blks calls =>
        e.exit = .success ∧
        readOutput submission.sizes submission.layout .keygen e.state = pk ∧
        e.compressions = KEYGEN_COMPS ∧
        e.cycles < CYCLE_LIMIT ∧
        blks = KEYGEN_COMPS ∧
        calls = KEYGEN_CALLS)
      (Riscv.execute keygenImage CYCLE_LIMIT (initialState submission .keygen sk))
      (keygenIdeal sk) := by
  set s0 := initialState submission .keygen sk with hs0
  have hcode : CodeAt keygenImage 0x1000#64 CODE_kg_start := codeAt_KG_kg_start
  have hdb : Riscv.dataBase keygenImage = 0x1000000 := by decide +kernel
  have hs0_pc : s0.pc = 0x1000#64 := by
    unfold s0 initialState inputBuffers
    dsimp only [submission, m167Layout, m167Images, List.foldl]
    rw [MachineState.pc_setReg, pc_writeBytesAsWords, pc_writeBytesAsWords]; rfl
  have hs0_sp : s0.getReg .x2 = 0x1000000#64 := by
    unfold s0 initialState
    dsimp only [submission, m167Images]
    rw [hdb, MachineState.getReg_setReg_eq (by decide)]
  have hsk : SkSeedInMem s0 (skSeedOf sk) := initialState_keygen_skSeed sk
  -- 1. `kgPre` (`0`, `li a0, 1`) + `jal ra, build_l3_heap` (`1`)
  have hsubPre : CodeAt keygenImage 0x1000#64 kgPre := by
    simpa [kgPre] using CodeAt.sub hcode 0 1 (by decide)
  have hstPre := symRun_reloc kgPreSym kgIndepPre hsubPre s0 hs0_pc
    (by dsimp only [Result.obligs, kgPreSym.res, Oblig.all])
  set u0 := kgPreSym.res.st.toState s0 (kgPreSym.res.pc.eval s0 + (0x1000#64 - 0x1000#64)) with hu0
  have hu0pc : u0.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 1) := by
    rw [hu0, SymState.toState_pc]; dsimp only [kgPreSym.res, E.eval]; decide
  have hregPre : RegsPreserved [.x10] s0 u0 := SymState.regsPreserved kgPresPre s0 _
  have hmemPre : ∀ a, u0.getMem a = s0.getMem a := SymState.memEq_of_nil kgMemPre s0 _
  have hf_call : fetch keygenImage u0 = some (.base (.JAL .x1 0x000578#21)) := by
    rw [CodeAt.fetch_at hcode 1 0x578000ef#32 rfl u0 hu0pc]; rfl
  have hcall := Steps.of_jal_ra hf_call
  set u1 := (u0.setReg .x1 (u0.pc + 4#64)).setPC (u0.pc + signExtend21 0x000578#21) with hu1
  have hu1pc : u1.pc = 0x105c#64 + 0x520#64 := by
    change u0.pc + signExtend21 0x000578#21 = 0x105c#64 + 0x520#64
    rw [hu0pc]; decide
  -- 2. `build_l3_heap(computeRoot = true)`
  have hbl3 := buildL3Heap_spec bl3Code_KG (skSeedOf sk) true 0x1000000#64
    (by decide) (by decide) (by decide) u1 hu1pc
    (by rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hregPre .x2 (by decide), hs0_sp])
    (by rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hu0, SymState.toState_getReg]; rfl)
    ⟨by rw [hu1, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemPre]; exact hsk.1,
     by rw [hu1, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemPre]; exact hsk.2⟩
  have hrun1 := SimRun.steps_then (hstPre.trans hcall) hbl3
  -- 3. Bind `(hp, pkOpt)` -> `kgEp` (`2..9`, copy 16B `HOUT` to `0x20..0x2f`, set `t0=1, a0=0`)
  unfold keygenIdeal
  have hsubEp : CodeAt keygenImage (0x1000#64 + BitVec.ofNat 64 (4 * 2)) kgEp := by
    simpa [kgEp] using CodeAt.sub hcode 2 8 (by decide)
  have hrun2 := hrun1.bind
    (ideal₂ := fun res => pure (pkRootOf (res.2.getD 0)))
    (m₂ := 8)
    (P₂ := fun _ res _ t pk c2 =>
      t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 10) ∧
      t.getReg .x5 = 1#64 ∧
      t.getReg .x10 = 0#64 ∧
      readOutput submission.sizes submission.layout .keygen t = pk ∧
      c2 = ⟨8, 8, 0, 0⟩)
    (fun u2 res _ hP1 _ => by
      obtain ⟨c1', ⟨hu2pc, _, hout, _, _, _, _, _, _⟩, _, rfl⟩ := hP1
      have hu2pc' : u2.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 2) := by
        rw [hu2pc, hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu0pc]; decide
      have hstEp := symRun_reloc kgEpSym kgIndepEp hsubEp u2 hu2pc'
        (by dsimp only [Result.obligs, kgEpSym.res, Oblig.all])
      set t := kgEpSym.res.st.toState u2 (kgEpSym.res.pc.eval u2 + ((0x1000#64 + BitVec.ofNat 64 (4 * 2)) - 0x1000#64)) with ht
      have htpc : t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 10) := by
        rw [ht, SymState.toState_pc]; dsimp only [kgEpSym.res, E.eval]; decide
      have ht5 : t.getReg .x5 = 1#64 := by rw [ht, SymState.toState_getReg]; rfl
      have ht10 : t.getReg .x10 = 0#64 := by rw [ht, SymState.toState_getReg]; rfl
      obtain ⟨pk, hpk, ho0, ho8, _, _⟩ := hout rfl
      have ht_pk0 : t.getMem 0x20#64 = pk.extractLsb' 0 64 := by
        rw [ht, SymState.toState_getMem]; dsimp only [kgEpSym.res, memEval, Addr.eval]
        simp only [BitVec.reduceEq, ↓reduceIte]; dsimp only [E.eval, Addr.eval]; exact ho0
      have ht_pk8 : t.getMem 0x28#64 = pk.extractLsb' 64 64 := by
        rw [ht, SymState.toState_getMem]; dsimp only [kgEpSym.res, memEval, Addr.eval]
        simp only [BitVec.reduceEq, ↓reduceIte]; dsimp only [E.eval, Addr.eval]; exact ho8
      have hread : readOutput submission.sizes submission.layout .keygen t = pkRootOf (res.2.getD 0) := by
        rw [hpk]; dsimp only [Option.getD]
        change readBuffer t (0x20#64).toNat (8 * 2) = pkRootOf pk
        rw [readBuffer_eq_packWords t 0x20#64 2 (by decide) (by decide)]
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        rw [BitVec.getLsbD_cast]
        by_cases h64 : i < 64
        · have hw := Wire.unpackWord_packWords 2 (fun j => t.getMem (0x20#64 + BitVec.ofNat 64 (8 * j))) (by decide : 0 < 2)
          have hbit := congrArg (fun w : Word => w.getLsbD i) hw
          simp only [Wire.unpackWord, BitVec.getLsbD_extractLsb', h64, decide_true, Bool.true_and,
            Nat.mul_zero, Nat.zero_add, show (0x20#64 : Word) + BitVec.ofNat 64 0 = 0x20#64 from by decide, ht_pk0] at hbit
          simpa [pkRootOf, hi, h64] using hbit
        · have hlt64 : i - 64 < 64 := by omega
          have hw := Wire.unpackWord_packWords 2 (fun j => t.getMem (0x20#64 + BitVec.ofNat 64 (8 * j))) (by decide : 1 < 2)
          have hbit := congrArg (fun w : Word => w.getLsbD (i - 64)) hw
          simp only [Wire.unpackWord, BitVec.getLsbD_extractLsb', hlt64, decide_true, Bool.true_and,
            show 64 * 1 + (i - 64) = i by omega,
            show (0x20#64 : Word) + BitVec.ofNat 64 (8 * 1) = 0x28#64 from by decide, ht_pk8] at hbit
          simpa [pkRootOf, hi, h64, show 64 + (i - 64) = i by omega] using hbit
      refine (SimRun.of_steps_val (pkRootOf (res.2.getD 0)) (Steps.of_eq hstEp rfl rfl)).conseq le_rfl ?_
      rintro v out c2 ⟨rfl, rfl, rfl⟩ _
      exact ⟨htpc, ht5, ht10, hread, rfl⟩)
  -- 4. Halt at `0x1028` (`ecall` with `t0 = 1, a0 = 0`)
  exact hrun2.halt
    (by dsimp only [kgPreSym.res, BL3_MAX_STEPS, BL3_LEAF_STEPS, CYCLE_LIMIT]; omega)
    (by
      rintro t pk c ⟨u2, res, c1, c2, ⟨c1', ⟨_, _, _, _, _, _, hcyc1, hblk1, hcal1⟩, _, rfl⟩, _,
        ⟨htpc, ht5, ht10, hread, rfl⟩, _, rfl⟩ _
      have hf : fetch keygenImage t = some (.base .ECALL) := by
        rw [CodeAt.fetch_at hcode 10 0x00000073#32 rfl t htpc, decode_ecall]
      refine ⟨hf, ht5, ?_, hread, ?_, ?_, ?_, ?_⟩
      · simp [ht10]
      · simp [ExecCost.add, hblk1, KEYGEN_COMPS]
      · dsimp only [ExecCost.add, kgPreSym.res, BL3_MAX_CYCLES, BL3_LEAF_CYCLES,
          ORACLE_QUERY_RISCV_CYCLES, CYCLE_LIMIT] at hcyc1 ⊢
        omega
      · simp [ExecCost.add, hblk1, KEYGEN_COMPS]
      · simp [ExecCost.add, hcal1, KEYGEN_CALLS])

/-! ### Exported Keygen Wrapper Lemmas -/

private theorem eval_run_output (sub : Submission) (prog : Program) (inp : Input sub.sizes prog) (h : Hash) :
    (evalWithAnswerFn h (sub.run prog inp)).output =
      let e := evalWithAnswerFn h (Riscv.execute (sub.image prog) CYCLE_LIMIT (initialState sub prog inp))
      if e.exit = .success then some (readOutput sub.sizes sub.layout prog e.state) else none := by
  unfold Submission.run; simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

private theorem eval_run_compressions (sub : Submission) (prog : Program) (inp : Input sub.sizes prog) (h : Hash) :
    (evalWithAnswerFn h (sub.run prog inp)).compressions =
      (evalWithAnswerFn h (Riscv.execute (sub.image prog) CYCLE_LIMIT (initialState sub prog inp))).compressions := by
  unfold Submission.run; simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

private theorem eval_run_cycles (sub : Submission) (prog : Program) (inp : Input sub.sizes prog) (h : Hash) :
    (evalWithAnswerFn h (sub.run prog inp)).cycles =
      (evalWithAnswerFn h (Riscv.execute (sub.image prog) CYCLE_LIMIT (initialState sub prog inp))).cycles := by
  unfold Submission.run; simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

private theorem hashCalls_run (sub : Submission) (prog : Program) (inp : Input sub.sizes prog) (h : Hash) :
    hashCalls h (sub.run prog inp) =
      hashCalls h (Riscv.execute (sub.image prog) CYCLE_LIMIT (initialState sub prog inp)) := by
  unfold Submission.run; rw [hashCalls_bind]; simp only [hashCalls_pure, Nat.add_zero]

private theorem allQueriesBounded_run (sub : Submission) (prog : Program) (inp : Input sub.sizes prog)
    (hb : AllQueriesBounded (Riscv.execute (sub.image prog) CYCLE_LIMIT (initialState sub prog inp))) :
    AllQueriesBounded (sub.run prog inp) := by
  unfold Submission.run; exact allQueriesBounded_bind' hb (fun _ => trivial)

theorem keygen_output (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (submission.run .keygen sk)).output = some (evalWithAnswerFn h (keygenIdeal sk)) := by
  have h1 := eval_run_output submission .keygen sk h
  have himg : submission.image .keygen = keygenImage := rfl
  rw [himg] at h1
  obtain ⟨hexit, hread, _, _, _, _⟩ := (keygen_execSim sk).eval h
  rw [h1]; simp only [hexit, ↓reduceIte, hread]; rfl

theorem keygen_compressions (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (submission.run .keygen sk)).compressions = KEYGEN_COMPS := by
  have h1 := eval_run_compressions submission .keygen sk h
  have himg : submission.image .keygen = keygenImage := rfl
  rw [himg] at h1
  exact h1.trans ((keygen_execSim sk).eval h).2.2.1

theorem keygen_compBlocks (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (submission.run .keygen sk)).compressions =
      compBlocks h (some <$> keygenIdeal sk) := by
  have h1 := eval_run_compressions submission .keygen sk h
  have himg : submission.image .keygen = keygenImage := rfl
  rw [himg] at h1
  rw [h1, compBlocks_map]
  obtain ⟨_, _, hc, _, hblks, _⟩ := (keygen_execSim sk).eval h
  exact hc.trans hblks.symm

theorem keygen_cycles (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (submission.run .keygen sk)).cycles < CYCLE_LIMIT := by
  have h1 := eval_run_cycles submission .keygen sk h
  have himg : submission.image .keygen = keygenImage := rfl
  rw [himg] at h1
  exact h1 ▸ ((keygen_execSim sk).eval h).2.2.2.1

theorem keygen_calls (h : Hash) (sk : SecretKey) :
    hashCalls h (submission.run .keygen sk) = KEYGEN_CALLS := by
  have h1 := hashCalls_run submission .keygen sk h
  have himg : submission.image .keygen = keygenImage := rfl
  rw [himg] at h1
  exact h1.trans (((keygen_execSim sk).hashCalls_eq h).trans ((keygen_execSim sk).eval h).2.2.2.2.2)

theorem keygen_bounded (sk : SecretKey) : AllQueriesBounded (submission.run .keygen sk) := by
  apply allQueriesBounded_run submission .keygen sk
  have himg : submission.image .keygen = keygenImage := rfl
  rw [himg]
  exact (keygen_execSim sk).allQueriesBounded (keygenIdeal_bounded sk)

theorem keygen_termination (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (Riscv.execute (submission.image .keygen) CYCLE_LIMIT
      (initialState submission .keygen sk))).exit = .success := by
  have himg : submission.image .keygen = keygenImage := rfl
  rw [himg]
  exact ((keygen_execSim sk).eval h).1

end ShrincsGolfCandidate.M167_2832.Machine.KeygenProof
