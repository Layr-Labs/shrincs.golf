import ShrincsGolfCandidate.RiscvAsm
import ShrincsGolfCandidate.SpecCounts
import ShrincsGolfCandidate.Budgets
import ShrincsGolfCandidate.SecurityPreplant

/-!
# Compositional Hoare Logic & Memory/BitVec Bridges for `ShrincsGolf.Riscv`

Provides:
1. `Runs img s spec post maxSteps maxCycs`: a single-pass continuation-style execution
   refinement relation over `Riscv.execute` that simultaneously proves exact `OracleComp`
   equivalence (`SpecRefines`), exact compression counts (`CompressionRefines`), and
   worst-case cycle bounds (`VerificationCycles` and `Termination`).
2. `CodeAt img base instrs`: relocatable code-slice predicate so shared subroutines
   (`subHash1`, `subWotsChain`, `subWotsSum`, `subMerkleClimb`, `subMerkleReduce`,
   `subWotsLeafGen`, `subGrindWots`) are proved once and reused across `keygen`, `sign`,
   and `verify`.
3. Clean, `bv_decide`-free memory/buffer/bitvector bridge lemmas (`readBuffer`,
   `writeBytesAsWords`, `writeHash`, `hashInput`, `hdr0`, `powOk`, `digestPos`,
   128-bit bit-shifters for `wotsDigit` and `digestForsIdx`).
-/

namespace ShrincsGolfCandidate.RiscvHoare

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
  ShrincsGolfCandidate.Params ShrincsGolfCandidate.Queries ShrincsGolfCandidate.Spec
  ShrincsGolfCandidate.SpecCounts ShrincsGolfCandidate.RiscvAsm
  ShrincsGolfCandidate.Budgets ShrincsGolfCandidate.SecurityPreplant

/-! ### 1. Block-Tracking Monad & Inductive Leaf Bounds -/

/-- Pure block-counting lift of an `OracleComp HashSpec α`: returns `(a, blocks_spent)`. -/
def trackBlocks {α : Type} : OracleComp HashSpec α → OracleComp HashSpec (α × Nat) :=
  OracleComp.construct
    (fun a => pure (a, 0))
    (fun q _ ih => queryH q >>= fun ans => (fun p => (p.1, q.blocks + p.2)) <$> ih ans)

@[simp] theorem trackBlocks_pure {α : Type} (a : α) :
    trackBlocks (pure a : OracleComp HashSpec α) = pure (a, 0) := rfl

theorem trackBlocks_query (q : Query) :
    trackBlocks (queryH q) = (fun ans => (ans, q.blocks)) <$> queryH q := by
  change queryH q >>= (fun ans => (fun p : BitVec 256 × Nat => (p.1, q.blocks + p.2)) <$> pure (ans, 0)) = _
  simp only [map_eq_bind_pure_comp, pure_bind, Function.comp_def, Nat.add_zero]

theorem trackBlocks_bind {α β : Type} (mx : OracleComp HashSpec α) (my : α → OracleComp HashSpec β) :
    trackBlocks (mx >>= my) =
      trackBlocks mx >>= fun p1 => (fun p2 => (p2.1, p1.2 + p2.2)) <$> trackBlocks (my p1.1) := by
  induction mx using OracleComp.inductionOn with
  | pure a =>
    simp only [trackBlocks_pure, pure_bind, map_eq_bind_pure_comp, Function.comp_def, Nat.zero_add,
      Prod.mk.eta, bind_pure]
  | query_bind q cont ih =>
    change (queryH q >>= fun ans => (fun p => (p.1, q.blocks + p.2)) <$> trackBlocks (cont ans >>= my)) =
      ((queryH q >>= fun ans => (fun p => (p.1, q.blocks + p.2)) <$> trackBlocks (cont ans)) >>= fun p1 =>
        (fun p2 => (p2.1, p1.2 + p2.2)) <$> trackBlocks (my p1.1))
    simp only [ih, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, Nat.add_assoc]

theorem trackBlocks_map {α β : Type} (f : α → β) (mx : OracleComp HashSpec α) :
    trackBlocks (f <$> mx) = (fun p => (f p.1, p.2)) <$> trackBlocks mx := by
  rw [map_eq_bind_pure_comp, trackBlocks_bind]
  simp only [Function.comp_def, trackBlocks_pure, map_eq_bind_pure_comp, pure_bind, Nat.add_zero]

theorem fst_map_trackBlocks {α : Type} (mx : OracleComp HashSpec α) :
    Prod.fst <$> trackBlocks mx = mx := by
  induction mx using OracleComp.inductionOn with
  | pure a => simp [trackBlocks_pure]
  | query_bind q cont ih =>
    change Prod.fst <$> (queryH q >>= fun ans => (fun p => (p.1, q.blocks + p.2)) <$> trackBlocks (cont ans)) = _
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    congr 1; funext ans
    simpa only [map_eq_bind_pure_comp, Function.comp_def] using ih ans

theorem evalWithAnswerFn_trackBlocks {α : Type} (hash : Hash) (mx : OracleComp HashSpec α) :
    evalWithAnswerFn hash (trackBlocks mx) = (evalWithAnswerFn hash mx, evalBlocks hash mx) := by
  induction mx using OracleComp.inductionOn with
  | pure a => simp [trackBlocks_pure, evalBlocks_pure]
  | query_bind q cont ih =>
    change evalWithAnswerFn hash (queryH q >>= fun ans =>
        (fun p => (p.1, q.blocks + p.2)) <$> trackBlocks (cont ans)) = _
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_queryH, evalWithAnswerFn_map, ih (hash q)]
    have hq : evalWithAnswerFn hash (liftM (OracleSpec.query q) : OracleComp HashSpec _) = hash q := by
      simp [evalWithAnswerFn]
    have hbq : evalBlocks hash (liftM (OracleSpec.query q) >>= cont) = q.blocks + evalBlocks hash (cont (hash q)) := by
      rw [evalBlocks_bind, hq]; simp [evalBlocks]
    rw [evalWithAnswerFn_bind, hq, hbq]

/-- Inductive witness that every possible return value of `mx` satisfies `P`. -/
def AllLeaves {α : Type} (P : α → Prop) : OracleComp HashSpec α → Prop :=
  OracleComp.construct P (fun _ _ ih => ∀ ans, ih ans)

theorem AllLeaves.pure {α : Type} {P : α → Prop} {a : α} (h : P a) :
    AllLeaves P (pure a : OracleComp HashSpec α) := h

theorem AllLeaves.query {P : BitVec 256 → Prop} {q : Query} (h : ∀ ans, P ans) :
    AllLeaves P (HashSpec.query q) := h

theorem AllLeaves.bind {α β : Type} {P : α → Prop} {Q : β → Prop}
    {mx : OracleComp HashSpec α} {my : α → OracleComp HashSpec β}
    (hx : AllLeaves P mx) (hy : ∀ a, P a → AllLeaves Q (my a)) :
    AllLeaves Q (mx >>= my) := by
  induction mx using OracleComp.inductionOn with
  | pure a => exact hy a hx
  | query_bind q cont ih =>
    intro ans
    exact ih ans (hx ans)

theorem AllLeaves.map {α β : Type} {P : α → Prop} {Q : β → Prop} {f : α → β}
    {mx : OracleComp HashSpec α} (hx : AllLeaves P mx) (hf : ∀ a, P a → Q (f a)) :
    AllLeaves Q (f <$> mx) := by
  rw [map_eq_bind_pure_comp]
  exact hx.bind fun a ha => AllLeaves.pure (hf a ha)

theorem AllLeaves.mono {α : Type} {P Q : α → Prop} {mx : OracleComp HashSpec α}
    (hx : AllLeaves P mx) (h : ∀ a, P a → Q a) : AllLeaves Q mx := by
  induction mx using OracleComp.inductionOn with
  | pure a => exact h a hx
  | query_bind q cont ih => intro ans; exact ih ans (hx ans)

theorem AllLeaves.eval {α : Type} {P : α → Prop} {mx : OracleComp HashSpec α}
    (hx : AllLeaves P mx) (hash : Hash) : P (evalWithAnswerFn hash mx) := by
  induction mx using OracleComp.inductionOn with
  | pure a => exact hx
  | query_bind q cont ih =>
    have hq : evalWithAnswerFn hash (liftM (OracleSpec.query q) : OracleComp HashSpec _) = hash q := by
      simp [evalWithAnswerFn]
    rw [evalWithAnswerFn_bind, hq]
    exact ih (hash q) (hx (hash q))

theorem bind_congr_of_AllLeaves {α β : Type} {P : α → Prop}
    {mx : OracleComp HashSpec α} {f g : α → OracleComp HashSpec β}
    (hx : AllLeaves P mx) (h : ∀ a, P a → f a = g a) :
    (mx >>= f) = (mx >>= g) := by
  induction mx using OracleComp.inductionOn with
  | pure a => exact h a hx
  | query_bind q cont ih =>
    simp only [bind_assoc]
    congr 1; funext ans
    exact ih ans (hx ans)

/-! ### 2. `Trace` and `Runs` Execution Refinement Relation -/

structure Trace (α : Type) where
  val : α
  steps : Nat
  cycles : Nat
  blocks : Nat

@[simp] theorem Execution.charge_zero (r : Execution) : r.charge 0 0 = r := by
  cases r; simp [Execution.charge]

theorem Execution.charge_charge (r : Execution) (c1 b1 c2 b2 : Nat) :
    (r.charge c2 b2).charge c1 b1 = r.charge (c1 + c2) (b1 + b2) := by
  cases r; simp [Execution.charge, Nat.add_assoc]

/-- Single-pass execution refinement relation for `Riscv.execute`.
Starting from `s` with any `fuel ≥ maxSteps`, `execute img fuel s` performs the exact same
oracle queries as `spec`, arriving at `post a` with exact compression blocks and bounded
steps (`≤ maxSteps`) and cycles (`≤ maxCycs`). -/
def Runs (img : Image) (s : MachineState) {α : Type}
    (spec : OracleComp HashSpec α) (post : α → MachineState)
    (maxSteps maxCycs : Nat) : Prop :=
  ∃ tr : OracleComp HashSpec (Trace α),
    (fun t => (t.val, t.blocks)) <$> tr = trackBlocks spec ∧
    AllLeaves (fun t => t.steps ≤ maxSteps ∧ t.cycles ≤ maxCycs) tr ∧
    ∀ fuel, maxSteps ≤ fuel →
      execute img fuel s =
        tr >>= fun t =>
          (fun r => r.charge t.cycles t.blocks) <$> execute img (fuel - t.steps) (post t.val)

theorem Runs.ret (img : Image) (s : MachineState) {α : Type} (a : α) :
    Runs img s (pure a) (fun _ => s) 0 0 := by
  refine ⟨pure (Trace.mk a 0 0 0), by simp, AllLeaves.pure ⟨le_refl _, le_refl _⟩, fun fuel _ => ?_⟩
  simp only [pure_bind, Nat.sub_zero, Execution.charge_zero, map_eq_bind_pure_comp,
    Function.comp_def, bind_pure]

theorem Runs.weaken {img : Image} {s : MachineState} {α : Type}
    {spec : OracleComp HashSpec α} {post : α → MachineState}
    {s1 c1 s2 c2 : Nat} (h : Runs img s spec post s1 c1)
    (hs : s1 ≤ s2) (hc : c1 ≤ c2) :
    Runs img s spec post s2 c2 := by
  rcases h with ⟨tr, href, hbd, hex⟩
  exact ⟨tr, href, hbd.mono fun t ht => ⟨le_trans ht.1 hs, le_trans ht.2 hc⟩,
    fun fuel hfuel => hex fuel (le_trans hs hfuel)⟩

theorem Runs.congr_spec {img : Image} {s : MachineState} {α : Type}
    {spec1 spec2 : OracleComp HashSpec α} {post : α → MachineState} {ms mc : Nat}
    (h : Runs img s spec1 post ms mc) (heq : spec1 = spec2) :
    Runs img s spec2 post ms mc := heq ▸ h

theorem Runs.congr_post {img : Image} {s : MachineState} {α : Type}
    {spec : OracleComp HashSpec α} {post1 post2 : α → MachineState} {ms mc : Nat}
    (h : Runs img s spec post1 ms mc) (heq : ∀ a, post1 a = post2 a) :
    Runs img s spec post2 ms mc := by
  have hfun : post1 = post2 := funext heq
  exact hfun ▸ h

theorem Runs.bind {img : Image} {s : MachineState} {α β : Type}
    {m1 : OracleComp HashSpec α} {m2 : α → OracleComp HashSpec β}
    {post1 : α → MachineState} {post2 : β → MachineState}
    {s1 c1 s2 c2 : Nat}
    (h1 : Runs img s m1 post1 s1 c1)
    (h2 : ∀ a, Runs img (post1 a) (m2 a) post2 s2 c2) :
    Runs img s (m1 >>= m2) post2 (s1 + s2) (c1 + c2) := by
  rcases h1 with ⟨tr1, href1, hbd1, hex1⟩
  choose tr2 href2 hbd2 hex2 using h2
  let tr : OracleComp HashSpec (Trace β) :=
    tr1 >>= fun t1 =>
      (fun t2 => ⟨t2.val, t1.steps + t2.steps, t1.cycles + t2.cycles, t1.blocks + t2.blocks⟩) <$>
        tr2 t1.val
  refine ⟨tr, ?_, ?_, ?_⟩
  · -- refines
    rw [trackBlocks_bind, ← href1]
    simp only [tr, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    congr 1; funext t1
    have hr := href2 t1.val
    rw [← hr]
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
  · -- bounded
    refine hbd1.bind fun t1 ht1 => ?_
    exact (hbd2 t1.val).map fun t2 ht2 => ⟨Nat.add_le_add ht1.1 ht2.1, Nat.add_le_add ht1.2 ht2.2⟩
  · -- exec
    intro fuel hfuel
    rw [hex1 fuel (by omega)]
    simp only [tr, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    refine bind_congr_of_AllLeaves hbd1 fun t1 ht1 => ?_
    rw [hex2 t1.val (fuel - t1.steps) (by omega)]
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    congr 1; funext t2
    rw [Nat.sub_sub]
    congr 1; funext r
    rw [Execution.charge_charge]

theorem Runs.seq {img : Image} {s1 s2 : MachineState} {β : Type}
    {m2 : OracleComp HashSpec β} {post2 : β → MachineState}
    {st1 cy1 st2 cy2 : Nat}
    (h1 : Runs img s1 (pure ()) (fun _ => s2) st1 cy1)
    (h2 : Runs img s2 m2 post2 st2 cy2) :
    Runs img s1 m2 post2 (st1 + st2) (cy1 + cy2) := by
  have hb := Runs.bind h1 (fun _ => h2)
  simpa using hb

theorem Runs.map {img : Image} {s : MachineState} {α β : Type}
    {m : OracleComp HashSpec α} {post : β → MachineState} (f : α → β)
    {ms mc : Nat}
    (h : Runs img s m (fun a => post (f a)) ms mc) :
    Runs img s (f <$> m) post ms mc := by
  rcases h with ⟨tr, href, hbd, hex⟩
  let tr' : OracleComp HashSpec (Trace β) :=
    (fun t => ⟨f t.val, t.steps, t.cycles, t.blocks⟩) <$> tr
  refine ⟨tr', ?_, ?_, ?_⟩
  · rw [trackBlocks_map, ← href]
    simp only [tr', map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
  · exact hbd.map fun t ht => ht
  · intro fuel hfuel
    rw [hex fuel hfuel]
    simp only [tr', map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]

theorem Runs.step1 {img : Image} {s : MachineState} {instr : Instr}
    (hfetch : fetch img s = some (.base instr))
    (hne_ecall : instr ≠ .ECALL)
    (hne_ebreak : instr ≠ .EBREAK)
    (hne_csrs : ∀ c r, instr ≠ .CSRS c r)
    (hne_li : ∀ r w, instr ≠ .LI r w)
    (hne_mv : ∀ r1 r2, instr ≠ .MV r1 r2)
    (hne_nop : instr ≠ .NOP)
    (hmem : memoryArgumentsValid s instr = true)
    (hcyc : instructionCycles (.base instr) = 1) :
    Runs img s (pure ()) (fun _ => execInstrBr s instr) 1 1 := by
  have hord : ordinaryStep s (.base instr) = some (execInstrBr s instr) := by
    cases instr <;> first
      | exact absurd rfl hne_ecall
      | exact absurd rfl hne_ebreak
      | exact absurd rfl (hne_csrs _ _)
      | exact absurd rfl (hne_li _ _)
      | exact absurd rfl (hne_mv _ _)
      | exact absurd rfl hne_nop
      | simp [ordinaryStep, hmem]
  refine ⟨pure (Trace.mk () 1 1 0), by simp, AllLeaves.pure ⟨le_refl _, le_refl _⟩, fun fuel hfuel => ?_⟩
  obtain ⟨fuel', rfl⟩ := Nat.exists_eq_add_of_le' hfuel
  simp only [execute, hfetch, pure_bind, show fuel' + 1 - 1 = fuel' by omega]
  cases instr with
  | ECALL => exact absurd rfl hne_ecall
  | _ =>
    simp only [hord, hcyc, map_eq_bind_pure_comp, Function.comp_def]

theorem Runs.hash {img : Image} {s : MachineState} {q : Query}
    (hfetch : fetch img s = some (.base .ECALL))
    (hx5 : s.getReg .x5 = 0#64)
    (hvalid : hashArgumentsValid s = true)
    (hq : hashInput s = q) :
    Runs img s (queryH q) (fun ans => writeHash s ans)
      1 (ORACLE_QUERY_RISCV_CYCLES * q.blocks) := by
  let tr : OracleComp HashSpec (Trace (BitVec 256)) :=
    (fun ans => ⟨ans, 1, ORACLE_QUERY_RISCV_CYCLES * q.blocks, q.blocks⟩) <$> queryH q
  refine ⟨tr, ?_, ?_, ?_⟩
  · rw [trackBlocks_query]
    simp only [tr, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
  · exact (AllLeaves.query (q := q) (P := fun _ => True) fun _ => trivial).map
      fun _ _ => ⟨le_refl _, le_refl _⟩
  · intro fuel hfuel
    obtain ⟨fuel', rfl⟩ := Nat.exists_eq_add_of_le' hfuel
    subst hq
    simp only [tr, queryH, execute, hfetch, hx5, hvalid,
      show (decide (0#64 = 0) && true) = true by rfl, ↓reduceIte,
      show fuel' + 1 - 1 = fuel' by omega,
      map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]

/-- Conclude ALL FOUR machine refinement goals (`SpecRefines`, `CompressionRefines`,
`cycles ≤ maxCycs + 1`, `steps ≤ maxSteps + 1`) from a single `Runs` proof terminating at `HALT`! -/
theorem Runs.halt {sub : Submission} {p : Program} {input : Input sub.sizes p}
    {α : Type} {spec : OracleComp HashSpec α} {post : α → MachineState}
    {outFn : α → Option (Output sub.sizes p)}
    {maxSteps maxCycs : Nat}
    (hruns : Runs (sub.image p) (initialState sub p input) spec post maxSteps maxCycs)
    (hfuel : maxSteps + 1 ≤ CYCLE_LIMIT)
    (hhalt : ∀ a,
      fetch (sub.image p) (post a) = some (.base .ECALL) ∧
      (post a).getReg .x5 = 1#64 ∧
      ((post a).getReg .x10 = 0#64 → outFn a = some (readOutput sub.sizes sub.layout p (post a))) ∧
      ((post a).getReg .x10 ≠ 0#64 → outFn a = none)) :
    ((fun r => r.output) <$> sub.run p input = outFn <$> spec) ∧
    (∀ hash, (evalWithAnswerFn hash (sub.run p input)).compressions = evalBlocks hash spec) ∧
    (∀ hash, (evalWithAnswerFn hash (sub.run p input)).cycles ≤ maxCycs + 1) := by
  rcases hruns with ⟨tr, href, hbd, hex⟩
  have hex_full :
      Riscv.execute (sub.image p) CYCLE_LIMIT (initialState sub p input) =
        tr >>= fun t =>
          pure { exit := if (post t.val).getReg .x10 = 0#64 then .success else .failure
                 state := post t.val
                 cycles := t.cycles + 1
                 compressions := t.blocks } := by
    rw [hex CYCLE_LIMIT (by omega)]
    refine bind_congr_of_AllLeaves hbd fun t ht => ?_
    have hrem : 1 ≤ CYCLE_LIMIT - t.steps := by omega
    obtain ⟨rem', hrem'⟩ := Nat.exists_eq_add_of_le' hrem
    rw [hrem']
    obtain ⟨hf, hx5, _, _⟩ := hhalt t.val
    simp only [execute, hf, hx5]
    have hne0 : (decide (1#64 = 0) && hashArgumentsValid (post t.val)) = false := by simp
    rw [hne0, if_neg (by decide), if_pos (by decide), map_pure]
    simp only [Execution.charge, Nat.add_zero]
    congr 1
  have hrun_eq :
      sub.run p input =
        tr >>= fun t =>
          pure ⟨outFn t.val, t.cycles + 1, t.blocks⟩ := by
    unfold Submission.run
    rw [hex_full]
    simp only [bind_assoc, pure_bind]
    congr 1; funext t
    obtain ⟨_, _, hok, hno⟩ := hhalt t.val
    by_cases h10 : (post t.val).getReg .x10 = 0#64
    · simp [h10, hok h10]
    · simp [h10, hno h10]
  refine ⟨?_, ?_, ?_⟩
  · rw [hrun_eq]
    have hfst : (fun t => t.val) <$> tr = spec := by
      have h1 := congrArg (fun m => Prod.fst <$> m) href
      rw [fst_map_trackBlocks] at h1
      simpa only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def] using h1
    rw [← hfst]
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
  · intro hash
    rw [hrun_eq, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    have hbl := congrArg (fun m => (evalWithAnswerFn hash m).2) href
    rw [evalWithAnswerFn_map, evalWithAnswerFn_trackBlocks] at hbl
    exact hbl
  · intro hash
    rw [hrun_eq, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    have hleaf := hbd.eval hash
    dsimp only
    omega

/-! ### 3. Relocatable Code Slices (`CodeAt`) & Step Helpers -/

/-- `CodeAt img base instrs` asserts that `instrs` are encoded contiguously starting at byte
address `base` inside `img.code`, and every instruction belongs to our verified RV64I subset. -/
def CodeAt (img : Image) (base : Nat) (instrs : List Instr) : Prop :=
  base % 4 = 0 ∧ 0x1000 ≤ base ∧
  ∀ (k : Nat) (hk : k < instrs.length),
    img.code[(base - 0x1000) / 4 + k]? = some (encode instrs[k]) ∧ Supported instrs[k]

theorem fetch_of_codeAt {img : Image} {base : Nat} {instrs : List Instr}
    (hcode : CodeAt img base instrs) {k : Nat} (hk : k < instrs.length)
    {s : MachineState} (hpc : s.pc = BitVec.ofNat 64 (base + 4 * k))
    (hlt : base + 4 * k < 2 ^ 64) :
    fetch img s = some (.base instrs[k]) := by
  rcases hcode with ⟨hmod, hge, hget⟩
  obtain ⟨hword, hsup⟩ := hget k hk
  unfold fetch
  have hpc_nat : s.pc.toNat = base + 4 * k := by
    rw [hpc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hcond : 0x1000 ≤ s.pc.toNat ∧ s.pc.toNat % 4 = 0 := by omega
  have hidx : (s.pc.toNat - 0x1000) / 4 = (base - 0x1000) / 4 + k := by omega
  rw [if_pos hcond, hidx, hword]
  exact decodeInstruction_encode hsup

theorem codeAt_assemble (prog : List Instr) (hsup : ∀ i ∈ prog, Supported i) :
    CodeAt (assemble prog) 0x1000 prog := by
  refine ⟨by decide, le_refl _, fun k hk => ?_⟩
  simp only [Nat.sub_self, Nat.zero_div, Nat.zero_add, assemble]
  rw [List.getElem?_eq_getElem (by simpa using hk)]
  simp only [List.getElem_map]
  exact ⟨trivial, hsup prog[k] (List.getElem_mem hk)⟩

theorem CodeAt.append_left {img : Image} {base : Nat} {xs ys : List Instr}
    (h : CodeAt img base (xs ++ ys)) : CodeAt img base xs := by
  rcases h with ⟨hmod, hge, hget⟩
  refine ⟨hmod, hge, fun k hk => ?_⟩
  have hlt : k < (xs ++ ys).length := by simp; omega
  have hg := hget k hlt
  simpa [List.getElem_append_left hk] using hg

theorem CodeAt.append_right {img : Image} {base : Nat} {xs ys : List Instr}
    (h : CodeAt img base (xs ++ ys)) : CodeAt img (base + 4 * xs.length) ys := by
  rcases h with ⟨hmod, hge, hget⟩
  refine ⟨by omega, by omega, fun k hk => ?_⟩
  have hlt : xs.length + k < (xs ++ ys).length := by simp; omega
  have hg := hget (xs.length + k) hlt
  have hidx : (base + 4 * xs.length - 0x1000) / 4 + k = (base - 0x1000) / 4 + (xs.length + k) := by omega
  rw [hidx]
  have hel : (xs ++ ys)[xs.length + k] = ys[k] := by
    rw [List.getElem_append_right (by omega)]
    simp
  simpa [hel] using hg

theorem instructionCycles_base_of_supported {i : Instr} (h : Supported i) :
    instructionCycles (.base i) = 1 := by
  cases i <;> first | exact False.elim h | rfl

theorem memoryArgumentsValid_of_nonmem (s : MachineState) {i : Instr}
    (h : memAccess s i = none) : memoryArgumentsValid s i = true := by
  simp [memoryArgumentsValid, h]

theorem memoryArgumentsValid_ld (s : MachineState) (rd rs1 : Reg) (off : BitVec 12)
    (halign : (s.getReg rs1 + signExtend12 off).toNat % 8 = 0)
    (hbound : (s.getReg rs1 + signExtend12 off).toNat + 8 ≤ MEMORY_BYTES) :
    memoryArgumentsValid s (.LD rd rs1 off) = true := by
  simp only [memoryArgumentsValid, memAccess, accessValid, rangeValid, halign, hbound,
    decide_true, Bool.and_self]

theorem memoryArgumentsValid_sd (s : MachineState) (rs1 rs2 : Reg) (off : BitVec 12)
    (halign : (s.getReg rs1 + signExtend12 off).toNat % 8 = 0)
    (hbound : (s.getReg rs1 + signExtend12 off).toNat + 8 ≤ MEMORY_BYTES) :
    memoryArgumentsValid s (.SD rs1 rs2 off) = true := by
  simp only [memoryArgumentsValid, memAccess, accessValid, rangeValid, halign, hbound,
    decide_true, Bool.and_self]

/-! ### 4. Memory, Buffer, and Query Bridges -/

theorem alignToDword_add (base j : Nat) (halign : base % 8 = 0) (hj : j < 8)
    (_hlt : base + j < 2 ^ 64) :
    alignToDword (BitVec.ofNat 64 (base + j)) = BitVec.ofNat 64 base := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [alignToDword, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat,
    hi, decide_true, Bool.true_and]
  by_cases h3 : i < 3
  · have h7 : Nat.testBit 7 i = true := by interval_cases i <;> decide
    have hb0 : base.testBit i = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      interval_cases i <;> simp <;> omega
    change ((base + j).testBit i && !Nat.testBit 7 i) = base.testBit i
    rw [h7, hb0]; simp
  · have h7 : Nat.testBit 7 i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : 7 < 2 ^ 3) (Nat.pow_le_pow_right (by omega) (by omega)))
    change ((base + j).testBit i && !Nat.testBit 7 i) = base.testBit i
    rw [h7, Bool.not_false, Bool.and_true]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hdvd : 8 ∣ 2 ^ i := by
      have : 8 = 2 ^ 3 := rfl; rw [this]; exact Nat.pow_dvd_pow 2 (by omega)
    obtain ⟨m, hm⟩ := hdvd
    have hdiv : (base + j) / 2 ^ i = base / 2 ^ i := by
      rw [hm, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      have h3' : (base + j) / 8 = base / 8 := by omega
      rw [h3']
    rw [hdiv]

theorem byteOffset_add (base j : Nat) (halign : base % 8 = 0) (hj : j < 8)
    (hlt : base + j < 2 ^ 64) :
    byteOffset (BitVec.ofNat 64 (base + j)) = j := by
  unfold byteOffset
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
    show (7 : Nat) % 2 ^ 64 = 7 by omega]
  have hand : (base + j) &&& 7 = (base + j) % 8 := by
    simpa [show (8 : Nat) = 2 ^ 3 by decide] using Nat.and_two_pow_sub_one_eq_mod (base + j) 3
  rw [hand]; omega

theorem getByte_of_aligned (s : MachineState) (base j : Nat) (halign : base % 8 = 0)
    (hj : j < 8) (hlt : base + j < 2 ^ 64) :
    s.getByte (BitVec.ofNat 64 (base + j)) =
      (s.getMem (BitVec.ofNat 64 base)).extractLsb' (8 * j) 8 := by
  unfold MachineState.getByte extractByte
  rw [alignToDword_add base j halign hj hlt, byteOffset_add base j halign hj hlt]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  congr 1; omega

private theorem sum_range_bytes_lt (n : Nat) (f : Nat → Nat) (hf : ∀ j, f j < 2 ^ 8) :
    (∑ j ∈ Finset.range n, f j * 2 ^ (8 * j)) < 2 ^ (8 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hpow : 2 ^ (8 * (n + 1)) = 256 * 2 ^ (8 * n) := by
      rw [show 8 * (n + 1) = 8 + 8 * n by omega, Nat.pow_add]
    have hmul : f n * 2 ^ (8 * n) ≤ 255 * 2 ^ (8 * n) :=
      Nat.mul_le_mul_right _ (by have := hf n; omega)
    omega

private theorem testBit_sum_range_bytes (f : Nat → Nat) (hf : ∀ j, f j < 2 ^ 8)
    (bit : Nat) (hbit : bit < 64) :
    (∑ j ∈ Finset.range 8, f j * 2 ^ (8 * j)).testBit bit = (f (bit / 8)).testBit (bit % 8) := by
  have hk8 : bit / 8 < 8 := by omega
  have hrem : bit % 8 < 8 := by omega
  have hsplit : (∑ j ∈ Finset.range 8, f j * 2 ^ (8 * j)) =
      (∑ j ∈ Finset.range (bit / 8), f j * 2 ^ (8 * j)) +
      f (bit / 8) * 2 ^ (8 * (bit / 8)) +
      (∑ j ∈ Finset.range (7 - bit / 8), f (bit / 8 + 1 + j) * 2 ^ (8 * (bit / 8 + 1 + j))) := by
    have hr : Finset.range 8 = Finset.range (bit / 8 + 1 + (7 - bit / 8)) := by congr 1; omega
    rw [hr, Finset.sum_range_add, Finset.sum_range_succ]
  have hdiv :
      (∑ j ∈ Finset.range 8, f j * 2 ^ (8 * j)) / 2 ^ (8 * (bit / 8)) % 2 ^ 8 = f (bit / 8) := by
    rw [hsplit]
    have hlo := sum_range_bytes_lt (bit / 8) f hf
    have hhi : 2 ^ (8 * (bit / 8 + 1)) ∣
        (∑ j ∈ Finset.range (7 - bit / 8), f (bit / 8 + 1 + j) * 2 ^ (8 * (bit / 8 + 1 + j))) := by
      apply Finset.dvd_sum; intro j _
      exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (by omega)) _
    obtain ⟨q, hq⟩ := hhi
    rw [hq, show 8 * (bit / 8 + 1) = 8 + 8 * (bit / 8) by omega, Nat.pow_add]
    have hre :
        (∑ j ∈ Finset.range (bit / 8), f j * 2 ^ (8 * j)) +
        f (bit / 8) * 2 ^ (8 * (bit / 8)) + 2 ^ 8 * 2 ^ (8 * (bit / 8)) * q =
        (∑ j ∈ Finset.range (bit / 8), f j * 2 ^ (8 * j)) +
        (f (bit / 8) + 2 ^ 8 * q) * 2 ^ (8 * (bit / 8)) := by ring
    rw [hre, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlo, Nat.zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf (bit / 8))]
  have htb := congrArg (fun m => m.testBit (bit % 8)) hdiv
  simp only [Nat.testBit_mod_two_pow, hrem, decide_true, Bool.true_and,
    ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
    show 8 * (bit / 8) + bit % 8 = bit by omega] at htb
  exact htb

/-- `readBuffer` on an 8-byte-aligned multiple of 8 bytes equals `packWords` of the memory words! -/
theorem readBuffer_eq_packWords (s : MachineState) (base m : Nat) (halign : base % 8 = 0)
    (hlt : base + 8 * m < 2 ^ 64) :
    readBuffer s base (8 * m) =
      packWords (fun i : Fin m => s.getMem (BitVec.ofNat 64 (base + 8 * i.val))) := by
  have hsum_rd :
      (∑ i ∈ Finset.range (8 * m), (s.getByte (BitVec.ofNat 64 (base + i))).toNat * 2 ^ (8 * i)) =
      (∑ w : Fin m, (s.getMem (BitVec.ofNat 64 (base + 8 * w.val))).toNat * 2 ^ (64 * w.val)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [show 8 * (m + 1) = 8 * m + 8 by omega, Finset.sum_range_add]
      rw [ih (by omega)]
      refine congrArg (_ + ·) ?_
      set w := s.getMem (BitVec.ofNat 64 (base + 8 * m))
      have hbytes :
          (∑ j ∈ Finset.range 8, (s.getByte (BitVec.ofNat 64 (base + (8 * m + j)))).toNat * 2 ^ (8 * (8 * m + j))) =
          (∑ j ∈ Finset.range 8, (w.extractLsb' (8 * j) 8).toNat * 2 ^ (8 * j)) * 2 ^ (64 * m) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj8 : j < 8 := Finset.mem_range.mp hj
        have hadd : base + (8 * m + j) = (base + 8 * m) + j := by omega
        rw [hadd, getByte_of_aligned s (base + 8 * m) j (by omega) hj8 (by omega)]
        rw [show 8 * (8 * m + j) = 8 * j + 64 * m by omega, Nat.pow_add, mul_assoc]
      rw [hbytes]
      refine congrArg (· * 2 ^ (64 * m)) ?_
      have hlt64 : (∑ j ∈ Finset.range 8, (w.extractLsb' (8 * j) 8).toNat * 2 ^ (8 * j)) < 2 ^ 64 :=
        sum_range_bytes_lt 8 (fun j => (w.extractLsb' (8 * j) 8).toNat) (fun j => (w.extractLsb' (8 * j) 8).isLt)
      have hbv : BitVec.ofNat 64 (∑ j ∈ Finset.range 8, (w.extractLsb' (8 * j) 8).toNat * 2 ^ (8 * j)) = w := by
        apply BitVec.eq_of_getLsbD_eq
        intro k hk
        simp only [BitVec.getLsbD_ofNat, hk, decide_true, Bool.true_and]
        rw [testBit_sum_range_bytes (fun j => (w.extractLsb' (8 * j) 8).toNat)
          (fun j => (w.extractLsb' (8 * j) 8).isLt) k hk]
        change (w.extractLsb' (8 * (k / 8)) 8).getLsbD (k % 8) = w.getLsbD k
        rw [BitVec.getLsbD_extractLsb', decide_eq_true (show k % 8 < 8 by omega), Bool.true_and,
          show 8 * (k / 8) + k % 8 = k by omega]
      have hnat := congrArg BitVec.toNat hbv
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at hnat
      exact hnat
  exact congrArg (BitVec.ofNat (8 * (8 * m))) hsum_rd

theorem hashInput_eq_queryOfWords (s : MachineState) (base k : Nat)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 base)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 (64 * (k + 1)))
    (halign : base % 8 = 0)
    (hbound : base + 64 * (k + 1) ≤ MEMORY_BYTES) :
    hashInput s = queryOfWords k (fun i => s.getMem (BitVec.ofNat 64 (base + 8 * i.val))) := by
  have h11 : (s.getReg .x11).toNat = 64 * (k + 1) := by
    rw [ha1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [MEMORY_BYTES] at hbound; omega)]
  have h10 : (s.getReg .x10).toNat = base := by
    rw [ha0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [MEMORY_BYTES] at hbound; omega)]
  have hn : (s.getReg .x11).toNat / 64 - 1 = k := by rw [h11]; omega
  have hrb_cast : ∀ (n1 n2 : Nat) (h : n1 = n2),
      (⟨n1, readBuffer s base (64 * (n1 + 1))⟩ : Query) =
      ⟨n2, readBuffer s base (64 * (n2 + 1))⟩ := by
    intro n1 n2 h; subst h; rfl
  unfold hashInput queryOfWords
  rw [h10]
  rw [hrb_cast _ k hn]
  congr 1
  have hrd := readBuffer_eq_packWords s base (8 * (k + 1)) halign
    (by dsimp [MEMORY_BYTES] at hbound; omega)
  have hgen : ∀ (a b : Nat) (h : a = b) (x : Bytes a),
      readBuffer s base a = x → readBuffer s base b = cast (congrArg Bytes h) x := by
    intro a b h; subst h; intro x hx; exact hx
  exact hgen (8 * (8 * (k + 1))) (64 * (k + 1)) (by ring) _ hrd

theorem hashInput_eq_query1 (s : MachineState) (base : Nat)
    (w0 w1 w2 w3 w4 w5 w6 w7 : U64)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 base)
    (ha1 : s.getReg .x11 = 64#64)
    (halign : base % 8 = 0)
    (hbound : base + 64 ≤ MEMORY_BYTES)
    (hm0 : s.getMem (BitVec.ofNat 64 (base + 0)) = w0)
    (hm1 : s.getMem (BitVec.ofNat 64 (base + 8)) = w1)
    (hm2 : s.getMem (BitVec.ofNat 64 (base + 16)) = w2)
    (hm3 : s.getMem (BitVec.ofNat 64 (base + 24)) = w3)
    (hm4 : s.getMem (BitVec.ofNat 64 (base + 32)) = w4)
    (hm5 : s.getMem (BitVec.ofNat 64 (base + 40)) = w5)
    (hm6 : s.getMem (BitVec.ofNat 64 (base + 48)) = w6)
    (hm7 : s.getMem (BitVec.ofNat 64 (base + 56)) = w7) :
    hashInput s = query1 w0 w1 w2 w3 w4 w5 w6 w7 := by
  rw [hashInput_eq_queryOfWords s base 0 ha0 (by simpa using ha1) halign (by simpa using hbound)]
  unfold query1
  congr 1; funext ⟨i, hi⟩
  interval_cases i <;> simpa using ‹_›

theorem hashArgumentsValid_of (s : MachineState) (src bytes dst : Nat)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 src)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 bytes)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 dst)
    (hs8 : src % 8 = 0) (hbpos : 0 < bytes) (hb64 : bytes % 64 = 0)
    (hsb : src + bytes ≤ MEMORY_BYTES)
    (hd8 : dst % 8 = 0) (hdb : dst + 32 ≤ MEMORY_BYTES) :
    hashArgumentsValid s = true := by
  have h10 : (s.getReg .x10).toNat = src := by
    rw [ha0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [MEMORY_BYTES] at hsb; omega)]
  have h11 : (s.getReg .x11).toNat = bytes := by
    rw [ha1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [MEMORY_BYTES] at hsb; omega)]
  have h12 : (s.getReg .x12).toNat = dst := by
    rw [ha2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [MEMORY_BYTES] at hdb; omega)]
  unfold hashArgumentsValid rangeValid
  simp [h10, h11, h12, hs8, hbpos, hb64, hsb, hd8, hdb]

/-! ### 5. `writeHash`, `writeBytesAsWords`, and `readBuffer` Output Bridges -/

theorem writeHash_pc (s : MachineState) (ans : BitVec 256) :
    (writeHash s ans).pc = s.pc + 4 := by
  unfold writeHash; rfl

theorem writeHash_getReg (s : MachineState) (ans : BitVec 256) (r : Reg) :
    (writeHash s ans).getReg r = s.getReg r := by
  have hww : ∀ (st : MachineState) (a : Word) (ws : List Word),
      (st.writeWords a ws).getReg r = st.getReg r := by
    intro st a ws; induction ws generalizing st a with
    | nil => rfl
    | cons w ws ih => simp [MachineState.writeWords, ih]; cases r <;> rfl
  unfold writeHash
  rw [MachineState.getReg_setPC, hww]

theorem bv64_add_ofNat (a b : Nat) (h : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega), Nat.mod_eq_of_lt h]

theorem bv64_add_8 (a : Nat) (h : a + 8 < 2 ^ 64) :
    BitVec.ofNat 64 a + 8 = BitVec.ofNat 64 (a + 8) :=
  bv64_add_ofNat a 8 h

theorem bv64_ne_ofNat {a b : Nat} (hne : a ≠ b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
  intro h; have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact hne this

theorem writeHash_getMem_0 (s : MachineState) (ans : BitVec 256) (dst : Nat)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 dst) (hbound : dst + 32 ≤ MEMORY_BYTES) :
    (writeHash s ans).getMem (BitVec.ofNat 64 dst) = wordOf256 ans 0 := by
  have hd : dst + 32 < 2 ^ 64 := by dsimp [MEMORY_BYTES] at hbound; omega
  unfold writeHash wordOf256
  simp only [ha2, MachineState.writeWords, MachineState.getMem_setPC]
  rw [bv64_add_8 dst (by omega), bv64_add_8 (dst + 8) (by omega),
    bv64_add_8 (dst + 8 + 8) (by omega)]
  rw [MachineState.getMem_setMem_ne (bv64_ne_ofNat (by omega) (by omega) (by omega)),
    MachineState.getMem_setMem_ne (bv64_ne_ofNat (by omega) (by omega) (by omega)),
    MachineState.getMem_setMem_ne (bv64_ne_ofNat (by omega) (by omega) (by omega)),
    MachineState.getMem_setMem_eq]

theorem writeHash_getMem_1 (s : MachineState) (ans : BitVec 256) (dst : Nat)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 dst) (hbound : dst + 32 ≤ MEMORY_BYTES) :
    (writeHash s ans).getMem (BitVec.ofNat 64 (dst + 8)) = wordOf256 ans 1 := by
  have hd : dst + 32 < 2 ^ 64 := by dsimp [MEMORY_BYTES] at hbound; omega
  unfold writeHash wordOf256
  simp only [ha2, MachineState.writeWords, MachineState.getMem_setPC]
  rw [bv64_add_8 dst (by omega), bv64_add_8 (dst + 8) (by omega),
    bv64_add_8 (dst + 8 + 8) (by omega)]
  rw [MachineState.getMem_setMem_ne (bv64_ne_ofNat (by omega) (by omega) (by omega)),
    MachineState.getMem_setMem_ne (bv64_ne_ofNat (by omega) (by omega) (by omega)),
    MachineState.getMem_setMem_eq]

theorem writeHash_getMem_2 (s : MachineState) (ans : BitVec 256) (dst : Nat)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 dst) (hbound : dst + 32 ≤ MEMORY_BYTES) :
    (writeHash s ans).getMem (BitVec.ofNat 64 (dst + 16)) = wordOf256 ans 2 := by
  have hd : dst + 32 < 2 ^ 64 := by dsimp [MEMORY_BYTES] at hbound; omega
  unfold writeHash wordOf256
  simp only [ha2, MachineState.writeWords, MachineState.getMem_setPC]
  rw [bv64_add_8 dst (by omega), bv64_add_8 (dst + 8) (by omega),
    bv64_add_8 (dst + 8 + 8) (by omega)]
  rw [MachineState.getMem_setMem_ne (bv64_ne_ofNat (by omega) (by omega) (by omega)),
    show dst + 8 + 8 = dst + 16 by omega, MachineState.getMem_setMem_eq]

theorem writeHash_getMem_3 (s : MachineState) (ans : BitVec 256) (dst : Nat)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 dst) (hbound : dst + 32 ≤ MEMORY_BYTES) :
    (writeHash s ans).getMem (BitVec.ofNat 64 (dst + 24)) = wordOf256 ans 3 := by
  have hd : dst + 32 < 2 ^ 64 := by dsimp [MEMORY_BYTES] at hbound; omega
  unfold writeHash wordOf256
  simp only [ha2, MachineState.writeWords, MachineState.getMem_setPC]
  rw [bv64_add_8 dst (by omega), bv64_add_8 (dst + 8) (by omega),
    bv64_add_8 (dst + 8 + 8) (by omega)]
  rw [show dst + 8 + 8 + 8 = dst + 24 by omega, MachineState.getMem_setMem_eq]

theorem writeHash_getMem_ne (s : MachineState) (ans : BitVec 256) (dst : Nat) (a : Word)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 dst)
    (h0 : a ≠ BitVec.ofNat 64 dst)
    (h1 : a ≠ BitVec.ofNat 64 dst + 8)
    (h2 : a ≠ BitVec.ofNat 64 dst + 8 + 8)
    (h3 : a ≠ BitVec.ofNat 64 dst + 8 + 8 + 8) :
    (writeHash s ans).getMem a = s.getMem a := by
  unfold writeHash
  simp only [ha2, MachineState.writeWords, MachineState.getMem_setPC]
  rw [MachineState.getMem_setMem_ne h3, MachineState.getMem_setMem_ne h2,
    MachineState.getMem_setMem_ne h1, MachineState.getMem_setMem_ne h0]

theorem readBuffer_pk (s : MachineState) (pk : PublicKey)
    (h0 : s.getMem 64#64 = nodeLo pk) (h1 : s.getMem 72#64 = nodeHi pk) :
    readBuffer s 64 16 = pk := by
  have h := readBuffer_eq_packWords s 64 2 (by decide) (by omega)
  change readBuffer s 64 (8 * 2) = pk
  rw [h]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h64 : i < 64
  · have hu := congrArg (fun x : U64 => x.getLsbD i)
      (unpackWord_packWords (fun k : Fin 2 => s.getMem (BitVec.ofNat 64 (64 + 8 * k.val))) ⟨0, by decide⟩)
    simp only [unpackWord, Nat.mul_zero, BitVec.getLsbD_extractLsb', h64, decide_true,
      Bool.true_and, Nat.zero_add, Nat.add_zero] at hu
    rw [hu, h0, nodeLo, BitVec.getLsbD_extractLsb']
    simp [h64]
  · have hlt : i - 64 < 64 := by omega
    have hu := congrArg (fun x : U64 => x.getLsbD (i - 64))
      (unpackWord_packWords (fun k : Fin 2 => s.getMem (BitVec.ofNat 64 (64 + 8 * k.val))) ⟨1, by decide⟩)
    simp only [unpackWord, Nat.mul_one, BitVec.getLsbD_extractLsb', hlt, decide_true,
      Bool.true_and] at hu
    have hadd : 64 + (i - 64) = i := by omega
    rw [hadd] at hu
    rw [hu, h1, nodeHi, BitVec.getLsbD_extractLsb']
    simp [hlt, hadd]

private theorem sigTail_getLsbD (sig : Sig) (k : Nat) :
    (sigTail sig).getLsbD k =
      if k < 32 then sig.gCtr.getLsbD k
      else if k < 48 then (sig.wctr ⟨0, by decide⟩).getLsbD (k - 32)
      else if k < 64 then (sig.wctr ⟨1, by decide⟩).getLsbD (k - 48)
      else if k < 80 then (sig.wctr ⟨2, by decide⟩).getLsbD (k - 64)
      else if k < 96 then (sig.wctr ⟨3, by decide⟩).getLsbD (k - 80)
      else (sig.wctr ⟨4, by decide⟩).getLsbD (k - 96) := by
  unfold sigTail
  rw [BitVec.getLsbD_append]
  by_cases h32 : k < 32
  · rw [if_pos h32, if_pos h32]
  · rw [if_neg h32, if_neg h32, BitVec.getLsbD_append]
    by_cases h48 : k < 48
    · rw [if_pos (show k - 32 < 16 by omega), if_pos h48]
    · rw [if_neg (show ¬ (k - 32 < 16) by omega), if_neg h48, BitVec.getLsbD_append]
      by_cases h64 : k < 64
      · rw [if_pos (show k - 32 - 16 < 16 by omega), if_pos h64,
          show k - 32 - 16 = k - 48 by omega]
      · rw [if_neg (show ¬ (k - 32 - 16 < 16) by omega), if_neg h64, BitVec.getLsbD_append]
        by_cases h80 : k < 80
        · rw [if_pos (show k - 32 - 16 - 16 < 16 by omega), if_pos h80,
            show k - 32 - 16 - 16 = k - 64 by omega]
        · rw [if_neg (show ¬ (k - 32 - 16 - 16 < 16) by omega), if_neg h80, BitVec.getLsbD_append]
          by_cases h96 : k < 96
          · rw [if_pos (show k - 32 - 16 - 16 - 16 < 16 by omega), if_pos h96,
              show k - 32 - 16 - 16 - 16 = k - 80 by omega]
          · rw [if_neg (show ¬ (k - 32 - 16 - 16 - 16 < 16) by omega), if_neg h96,
              show k - 32 - 16 - 16 - 16 - 16 = k - 96 by omega]

/-- Reading 4414 bytes at `signature = 80` reproduces `encodeSig sig` when words `0..549`
hold `sigWords sig` and words `550..551` (addresses `4480`, `4488`) hold `sigTail sig`. -/
theorem readBuffer_sigBytes (s : MachineState) (sig : Sig)
    (hbody : ∀ w : Fin 550, s.getMem (BitVec.ofNat 64 (80 + 8 * w.val)) = sigWords sig w)
    (hg : (s.getMem 4480#64).extractLsb' 0 32 = sig.gCtr)
    (hw0 : (s.getMem 4480#64).extractLsb' 32 16 = sig.wctr ⟨0, by decide⟩)
    (hw1 : (s.getMem 4480#64).extractLsb' 48 16 = sig.wctr ⟨1, by decide⟩)
    (hw2 : (s.getMem 4488#64).extractLsb' 0 16 = sig.wctr ⟨2, by decide⟩)
    (hw3 : (s.getMem 4488#64).extractLsb' 16 16 = sig.wctr ⟨3, by decide⟩)
    (hw4 : (s.getMem 4488#64).extractLsb' 32 16 = sig.wctr ⟨4, by decide⟩) :
    readBuffer s 80 SIG_BYTES = encodeSig sig := by
  -- Prove bit-by-bit by comparing the 4400-byte body and 14-byte tail via `readBuffer_eq_packWords`!
  have h552 := readBuffer_eq_packWords s 80 552 (by decide) (by omega)
  -- Every bit `< 8 * 4414` of `readBuffer s 80 4414` equals the same bit of `readBuffer s 80 (8 * 552)`!
  have hpref : ∀ bit < 8 * SIG_BYTES,
      (readBuffer s 80 SIG_BYTES).getLsbD bit = (readBuffer s 80 (8 * 552)).getLsbD bit := by
    intro bit hbit
    unfold readBuffer
    have hsplit :
        (∑ i ∈ Finset.range (8 * 552), (s.getByte (BitVec.ofNat 64 (80 + i))).toNat * 2 ^ (8 * i)) =
        (∑ i ∈ Finset.range SIG_BYTES, (s.getByte (BitVec.ofNat 64 (80 + i))).toNat * 2 ^ (8 * i)) +
        (∑ j ∈ Finset.range 2, (s.getByte (BitVec.ofNat 64 (80 + (SIG_BYTES + j)))).toNat * 2 ^ (8 * (SIG_BYTES + j))) := by
      have h552_eq : 8 * 552 = SIG_BYTES + 2 := by unfold SIG_BYTES; omega
      rw [h552_eq, Finset.sum_range_add]
    have hbit2 : bit < 8 * (8 * 552) := by dsimp [SIG_BYTES] at hbit; omega
    simp only [BitVec.getLsbD_ofNat, hbit, hbit2, decide_true, Bool.true_and]
    rw [hsplit]
    have hdvd : 2 ^ (8 * SIG_BYTES) ∣
        (∑ j ∈ Finset.range 2, (s.getByte (BitVec.ofNat 64 (80 + (SIG_BYTES + j)))).toNat * 2 ^ (8 * (SIG_BYTES + j))) := by
      apply Finset.dvd_sum; intro j _
      apply dvd_mul_of_dvd_right
      exact Nat.pow_dvd_pow 2 (by omega)
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ (8 * SIG_BYTES) = 2 ^ bit * 2 ^ (8 * SIG_BYTES - bit) := by
      rw [← Nat.pow_add, show bit + (8 * SIG_BYTES - bit) = 8 * SIG_BYTES by omega]
    have hdiv :
        ((∑ i ∈ Finset.range SIG_BYTES, (s.getByte (BitVec.ofNat 64 (80 + i))).toNat * 2 ^ (8 * i)) +
          2 ^ (8 * SIG_BYTES) * q) / 2 ^ bit =
        (∑ i ∈ Finset.range SIG_BYTES, (s.getByte (BitVec.ofNat 64 (80 + i))).toNat * 2 ^ (8 * i)) / 2 ^ bit +
          2 ^ (8 * SIG_BYTES - bit) * q := by
      rw [hpow, mul_assoc, Nat.add_mul_div_left _ _ (by positivity)]
    rw [hdiv]
    have hsub_pos : 8 * SIG_BYTES - bit ≠ 0 := by dsimp [SIG_BYTES] at hbit ⊢; omega
    have heven : 2 ∣ 2 ^ (8 * SIG_BYTES - bit) * q :=
      dvd_mul_of_dvd_left (dvd_pow_self 2 hsub_pos) q
    obtain ⟨m, hm⟩ := heven
    rw [hm, Nat.add_mul_mod_self_left]
  apply BitVec.eq_of_getLsbD_eq
  intro bit hbit
  rw [hpref bit hbit, h552]
  set w := bit / 64
  set off := bit % 64
  have hw : w < 552 := by dsimp [SIG_BYTES] at hbit; omega
  have hoff : off < 64 := by omega
  have hu := congrArg (fun x : U64 => x.getLsbD off)
    (unpackWord_packWords (fun i : Fin 552 => s.getMem (BitVec.ofNat 64 (80 + 8 * i.val))) ⟨w, hw⟩)
  simp only [unpackWord, BitVec.getLsbD_extractLsb', hoff, decide_true, Bool.true_and] at hu
  rw [show 64 * w + off = bit by omega] at hu
  rw [hu]
  -- Match `encodeSig sig` at `bit`!
  have hbit_enc : ∀ (k : Nat) (hk : k < 8 * SIG_BYTES),
      (encodeSig sig).getLsbD k =
        if hk0 : k < 8 * 4400 then (sigWords sig ⟨k / 64, by omega⟩).getLsbD (k % 64)
        else (sigTail sig).getLsbD (k - 8 * 4400) := by
    intro k hk
    have hcast_g : ∀ {a b : Nat} (h : a = b) (x : BitVec a) (i : Nat),
        (cast (congrArg BitVec h) x).getLsbD i = x.getLsbD i := by
      intro a b h; subst h; intros; rfl
    unfold encodeSig
    rw [hcast_g (show 112 + 8 * (8 * 550) = 8 * SIG_BYTES by unfold SIG_BYTES; omega)]
    rw [BitVec.getLsbD_append]
    by_cases hk0 : k < 8 * 4400
    · rw [dif_pos hk0, if_pos (by omega)]
      have hw' : k / 64 < 550 := by omega
      have hu' := congrArg (fun x : U64 => x.getLsbD (k % 64)) (unpackWord_packWords (sigWords sig) ⟨k / 64, hw'⟩)
      simp only [unpackWord, BitVec.getLsbD_extractLsb', show k % 64 < 64 by omega,
        decide_true, Bool.true_and, show 64 * (k / 64) + k % 64 = k by omega] at hu'
      exact hu'
    · rw [dif_neg hk0, if_neg (by omega)]
  rw [hbit_enc bit hbit]
  by_cases h550 : bit < 8 * 4400
  · rw [dif_pos h550]
    exact congrArg (fun x : U64 => x.getLsbD off) (hbody ⟨w, by omega⟩)
  · rw [dif_neg h550]
    -- `w = 550` (addr `4480`) or `w = 551` (addr `4488`)!
    set k := bit - 8 * 4400
    rw [sigTail_getLsbD sig k]
    by_cases hw550 : w = 550
    · have haddr : 80 + 8 * w = 4480 := by omega
      rw [haddr]
      by_cases ho32 : off < 32
      · have h1 := congrArg (fun x : BitVec 32 => x.getLsbD off) hg
        simp only [BitVec.getLsbD_extractLsb', ho32, decide_true, Bool.true_and, Nat.zero_add] at h1
        rw [h1, if_pos (show k < 32 by omega), show k = off by omega]
      · by_cases ho48 : off < 48
        · have h1 := congrArg (fun x : BitVec 16 => x.getLsbD (off - 32)) hw0
          simp only [BitVec.getLsbD_extractLsb', show off - 32 < 16 by omega,
            decide_true, Bool.true_and, show 32 + (off - 32) = off by omega] at h1
          rw [h1, if_neg (show ¬ (k < 32) by omega), if_pos (show k < 48 by omega),
            show k - 32 = off - 32 by omega]
        · have h1 := congrArg (fun x : BitVec 16 => x.getLsbD (off - 48)) hw1
          simp only [BitVec.getLsbD_extractLsb', show off - 48 < 16 by omega,
            decide_true, Bool.true_and, show 48 + (off - 48) = off by omega] at h1
          rw [h1, if_neg (show ¬ (k < 32) by omega), if_neg (show ¬ (k < 48) by omega),
            if_pos (show k < 64 by omega), show k - 48 = off - 48 by omega]
    · have hw551 : w = 551 := by omega
      have haddr : 80 + 8 * w = 4488 := by omega
      rw [haddr]
      have ho48 : off < 48 := by dsimp [SIG_BYTES] at hbit; omega
      by_cases ho16 : off < 16
      · have h1 := congrArg (fun x : BitVec 16 => x.getLsbD off) hw2
        simp only [BitVec.getLsbD_extractLsb', ho16, decide_true, Bool.true_and, Nat.zero_add] at h1
        rw [h1, if_neg (show ¬ (k < 32) by omega), if_neg (show ¬ (k < 48) by omega),
          if_neg (show ¬ (k < 64) by omega), if_pos (show k < 80 by omega),
          show k - 64 = off by omega]
      · by_cases ho32 : off < 32
        · have h1 := congrArg (fun x : BitVec 16 => x.getLsbD (off - 16)) hw3
          simp only [BitVec.getLsbD_extractLsb', show off - 16 < 16 by omega,
            decide_true, Bool.true_and, show 16 + (off - 16) = off by omega] at h1
          rw [h1, if_neg (show ¬ (k < 32) by omega), if_neg (show ¬ (k < 48) by omega),
            if_neg (show ¬ (k < 64) by omega), if_neg (show ¬ (k < 80) by omega),
            if_pos (show k < 96 by omega), show k - 80 = off - 16 by omega]
        · have h1 := congrArg (fun x : BitVec 16 => x.getLsbD (off - 32)) hw4
          simp only [BitVec.getLsbD_extractLsb', show off - 32 < 16 by omega,
            decide_true, Bool.true_and, show 32 + (off - 32) = off by omega] at h1
          rw [h1, if_neg (show ¬ (k < 32) by omega), if_neg (show ¬ (k < 48) by omega),
            if_neg (show ¬ (k < 64) by omega), if_neg (show ¬ (k < 80) by omega),
            if_neg (show ¬ (k < 96) by omega), show k - 96 = off - 32 by omega]

/-! ### 6. `writeBytesAsWords` Input Loading Bridges -/

private theorem getLsbD_shl_byte (b : BitVec 8) (s : Word) (bit : Nat) (hbit : bit < 64) :
    (BitVec.setWidth 64 b <<< s).getLsbD bit =
      if s.toNat ≤ bit ∧ bit < s.toNat + 8 then b.getLsbD (bit - s.toNat) else false := by
  have hsh : BitVec.setWidth 64 b <<< s = BitVec.setWidth 64 b <<< s.toNat := rfl
  rw [hsh, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases hge : s.toNat ≤ bit
  · by_cases hlt : bit < s.toNat + 8
    · simp [hbit, show ¬ (bit < s.toNat) by omega, show bit - s.toNat < 64 by omega, hge, hlt]
    · have hge8 : 8 ≤ bit - s.toNat := by omega
      simp [hbit, show ¬ (bit < s.toNat) by omega, show bit - s.toNat < 64 by omega, hge, hlt,
        BitVec.getLsbD_of_ge b (bit - s.toNat) hge8]
  · simp [hbit, show bit < s.toNat by omega, hge]

theorem bytesToWordLE_extract {n : Nat} (val : Bytes n) (off : Nat) :
    bytesToWordLE ((bytes val).drop (8 * off) |>.take 8) =
      BitVec.ofNat 64 (∑ j ∈ Finset.range 8,
        (if 8 * off + j < n then (val.extractLsb' (8 * (8 * off + j)) 8).toNat else 0) * 2 ^ (8 * j)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit hbit
  unfold bytesToWordLE bytes
  set byteAt : Nat → BitVec 8 := fun k =>
    if 8 * off + k < n then val.extractLsb' (8 * (8 * off + k)) 8 else 0#8
  have hget : ∀ k < 8,
      ((((List.range n).map fun i => val.extractLsb' (8 * i) 8).drop (8 * off)).take 8)[k]?.getD 0 =
      byteAt k := by
    intro k hk
    rw [List.getElem?_take_of_lt hk, List.getElem?_drop, List.getElem?_map]
    dsimp only [byteAt]
    by_cases hlt : 8 * off + k < n
    · rw [List.getElem?_range hlt, if_pos hlt]; rfl
    · rw [List.getElem?_eq_none (by simp; omega), if_neg hlt]; rfl
  have hflt : ∀ j, (byteAt j).toNat < 2 ^ 8 := fun j => (byteAt j).isLt
  have hsum_eq :
      (∑ j ∈ Finset.range 8,
        (if 8 * off + j < n then (val.extractLsb' (8 * (8 * off + j)) 8).toNat else 0) * 2 ^ (8 * j)) =
      (∑ j ∈ Finset.range 8, (byteAt j).toNat * 2 ^ (8 * j)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [byteAt]; split_ifs <;> rfl
  rw [hsum_eq]
  simp only [hget 0 (by decide), hget 1 (by decide), hget 2 (by decide), hget 3 (by decide),
    hget 4 (by decide), hget 5 (by decide), hget 6 (by decide), hget 7 (by decide),
    BitVec.getLsbD_ofNat, hbit, decide_true, Bool.true_and,
    BitVec.getLsbD_or, BitVec.zeroExtend]
  rw [BitVec.getLsbD_setWidth, decide_eq_true hbit, Bool.true_and,
    getLsbD_shl_byte (byteAt 1) 8 bit hbit,
    getLsbD_shl_byte (byteAt 2) 16 bit hbit,
    getLsbD_shl_byte (byteAt 3) 24 bit hbit,
    getLsbD_shl_byte (byteAt 4) 32 bit hbit,
    getLsbD_shl_byte (byteAt 5) 40 bit hbit,
    getLsbD_shl_byte (byteAt 6) 48 bit hbit,
    getLsbD_shl_byte (byteAt 7) 56 bit hbit]
  simp only [show (8 : Word).toNat = 8 by decide, show (16 : Word).toNat = 16 by decide,
    show (24 : Word).toNat = 24 by decide, show (32 : Word).toNat = 32 by decide,
    show (40 : Word).toNat = 40 by decide, show (48 : Word).toNat = 48 by decide,
    show (56 : Word).toNat = 56 by decide]
  rw [testBit_sum_range_bytes (fun j => (byteAt j).toNat) hflt bit hbit]
  change _ = (byteAt (bit / 8)).getLsbD (bit % 8)
  rcases (show bit / 8 = 0 ∨ bit / 8 = 1 ∨ bit / 8 = 2 ∨ bit / 8 = 3 ∨
      bit / 8 = 4 ∨ bit / 8 = 5 ∨ bit / 8 = 6 ∨ bit / 8 = 7 by omega) with
    h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · simp [h0, show bit % 8 = bit by omega, show bit < 8 by omega, show ¬ (8 ≤ bit) by omega,
      show ¬ (16 ≤ bit) by omega, show ¬ (24 ≤ bit) by omega, show ¬ (32 ≤ bit) by omega,
      show ¬ (40 ≤ bit) by omega, show ¬ (48 ≤ bit) by omega, show ¬ (56 ≤ bit) by omega]
  · simp [h1, show bit % 8 = bit - 8 by omega,
      show 8 ≤ bit ∧ bit < 16 by omega, show ¬ (16 ≤ bit) by omega, show ¬ (24 ≤ bit) by omega,
      show ¬ (32 ≤ bit) by omega, show ¬ (40 ≤ bit) by omega, show ¬ (48 ≤ bit) by omega,
      show ¬ (56 ≤ bit) by omega]
  · simp [h2, show bit % 8 = bit - 16 by omega, BitVec.getLsbD_of_ge (byteAt 0) bit (by omega),
      show ¬ (bit < 16) by omega, show 16 ≤ bit ∧ bit < 24 by omega, show ¬ (24 ≤ bit) by omega,
      show ¬ (32 ≤ bit) by omega, show ¬ (40 ≤ bit) by omega, show ¬ (48 ≤ bit) by omega,
      show ¬ (56 ≤ bit) by omega]
  · simp [h3, show bit % 8 = bit - 24 by omega, BitVec.getLsbD_of_ge (byteAt 0) bit (by omega),
      show ¬ (bit < 16) by omega, show ¬ (bit < 24) by omega, show 24 ≤ bit ∧ bit < 32 by omega,
      show ¬ (32 ≤ bit) by omega, show ¬ (40 ≤ bit) by omega, show ¬ (48 ≤ bit) by omega,
      show ¬ (56 ≤ bit) by omega]
  · simp [h4, show bit % 8 = bit - 32 by omega, BitVec.getLsbD_of_ge (byteAt 0) bit (by omega),
      show ¬ (bit < 16) by omega, show ¬ (bit < 24) by omega, show ¬ (bit < 32) by omega,
      show 32 ≤ bit ∧ bit < 40 by omega, show ¬ (40 ≤ bit) by omega, show ¬ (48 ≤ bit) by omega,
      show ¬ (56 ≤ bit) by omega]
  · simp [h5, show bit % 8 = bit - 40 by omega, BitVec.getLsbD_of_ge (byteAt 0) bit (by omega),
      show ¬ (bit < 16) by omega, show ¬ (bit < 24) by omega, show ¬ (bit < 32) by omega,
      show ¬ (bit < 40) by omega, show 40 ≤ bit ∧ bit < 48 by omega, show ¬ (48 ≤ bit) by omega,
      show ¬ (56 ≤ bit) by omega]
  · simp [h6, show bit % 8 = bit - 48 by omega, BitVec.getLsbD_of_ge (byteAt 0) bit (by omega),
      show ¬ (bit < 16) by omega, show ¬ (bit < 24) by omega, show ¬ (bit < 32) by omega,
      show ¬ (bit < 40) by omega, show ¬ (bit < 48) by omega, show 48 ≤ bit ∧ bit < 56 by omega,
      show ¬ (56 ≤ bit) by omega]
  · simp [h7, show bit % 8 = bit - 56 by omega, BitVec.getLsbD_of_ge (byteAt 0) bit (by omega),
      show ¬ (bit < 16) by omega, show ¬ (bit < 24) by omega, show ¬ (bit < 32) by omega,
      show ¬ (bit < 40) by omega, show ¬ (bit < 48) by omega, show ¬ (bit < 56) by omega,
      show 56 ≤ bit ∧ bit < 64 by omega]

theorem writeBytesAsWords_getMem_out (s : MachineState) (base : Nat) (bs : List Byte)
    (a : Word) (hbound : base + 8 * ((bs.length + 7) / 8) + 8 < 2 ^ 64)
    (hout : a.toNat < base ∨ base + 8 * ((bs.length + 7) / 8) ≤ a.toNat) :
    (s.writeBytesAsWords (BitVec.ofNat 64 base) bs).getMem a = s.getMem a := by
  have hgen : ∀ (n : Nat) (bs : List Byte) (s : MachineState) (base : Nat),
      bs.length ≤ n → base + 8 * ((bs.length + 7) / 8) + 8 < 2 ^ 64 →
      (a.toNat < base ∨ base + 8 * ((bs.length + 7) / 8) ≤ a.toNat) →
      (s.writeBytesAsWords (BitVec.ofNat 64 base) bs).getMem a = s.getMem a := by
    intro n; induction n with
    | zero =>
      intro bs s base hlen _ _
      cases bs with
      | nil => simp
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro bs s base hlen hb ho
      cases bs with
      | nil => simp
      | cons b rest =>
        rw [MachineState.writeBytesAsWords]
        have hlen_c : (b :: rest).length = rest.length + 1 := rfl
        have hb0 : base + 8 < 2 ^ 64 := by simp only [hlen_c] at hb; omega
        rw [bv64_add_8 base hb0]
        have hlen_drop : ((b :: rest).drop 8).length ≤ n := by
          simp only [List.length_drop, hlen_c] at hlen ⊢; omega
        have hb_next : base + 8 + 8 * ((((b :: rest).drop 8).length + 7) / 8) + 8 < 2 ^ 64 := by
          simp only [List.length_drop, hlen_c] at hb ⊢; omega
        have ho_next : a.toNat < base + 8 ∨
            base + 8 + 8 * ((((b :: rest).drop 8).length + 7) / 8) ≤ a.toNat := by
          simp only [List.length_drop, hlen_c] at ho ⊢
          rcases ho with h | h
          · left; omega
          · right; omega
        rw [ih ((b :: rest).drop 8) _ (base + 8) hlen_drop hb_next ho_next]
        have hne : a ≠ BitVec.ofNat 64 base := by
          intro h; have := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
          simp only [hlen_c] at ho; omega
        rw [MachineState.getMem_setMem_ne hne]
  exact hgen bs.length bs s base le_rfl hbound hout

theorem writeBytesAsWords_getMem_word (s : MachineState) (base : Nat) (bs : List Byte)
    (w : Nat) (hw : 8 * w < bs.length) (hbound : base + 8 * ((bs.length + 7) / 8) + 8 < 2 ^ 64) :
    (s.writeBytesAsWords (BitVec.ofNat 64 base) bs).getMem (BitVec.ofNat 64 (base + 8 * w)) =
      bytesToWordLE ((bs.drop (8 * w)).take 8) := by
  induction w generalizing s base bs with
  | zero =>
    cases bs with
    | nil => simp at hw
    | cons b rest =>
      rw [MachineState.writeBytesAsWords]
      have hlen_c : (b :: rest).length = rest.length + 1 := rfl
      have hb0 : base + 8 < 2 ^ 64 := by simp only [hlen_c] at hbound; omega
      rw [bv64_add_8 base hb0]
      simp only [Nat.mul_zero, Nat.add_zero]
      have hb_next : base + 8 + 8 * ((((b :: rest).drop 8).length + 7) / 8) + 8 < 2 ^ 64 := by
        simp only [List.length_drop, hlen_c] at hbound ⊢; omega
      rw [writeBytesAsWords_getMem_out _ (base + 8) ((b :: rest).drop 8) (BitVec.ofNat 64 base)
        hb_next (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))]
      simp
  | succ w ih =>
    cases bs with
    | nil => simp at hw
    | cons b rest =>
      rw [MachineState.writeBytesAsWords]
      have hlen_c : (b :: rest).length = rest.length + 1 := rfl
      have hb0 : base + 8 < 2 ^ 64 := by simp only [hlen_c] at hbound; omega
      rw [bv64_add_8 base hb0]
      have hb_next : base + 8 + 8 * ((((b :: rest).drop 8).length + 7) / 8) + 8 < 2 ^ 64 := by
        simp only [List.length_drop, hlen_c] at hbound ⊢; omega
      rw [show base + 8 * (w + 1) = (base + 8) + 8 * w by omega]
      rw [ih _ (base + 8) ((b :: rest).drop 8) (by simp only [List.length_drop, hlen_c] at hw ⊢; omega) hb_next]
      rw [List.drop_drop, show 8 + 8 * w = 8 * (w + 1) by omega]

theorem writeBytesAsWords_bytes_full {n : Nat} (s : MachineState) (base : Nat) (val : Bytes n)
    (w : Nat) (hw : 8 * (w + 1) ≤ n) (hbound : base + n + 16 < 2 ^ 64) :
    (s.writeBytesAsWords (BitVec.ofNat 64 base) (bytes val)).getMem (BitVec.ofNat 64 (base + 8 * w)) =
      val.extractLsb' (64 * w) 64 := by
  have hlen : (bytes val).length = n := by simp [bytes]
  rw [writeBytesAsWords_getMem_word s base (bytes val) w (by omega) (by rw [hlen]; omega),
    bytesToWordLE_extract]
  apply BitVec.eq_of_getLsbD_eq
  intro bit hbit
  simp only [BitVec.getLsbD_ofNat, BitVec.getLsbD_extractLsb', hbit, decide_true, Bool.true_and]
  set f : Nat → Nat := fun j =>
    if 8 * w + j < n then (val.extractLsb' (8 * (8 * w + j)) 8).toNat else 0
  have hflt : ∀ j, f j < 2 ^ 8 := fun j => by
    dsimp [f]; split_ifs; exact (val.extractLsb' _ 8).isLt; decide
  rw [testBit_sum_range_bytes f hflt bit hbit]
  dsimp only [f]
  rw [if_pos (by omega)]
  change (val.extractLsb' (8 * (8 * w + bit / 8)) 8).getLsbD (bit % 8) = val.getLsbD (64 * w + bit)
  rw [BitVec.getLsbD_extractLsb', decide_eq_true (show bit % 8 < 8 by omega), Bool.true_and]
  congr 1; omega

theorem writeBytesAsWords_bytes_partial {n : Nat} (s : MachineState) (base : Nat) (val : Bytes n)
    (w k : Nat) (hw : 8 * w < n) (hk : 8 * w + k ≤ n) (hk8 : k ≤ 8) (hbound : base + n + 16 < 2 ^ 64) :
    ((s.writeBytesAsWords (BitVec.ofNat 64 base) (bytes val)).getMem (BitVec.ofNat 64 (base + 8 * w))).extractLsb' 0 (8 * k) =
      val.extractLsb' (64 * w) (8 * k) := by
  have hlen : (bytes val).length = n := by simp [bytes]
  rw [writeBytesAsWords_getMem_word s base (bytes val) w (by omega) (by rw [hlen]; omega),
    bytesToWordLE_extract]
  apply BitVec.eq_of_getLsbD_eq
  intro bit hbit
  have hbit64 : bit < 64 := by omega
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat, hbit, hbit64, decide_true,
    Bool.true_and, Nat.zero_add]
  set f : Nat → Nat := fun j =>
    if 8 * w + j < n then (val.extractLsb' (8 * (8 * w + j)) 8).toNat else 0
  have hflt : ∀ j, f j < 2 ^ 8 := fun j => by
    dsimp [f]; split_ifs; exact (val.extractLsb' _ 8).isLt; decide
  rw [testBit_sum_range_bytes f hflt bit hbit64]
  dsimp only [f]
  rw [if_pos (by omega)]
  change (val.extractLsb' (8 * (8 * w + bit / 8)) 8).getLsbD (bit % 8) = val.getLsbD (64 * w + bit)
  rw [BitVec.getLsbD_extractLsb', decide_eq_true (show bit % 8 < 8 by omega), Bool.true_and]
  congr 1; omega

/-! ### 7. RV64I Bit-Manipulation Bridges (`hdr0`, `powOk`, `digestPos`, 128-bit shifters) -/

theorem hdr0_eq_or (dom f1 f2 f3 : Nat)
    (hd : dom < 256) (h1 : f1 < 256) (h2 : f2 < 65536) (h3 : f3 < 2 ^ 32) :
    hdr0 dom f1 f2 f3 =
      BitVec.ofNat 64 dom ||| (BitVec.ofNat 64 f1 <<< 8) |||
      (BitVec.ofNat 64 f2 <<< 16) ||| (BitVec.ofNat 64 f3 <<< 32) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold hdr0
  simp only [Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3,
    BitVec.getLsbD_ofNat, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases hi8 : i < 8
  · have hsum : (dom + f1 * 2 ^ 8 + f2 * 2 ^ 16 + f3 * 2 ^ 32) % 2 ^ 8 = dom := by
      have hre : dom + f1 * 2 ^ 8 + f2 * 2 ^ 16 + f3 * 2 ^ 32 =
          dom + (f1 + f2 * 2 ^ 8 + f3 * 2 ^ 24) * 2 ^ 8 := by ring
      rw [hre, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (show dom < 2 ^ 8 by omega)]
    have htb := congrArg (fun m => m.testBit i) hsum
    rw [Nat.testBit_mod_two_pow, decide_eq_true hi8, Bool.true_and] at htb
    rw [htb]
    simp [hi8, show i < 16 by omega, show i < 32 by omega]
  · by_cases hi16 : i < 16
    · have hsum : (dom + f1 * 2 ^ 8 + f2 * 2 ^ 16 + f3 * 2 ^ 32) / 2 ^ 8 % 2 ^ 8 = f1 := by
        have hre : dom + f1 * 2 ^ 8 + f2 * 2 ^ 16 + f3 * 2 ^ 32 =
            dom + (f1 + (f2 + f3 * 2 ^ 16) * 2 ^ 8) * 2 ^ 8 := by ring
        rw [hre, Nat.add_mul_div_right _ _ (by positivity),
          Nat.div_eq_of_lt (show dom < 2 ^ 8 by omega), Nat.zero_add,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (show f1 < 2 ^ 8 by omega)]
      have htb := congrArg (fun m => m.testBit (i - 8)) hsum
      rw [Nat.testBit_mod_two_pow, decide_eq_true (show i - 8 < 8 by omega), Bool.true_and,
        ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, show 8 + (i - 8) = i by omega] at htb
      rw [htb]
      have hd0 : dom.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (show dom < 2 ^ 8 by omega)
          (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi8)))
      simp [hd0, hi8, hi16, show i < 32 by omega, show i - 8 < 64 by omega]
    · by_cases hi32 : i < 32
      · have hsum : (dom + f1 * 2 ^ 8 + f2 * 2 ^ 16 + f3 * 2 ^ 32) / 2 ^ 16 % 2 ^ 16 = f2 := by
          have hre : dom + f1 * 2 ^ 8 + f2 * 2 ^ 16 + f3 * 2 ^ 32 =
              (dom + f1 * 2 ^ 8) + (f2 + f3 * 2 ^ 16) * 2 ^ 16 := by ring
          have hlo : dom + f1 * 2 ^ 8 < 2 ^ 16 := by omega
          rw [hre, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlo, Nat.zero_add,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (show f2 < 2 ^ 16 by omega)]
        have htb := congrArg (fun m => m.testBit (i - 16)) hsum
        rw [Nat.testBit_mod_two_pow, decide_eq_true (show i - 16 < 16 by omega), Bool.true_and,
          ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, show 16 + (i - 16) = i by omega] at htb
        rw [htb]
        have hd0 : dom.testBit i = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (show dom < 2 ^ 8 by omega)
            (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi8)))
        have hf10 : f1.testBit (i - 8) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (show f1 < 2 ^ 8 by omega)
            (Nat.pow_le_pow_right (by decide) (by clear hsum htb; omega)))
        simp [hd0, hf10, hi8, hi16, hi32, show i - 16 < 64 by omega]
      · have hsum : (dom + f1 * 2 ^ 8 + f2 * 2 ^ 16 + f3 * 2 ^ 32) / 2 ^ 32 = f3 := by
          have hre : dom + f1 * 2 ^ 8 + f2 * 2 ^ 16 + f3 * 2 ^ 32 =
              (dom + f1 * 2 ^ 8 + f2 * 2 ^ 16) + f3 * 2 ^ 32 := by ring
          have hlo : dom + f1 * 2 ^ 8 + f2 * 2 ^ 16 < 2 ^ 32 := by omega
          rw [hre, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlo, Nat.zero_add]
        have htb := congrArg (fun m => m.testBit (i - 32)) hsum
        rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, show 32 + (i - 32) = i by omega] at htb
        rw [htb]
        have hd0 : dom.testBit i = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (show dom < 2 ^ 8 by omega)
            (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi8)))
        have hf10 : f1.testBit (i - 8) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (show f1 < 2 ^ 8 by omega)
            (Nat.pow_le_pow_right (by decide) (by clear hsum htb; omega)))
        have hf20 : f2.testBit (i - 16) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (show f2 < 2 ^ 16 by omega)
            (Nat.pow_le_pow_right (by decide) (by clear hsum htb; omega)))
        simp [hd0, hf10, hf20, hi8, hi16, hi32, show i - 32 < 64 by omega]

theorem powOk_iff_shl47 (dig : BitVec 256) :
    powOk dig = true ↔ (wordOf256 dig 0 <<< 47) = 0#64 := by
  unfold powOk POW_BITS wordOf256
  simp only [beq_iff_eq, Nat.mul_zero]
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero,
      hi, decide_true, Bool.true_and, Nat.zero_add]
    by_cases h47 : 47 ≤ i
    · have hlt17 : i - 47 < 17 := by omega
      have htb := congrArg (fun m => m.testBit (i - 47)) h
      simp only [Nat.testBit_mod_two_pow, hlt17, decide_true, Bool.true_and, Nat.zero_testBit] at htb
      simp [show i - 47 < 64 by omega, BitVec.getLsbD, htb]
    · simp [h47]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro b
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases hb : b < 17
    · have hg := congrArg (fun x : U64 => x.getLsbD (47 + b)) h
      simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero,
        show 47 + b < 64 by omega, show 47 + b - 47 = b by omega,
        show b < 64 by omega, decide_true, Bool.true_and, Nat.zero_add] at hg
      simpa [hb, BitVec.getLsbD] using hg
    · simp [hb]

theorem digestPos_eq_shifts (dig : BitVec 256) :
    BitVec.ofNat 64 (digestPos dig) = ((wordOf256 dig 0 >>> 17) <<< 21) >>> 21 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold digestPos POW_BITS HT_HEIGHT wordOf256
  simp only [BitVec.getLsbD_ofNat, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.mul_zero, Nat.zero_add]
  by_cases hi43 : i < 43
  · simp [hi43, show 21 + i < 64 by omega,
      show 21 + i - 21 = i by omega, show 17 + i < 64 by omega, BitVec.getLsbD]
  · simp [hi43, show ¬ (21 + i < 64) by omega]

theorem shift128_step (x : Node) (k : Nat) (hk : 0 < k) (hk64 : k < 64) :
    ((nodeLo x >>> k) ||| (nodeHi x <<< (64 - k))) = nodeLo (x >>> k) ∧
    (nodeHi x >>> k) = nodeHi (x >>> k) := by
  constructor
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [nodeLo, nodeHi, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      Nat.zero_add]
    by_cases h : k + i < 64
    · simp [h, show ¬ (64 - k ≤ i) by omega, show k + i < 128 by omega]
    · have hge : 64 - k ≤ i := by omega
      have hsub : i - (64 - k) < 64 := by omega
      have hadd : 64 + (i - (64 - k)) = k + i := by omega
      simp [h, hge, hsub, hadd, show k + i < 128 by omega]
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [nodeHi, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb',
      hi, decide_true, Bool.true_and]
    by_cases h : k + i < 64
    · simp [h, show k + (64 + i) = 64 + (k + i) by omega, show 64 + (k + i) < 128 by omega]
    · simp [h, BitVec.getLsbD_of_ge, show 128 ≤ k + (64 + i) by omega]

theorem wotsDigit_from_shift (d : Node) (j : Nat) (_hj : j < WOTS_LEN) :
    (nodeLo (d >>> wotsBitOffset j) &&& BitVec.ofNat 64 (wotsMaxDigit j)) =
      BitVec.ofNat 64 (wotsDigit d j) := by
  apply BitVec.eq_of_toNat_eq
  unfold nodeLo wotsDigit wotsMaxDigit wotsWidth
  have hsh : (d >>> wotsBitOffset j).toNat = d.toNat >>> wotsBitOffset j := by
    simp [BitVec.toNat_ushiftRight]
  simp only [BitVec.toNat_and, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_zero, hsh]
  split_ifs with h2
  · have h127 : (127 : Nat) % 2 ^ 64 = 127 := by omega
    have hlt : (d.toNat >>> wotsBitOffset j) % 2 ^ 7 < 2 ^ 64 := by omega
    rw [h127, Nat.mod_eq_of_lt hlt]
    have h1 := Nat.and_two_pow_sub_one_eq_mod ((d.toNat >>> wotsBitOffset j) % 2 ^ 64) 7
    rw [show 2 ^ 7 - 1 = 127 by decide] at h1
    rw [h1, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))]
  · have h63 : (63 : Nat) % 2 ^ 64 = 63 := by omega
    have hlt : (d.toNat >>> wotsBitOffset j) % 2 ^ 6 < 2 ^ 64 := by omega
    rw [h63, Nat.mod_eq_of_lt hlt]
    have h1 := Nat.and_two_pow_sub_one_eq_mod ((d.toNat >>> wotsBitOffset j) % 2 ^ 64) 6
    rw [show 2 ^ 6 - 1 = 63 by decide] at h1
    rw [h1, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))]

theorem forsInit_eq (dig : BitVec 256) :
    ((wordOf256 dig 0 >>> 60) ||| (wordOf256 dig 1 <<< 4)) = nodeLo ((dig >>> 60).extractLsb' 0 128) ∧
    ((wordOf256 dig 1 >>> 60) ||| (wordOf256 dig 2 <<< 4)) = nodeHi ((dig >>> 60).extractLsb' 0 128) := by
  constructor
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [wordOf256, nodeLo, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      Nat.mul_zero, Nat.mul_one, Nat.zero_add]
    by_cases h4 : i < 4
    · simp [show 60 + i < 64 by omega, show ¬ (4 ≤ i) by omega, show i < 128 by omega]
    · simp [show ¬ (60 + i < 64) by omega, show 4 ≤ i by omega, show i - 4 < 64 by omega,
        show i < 128 by omega, show 64 + (i - 4) = 60 + i by omega]
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [wordOf256, nodeHi, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
      Nat.mul_one, Nat.zero_add]
    by_cases h4 : i < 4
    · simp [show 60 + i < 64 by omega, show ¬ (4 ≤ i) by omega, show 64 + i < 128 by omega,
        show 64 + (60 + i) = 60 + (64 + i) by omega]
    · simp [show ¬ (60 + i < 64) by omega, show 4 ≤ i by omega, show i - 4 < 64 by omega,
        show 64 + i < 128 by omega, show 64 * 2 + (i - 4) = 60 + (64 + i) by omega]

theorem forsIdx_from_shift (dig : BitVec 256) (t : Nat) (ht : t < FORS_TREES) :
    ((nodeLo (((dig >>> 60).extractLsb' 0 128) >>> (13 * t)) <<< 51) >>> 51) =
      BitVec.ofNat 64 (digestForsIdx dig t) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold digestForsIdx FORS_HEIGHT nodeLo
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.zero_add]
  by_cases hi13 : i < 13
  · dsimp [FORS_TREES] at ht
    simp [hi13, hi, show 51 + i < 64 by omega,
      show 51 + i - 51 = i by omega, show 13 * t + i < 128 by omega,
      show 60 + (13 * t + i) = 60 + 13 * t + i by omega, BitVec.getLsbD]
  · simp [hi13, show ¬ (51 + i < 64) by omega]

theorem lui_val (n : Nat) (hn : n < 2 ^ 19) :
    ((BitVec.ofNat 20 n).zeroExtend 32 <<< 12).signExtend 64 = BitVec.ofNat 64 (n * 4096) := by
  apply BitVec.eq_of_toNat_eq
  have hlt31 : n * 4096 < 2 ^ 31 := by omega
  have hlt32 : n * 4096 < 2 ^ 32 := by omega
  have h32 : ((BitVec.ofNat 20 n).zeroExtend 32 <<< 12) = BitVec.ofNat 32 (n * 4096) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 20 by omega),
      Nat.mod_eq_of_lt (show n < 2 ^ 32 by omega), Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt hlt32]
  rw [h32]
  have hmsb : (BitVec.ofNat 32 (n * 4096)).msb = false := by
    rw [BitVec.msb_eq_decide]
    simp [BitVec.toNat_ofNat]
    omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hlt32]

end ShrincsGolfCandidate.RiscvHoare

