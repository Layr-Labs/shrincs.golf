import ShrincsGolfCandidate.RiscvHoare

/-!
# Relational Hoare Logic (`RunsP`) and Per-Instruction Stepping Lemmas

Provides `RunsP` (a postcondition-based Hoare triple carrying per-path final machine states
inside `Trace (α × MachineState)`), memory frame preservation (`MemAgree`), signed-immediate
arithmetic lemmas, RISC-V ABI register aliases, and fast single-instruction stepping lemmas.
-/

namespace ShrincsGolfCandidate.RiscvStep

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Params ShrincsGolfCandidate.Queries ShrincsGolfCandidate.Spec
open ShrincsGolfCandidate.RiscvAsm ShrincsGolfCandidate.RiscvHoare
open ShrincsGolfCandidate.SpecCounts ShrincsGolfCandidate.Budgets ShrincsGolfCandidate.SecurityPreplant

/-! ### 1. RISC-V ABI Register Aliases -/

abbrev rZero : Reg := .x0
abbrev rRa   : Reg := .x1
abbrev rSp   : Reg := .x2
abbrev rGp   : Reg := .x3
abbrev rTp   : Reg := .x4
abbrev rT0   : Reg := .x5
abbrev rT1   : Reg := .x6
abbrev rT2   : Reg := .x7
abbrev rS0   : Reg := .x8
abbrev rS1   : Reg := .x9
abbrev rA0   : Reg := .x10
abbrev rA1   : Reg := .x11
abbrev rA2   : Reg := .x12
abbrev rA3   : Reg := .x13
abbrev rA4   : Reg := .x14
abbrev rA5   : Reg := .x15
abbrev rA6   : Reg := .x16
abbrev rA7   : Reg := .x17
abbrev rS2   : Reg := .x18
abbrev rS3   : Reg := .x19
abbrev rS4   : Reg := .x20
abbrev rS5   : Reg := .x21
abbrev rS6   : Reg := .x22
abbrev rS7   : Reg := .x23
abbrev rS8   : Reg := .x24
abbrev rS9   : Reg := .x25
abbrev rS10  : Reg := .x26
abbrev rS11  : Reg := .x27
abbrev rT3   : Reg := .x28
abbrev rT4   : Reg := .x29
abbrev rT5   : Reg := .x30
abbrev rT6   : Reg := .x31

/-! ### 2. `RunsP`: Per-Path Relational Hoare Triples -/

/-- `RunsP img s spec P maxSteps maxCycs` asserts that starting from machine state `s`,
executing `img` simulates `spec` query-for-query with identical compression block counts,
ending every path `(a, s')` in a state `s'` satisfying `P a s'`, within `maxSteps` steps
and `maxCycs` cycles. -/
def RunsP {α : Type} (img : Image) (s : MachineState) (spec : OracleComp HashSpec α)
    (P : α → MachineState → Prop) (maxSteps maxCycs : Nat) : Prop :=
  ∃ tr : OracleComp HashSpec (Trace (α × MachineState)),
    ((fun t => (t.val.1, t.blocks)) <$> tr) = trackBlocks spec ∧
    AllLeaves (fun t => t.steps ≤ maxSteps ∧ t.cycles ≤ maxCycs ∧ P t.val.1 t.val.2) tr ∧
    ∀ fuel : Nat, maxSteps ≤ fuel →
      execute img fuel s =
        tr >>= fun t =>
          (fun r => r.charge t.cycles t.blocks) <$> execute img (fuel - t.steps) t.val.2

theorem RunsP.ret {α : Type} {img : Image} {s : MachineState} {a : α}
    {P : α → MachineState → Prop} (hP : P a s) :
    RunsP img s (pure a) P 0 0 := by
  refine ⟨pure ⟨(a, s), 0, 0, 0⟩, by simp, AllLeaves.pure ⟨le_refl _, le_refl _, hP⟩, ?_⟩
  intro fuel _
  simp only [pure_bind, Nat.sub_zero, Execution.charge_zero, map_eq_bind_pure_comp,
    Function.comp_def, bind_pure]

theorem RunsP.conseq {α : Type} {img : Image} {s : MachineState} {spec : OracleComp HashSpec α}
    {P Q : α → MachineState → Prop} {s1 c1 s2 c2 : Nat}
    (h : RunsP img s spec P s1 c1) (hPQ : ∀ a s', P a s' → Q a s')
    (hs : s1 ≤ s2) (hc : c1 ≤ c2) :
    RunsP img s spec Q s2 c2 := by
  rcases h with ⟨tr, htr, hbd, hex⟩
  refine ⟨tr, htr, hbd.mono fun t ht => ⟨le_trans ht.1 hs, le_trans ht.2.1 hc, hPQ _ _ ht.2.2⟩,
    fun fuel hfuel => hex fuel (le_trans hs hfuel)⟩

theorem RunsP.conseq_post {α : Type} {img : Image} {s : MachineState} {spec : OracleComp HashSpec α}
    {P Q : α → MachineState → Prop} {ms mc : Nat}
    (h : RunsP img s spec P ms mc) (hPQ : ∀ a s', P a s' → Q a s') :
    RunsP img s spec Q ms mc :=
  h.conseq hPQ le_rfl le_rfl

theorem RunsP.congr_spec {α : Type} {img : Image} {s : MachineState}
    {spec1 spec2 : OracleComp HashSpec α} {P : α → MachineState → Prop} {ms mc : Nat}
    (h : RunsP img s spec1 P ms mc) (heq : spec1 = spec2) :
    RunsP img s spec2 P ms mc :=
  heq ▸ h

theorem RunsP.map {α β : Type} {img : Image} {s : MachineState} {spec : OracleComp HashSpec α}
    {P : α → MachineState → Prop} {ms mc : Nat}
    (h : RunsP img s spec P ms mc) (g : α → β) :
    RunsP img s (g <$> spec) (fun b s' => ∃ a, g a = b ∧ P a s') ms mc := by
  rcases h with ⟨tr, htr, hbd, hex⟩
  refine ⟨(fun t => ⟨(g t.val.1, t.val.2), t.steps, t.cycles, t.blocks⟩) <$> tr, ?_, ?_, ?_⟩
  · rw [trackBlocks_map, ← htr]
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
  · exact hbd.map fun t ht => ⟨ht.1, ht.2.1, t.val.1, rfl, ht.2.2⟩
  · intro fuel hfuel
    rw [hex fuel hfuel]
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]

theorem RunsP.bind {α β : Type} {img : Image} {s : MachineState}
    {m : OracleComp HashSpec α} {f : α → OracleComp HashSpec β}
    {P : α → MachineState → Prop} {Q : β → MachineState → Prop}
    {s1 c1 s2 c2 : Nat}
    (hm : RunsP img s m P s1 c1)
    (hf : ∀ a s', P a s' → RunsP img s' (f a) Q s2 c2) :
    RunsP img s (m >>= f) Q (s1 + s2) (c1 + c2) := by
  classical
  rcases hm with ⟨tr1, htr1, hbd1, hex1⟩
  have htr2_ex : ∀ (p : α × MachineState), ∃ tr2 : OracleComp HashSpec (Trace (β × MachineState)),
      P p.1 p.2 →
        ((fun t => (t.val.1, t.blocks)) <$> tr2) = trackBlocks (f p.1) ∧
        AllLeaves (fun t => t.steps ≤ s2 ∧ t.cycles ≤ c2 ∧ Q t.val.1 t.val.2) tr2 ∧
        ∀ fuel : Nat, s2 ≤ fuel →
          execute img fuel p.2 =
            tr2 >>= fun t =>
              (fun r => r.charge t.cycles t.blocks) <$> execute img (fuel - t.steps) t.val.2 := by
    intro p
    by_cases hp : P p.1 p.2
    · obtain ⟨tr2, h1, h2, h3⟩ := hf p.1 p.2 hp
      exact ⟨tr2, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨(fun b => ⟨(b, p.2), 0, 0, 0⟩) <$> f p.1, fun h => absurd h hp⟩
  choose tr2 htr2_spec using htr2_ex
  let tr : OracleComp HashSpec (Trace (β × MachineState)) :=
    tr1 >>= fun t1 =>
      tr2 t1.val >>= fun t2 =>
        pure ⟨t2.val, t1.steps + t2.steps, t1.cycles + t2.cycles, t1.blocks + t2.blocks⟩
  refine ⟨tr, ?_, ?_, ?_⟩
  · rw [trackBlocks_bind, ← htr1]
    simp only [tr, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    refine bind_congr_of_AllLeaves hbd1 fun t1 ht1 => ?_
    obtain ⟨h1, _, _⟩ := htr2_spec t1.val ht1.2.2
    rw [← h1]
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
  · refine hbd1.bind fun t1 ht1 => ?_
    obtain ⟨_, h2, _⟩ := htr2_spec t1.val ht1.2.2
    refine h2.bind fun t2 ht2 => AllLeaves.pure ?_
    exact ⟨Nat.add_le_add ht1.1 ht2.1, Nat.add_le_add ht1.2.1 ht2.2.1, ht2.2.2⟩
  · intro fuel hfuel
    rw [hex1 fuel (by omega)]
    simp only [tr, bind_assoc, pure_bind]
    refine bind_congr_of_AllLeaves hbd1 fun t1 ht1 => ?_
    obtain ⟨_, h2, h3⟩ := htr2_spec t1.val ht1.2.2
    rw [h3 (fuel - t1.steps) (by omega)]
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    refine bind_congr_of_AllLeaves h2 fun t2 _ => ?_
    rw [Nat.sub_sub]
    congr 1; funext r
    rw [Execution.charge_charge]

theorem RunsP.seq {β : Type} {img : Image} {s : MachineState}
    {m : OracleComp HashSpec Unit} {f : OracleComp HashSpec β}
    {P : MachineState → Prop} {Q : β → MachineState → Prop}
    {s1 c1 s2 c2 : Nat}
    (hm : RunsP img s m (fun _ s' => P s') s1 c1)
    (hf : ∀ s', P s' → RunsP img s' f Q s2 c2) :
    RunsP img s (m >>= fun _ => f) Q (s1 + s2) (c1 + c2) :=
  hm.bind fun _ s' hs' => hf s' hs'

theorem RunsP.step_prepend {α : Type} {img : Image} {s s' : MachineState} {instr : Instr}
    {spec : OracleComp HashSpec α} {P : α → MachineState → Prop} {ms mc : Nat}
    (hfetch : fetch img s = some (.base instr))
    (hsup : Supported instr) (hne : instr ≠ .ECALL)
    (hstep : ordinaryStep s (.base instr) = some s')
    (hnext : RunsP img s' spec P ms mc) :
    RunsP img s spec P (ms + 1) (mc + 1) := by
  rcases hnext with ⟨tr, htr, hbd, hex⟩
  refine ⟨(fun t => ⟨t.val, t.steps + 1, t.cycles + 1, t.blocks⟩) <$> tr, ?_, ?_, ?_⟩
  · rw [← htr]
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
  · exact hbd.map fun t ht => ⟨Nat.add_le_add_right ht.1 1, Nat.add_le_add_right ht.2.1 1, ht.2.2⟩
  · intro fuel hfuel
    cases fuel with
    | zero => omega
    | succ fuel' =>
      have hcyc := instructionCycles_base_of_supported hsup
      have hex0 : execute img (fuel' + 1) s =
          (fun r => r.charge 1 0) <$> execute img fuel' s' := by
        cases instr with
        | ECALL => exact absurd rfl hne
        | _ =>
          simp only [execute, hfetch, hstep, hcyc]
          simp only [map_eq_bind_pure_comp, Function.comp_def]
      rw [hex0, hex fuel' (by omega)]
      simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
      refine bind_congr_of_AllLeaves hbd fun t _ => ?_
      rw [show fuel' + 1 - (t.steps + 1) = fuel' - t.steps by omega]
      congr 1; funext r
      rw [Execution.charge_charge, Nat.zero_add, Nat.add_comm 1 t.cycles]

theorem RunsP.hash_prepend {α : Type} {img : Image} {s : MachineState} {q : Query}
    {cont : BitVec 256 → OracleComp HashSpec α} {P : α → MachineState → Prop} {ms mc : Nat}
    (hfetch : fetch img s = some (.base .ECALL))
    (hx5 : s.getReg .x5 = 0#64)
    (hval : hashArgumentsValid s = true)
    (hq : hashInput s = q)
    (hnext : ∀ ans : BitVec 256, RunsP img (writeHash s ans) (cont ans) P ms mc) :
    RunsP img s (queryH q >>= cont) P (ms + 1) (mc + ORACLE_QUERY_RISCV_CYCLES * q.blocks) := by
  classical
  choose tr2 htr2_eq htr2_bd htr2_ex using hnext
  let tr : OracleComp HashSpec (Trace (α × MachineState)) :=
    queryH q >>= fun ans =>
      tr2 ans >>= fun t =>
        pure ⟨t.val, t.steps + 1, t.cycles + ORACLE_QUERY_RISCV_CYCLES * q.blocks, t.blocks + q.blocks⟩
  refine ⟨tr, ?_, ?_, ?_⟩
  · rw [trackBlocks_bind, trackBlocks_query]
    simp only [tr, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    congr 1; funext ans
    rw [← htr2_eq ans]
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    congr 1; funext t; congr 1; congr 1; omega
  · refine (AllLeaves.query (q := q) (P := fun _ => True) fun _ => trivial).bind fun ans _ => ?_
    refine (htr2_bd ans).bind fun t ht => AllLeaves.pure ?_
    exact ⟨Nat.add_le_add_right ht.1 1, Nat.add_le_add_right ht.2.1 _, ht.2.2⟩
  · intro fuel hfuel
    cases fuel with
    | zero => omega
    | succ fuel' =>
      have hcond : (decide (s.getReg .x5 = 0) && hashArgumentsValid s) = true := by
        rw [hx5, hval]; rfl
      have hstep0 : execute img (fuel' + 1) s =
          queryH q >>= fun ans =>
            (fun r => r.charge (ORACLE_QUERY_RISCV_CYCLES * q.blocks) q.blocks) <$>
              execute img fuel' (writeHash s ans) := by
        subst hq
        simp only [execute, hfetch, hcond, ↓reduceIte, queryH]
        simp only [map_eq_bind_pure_comp, Function.comp_def]
      rw [hstep0]
      simp only [tr, bind_assoc, pure_bind]
      congr 1; funext ans
      rw [htr2_ex ans fuel' (by omega)]
      simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
      refine bind_congr_of_AllLeaves (htr2_bd ans) fun t _ => ?_
      rw [show fuel' + 1 - (t.steps + 1) = fuel' - t.steps by omega]
      congr 1; funext r
      rw [Execution.charge_charge, Nat.add_comm (ORACLE_QUERY_RISCV_CYCLES * q.blocks) t.cycles,
        Nat.add_comm q.blocks t.blocks]

/-- Final halting theorem for `RunsP`: converts a `RunsP` derivation into exact output equivalence,
exact compression count equality, and worst-case cycle bound! -/
theorem RunsP.halt {sub : Submission} {p : Program} {input : Input sub.sizes p}
    {α : Type} {spec : OracleComp HashSpec α} {P : α → MachineState → Prop}
    {outFn : α → Option (Output sub.sizes p)} {maxSteps maxCycs : Nat}
    (hruns : RunsP (sub.image p) (initialState sub p input) spec P maxSteps maxCycs)
    (hsteps : maxSteps + 1 ≤ CYCLE_LIMIT)
    (hhalt : ∀ a s', P a s' →
      fetch (sub.image p) s' = some (.base .ECALL) ∧
      s'.getReg .x5 = 1#64 ∧
      (s'.getReg .x10 = 0#64 → outFn a = some (readOutput sub.sizes sub.layout p s')) ∧
      (s'.getReg .x10 ≠ 0#64 → outFn a = none)) :
    ((fun r => r.output) <$> sub.run p input = outFn <$> spec) ∧
    (∀ hash, (evalWithAnswerFn hash (sub.run p input)).compressions = evalBlocks hash spec) ∧
    (∀ hash, (evalWithAnswerFn hash (sub.run p input)).cycles ≤ maxCycs + 1) := by
  rcases hruns with ⟨tr, htr, hbd, hex⟩
  have hex_full :
      Riscv.execute (sub.image p) CYCLE_LIMIT (initialState sub p input) =
        tr >>= fun t =>
          pure { exit := if t.val.2.getReg .x10 = 0#64 then .success else .failure
                 state := t.val.2
                 cycles := t.cycles + 1
                 compressions := t.blocks } := by
    rw [hex CYCLE_LIMIT (by omega)]
    refine bind_congr_of_AllLeaves hbd fun t ht => ?_
    have hrem : 1 ≤ CYCLE_LIMIT - t.steps := by omega
    obtain ⟨rem', hrem'⟩ := Nat.exists_eq_add_of_le' hrem
    rw [hrem']
    obtain ⟨hf, hx5, _, _⟩ := hhalt t.val.1 t.val.2 ht.2.2
    simp only [execute, hf, hx5]
    have hne0 : (decide (1#64 = 0) && hashArgumentsValid t.val.2) = false := by simp
    rw [hne0, if_neg (by decide), if_pos (by decide), map_pure]
    simp only [Execution.charge, Nat.add_zero]
    congr 1
  have hrun_eq :
      sub.run p input =
        tr >>= fun t =>
          pure ⟨outFn t.val.1, t.cycles + 1, t.blocks⟩ := by
    unfold Submission.run
    rw [hex_full]
    simp only [bind_assoc, pure_bind]
    refine bind_congr_of_AllLeaves hbd fun t ht => ?_
    obtain ⟨_, _, hok, hno⟩ := hhalt t.val.1 t.val.2 ht.2.2
    by_cases h10 : t.val.2.getReg .x10 = 0#64
    · simp [h10, hok h10]
    · simp [h10, hno h10]
  refine ⟨?_, ?_, ?_⟩
  · rw [hrun_eq]
    have hspec : (fun t => t.val.1) <$> tr = spec := by
      have h1 := congrArg (fun c => Prod.fst <$> c) htr
      rw [fst_map_trackBlocks] at h1
      simpa only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def] using h1
    rw [← hspec]
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
  · intro hash
    rw [hrun_eq, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    have hbl := congrArg (fun m => (evalWithAnswerFn hash m).2) htr
    rw [evalWithAnswerFn_map, evalWithAnswerFn_trackBlocks] at hbl
    exact hbl
  · intro hash
    rw [hrun_eq, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    have hleaf := hbd.eval hash
    dsimp only
    omega

/-! ### 3. Frame Preservation (`MemAgree`) -/

/-- `MemAgree P s s'` says `s'` agrees with `s` on every memory word whose byte address satisfies `P`. -/
def MemAgree (P : Nat → Prop) (s s' : MachineState) : Prop :=
  ∀ a : Word, P a.toNat → s'.getMem a = s.getMem a

theorem MemAgree.refl (P : Nat → Prop) (s : MachineState) : MemAgree P s s :=
  fun _ _ => rfl

theorem MemAgree.trans {P : Nat → Prop} {s1 s2 s3 : MachineState}
    (h12 : MemAgree P s1 s2) (h23 : MemAgree P s2 s3) : MemAgree P s1 s3 :=
  fun a ha => (h23 a ha).trans (h12 a ha)

theorem MemAgree.mono {P Q : Nat → Prop} {s s' : MachineState}
    (h : MemAgree P s s') (hQP : ∀ n, Q n → P n) : MemAgree Q s s' :=
  fun a ha => h a (hQP a.toNat ha)

theorem MemAgree.setPC {P : Nat → Prop} {s : MachineState} {pc : Word} :
    MemAgree P s (s.setPC pc) :=
  fun _ _ => MachineState.getMem_setPC

theorem MemAgree.setReg {P : Nat → Prop} {s : MachineState} {r : Reg} {v : Word} :
    MemAgree P s (s.setReg r v) :=
  fun _ _ => MachineState.getMem_setReg

theorem MemAgree.setMem {P : Nat → Prop} {s : MachineState} {addr : Nat} {v : Word}
    (hbound : addr < 2 ^ 64) (hnot : ¬ P addr) :
    MemAgree P s (s.setMem (BitVec.ofNat 64 addr) v) := by
  intro a ha
  apply MachineState.getMem_setMem_ne
  intro heq
  have hnat := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbound] at hnat
  exact hnot (hnat ▸ ha)

theorem MemAgree.writeHash {P : Nat → Prop} {s : MachineState} {ans : BitVec 256} {dst : Nat}
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 dst)
    (hbound : dst + 32 ≤ MEMORY_BYTES)
    (h0 : ¬ P dst) (h1 : ¬ P (dst + 8)) (h2 : ¬ P (dst + 16)) (h3 : ¬ P (dst + 24)) :
    MemAgree P s (writeHash s ans) := by
  have hd : dst + 32 < 2 ^ 64 := by dsimp [MEMORY_BYTES] at hbound; omega
  intro a ha
  have hne : ∀ k, ¬ P k → k < 2 ^ 64 → a ≠ BitVec.ofNat 64 k := by
    intro k hk hlt heq
    have hnat := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hnat
    exact hk (hnat ▸ ha)
  refine writeHash_getMem_ne s ans dst a ha2 (hne dst h0 (by omega)) ?_ ?_ ?_
  · rw [bv64_add_8 dst (by omega)]; exact hne (dst + 8) h1 (by omega)
  · rw [bv64_add_8 dst (by omega), bv64_add_8 (dst + 8) (by omega),
      show dst + 8 + 8 = dst + 16 by omega]; exact hne (dst + 16) h2 (by omega)
  · rw [bv64_add_8 dst (by omega), bv64_add_8 (dst + 8) (by omega),
      bv64_add_8 (dst + 8 + 8) (by omega), show dst + 8 + 8 + 8 = dst + 24 by omega]
    exact hne (dst + 24) h3 (by omega)

/-! ### 4. BitVec / Signed-Immediate / Memory-Access Arithmetic Helpers -/

theorem sext12_ofNat (n : Nat) (hn : n < 2048) :
    signExtend12 (imm12 n) = BitVec.ofNat 64 n := by
  unfold signExtend12 imm12
  have h1 : BitVec.ofInt 12 (n : Int) = BitVec.ofNat 12 n := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    have hmod : ((n : Int) % (2 ^ 12 : Nat)) = (n : Int) :=
      Int.emod_eq_of_lt (Int.natCast_nonneg n) (by omega)
    rw [hmod, Nat.mod_eq_of_lt (show n < 2 ^ 12 by omega)]
    rfl
  rw [h1]
  have hmsb : (BitVec.ofNat 12 n).msb = false := by
    rw [BitVec.msb_eq_decide]
    simp [BitVec.toNat_ofNat]
    omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show n < 2 ^ 12 by omega), Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]

theorem signExtend_ofInt_eq {w : Nat} (hw : 0 < w) (hw64 : w ≤ 64) (n : Int)
    (hn1 : -(2 ^ (w - 1) : Int) ≤ n) (hn2 : n < (2 ^ (w - 1) : Int)) :
    (BitVec.ofInt w n).signExtend 64 = BitVec.ofInt 64 n := by
  have hpow_le : (2 ^ (w - 1) : Int) ≤ (2 ^ 63 : Int) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : w - 1 ≤ 63)
  have h2w_nat : (2 : Nat) ^ w = 2 * 2 ^ (w - 1) := by
    conv_lhs => rw [show w = 1 + (w - 1) by omega]
    rw [Nat.pow_add]
  have h2w : ((2 ^ w : Nat) : Int) = 2 * (2 ^ (w - 1) : Int) := by
    rw [h2w_nat]; push_cast; rfl
  have h1 : Int.bmod n (2 ^ w) = n := by
    rw [Int.bmod_eq_of_le] <;> rw [h2w] <;> omega
  have h2 : Int.bmod n (2 ^ 64) = n := by
    rw [Int.bmod_eq_of_le] <;> omega
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le hw64, BitVec.toInt_ofInt, BitVec.toInt_ofInt, h1, h2]

theorem bv64_add_ofInt (a : Nat) (n : Int) (ha : a < 2 ^ 64)
    (hn1 : -(2 ^ 63 : Int) ≤ n) (hn2 : n < (2 ^ 63 : Int))
    (hres1 : 0 ≤ (a : Int) + n) (hres2 : (a : Int) + n < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofInt 64 n = BitVec.ofNat 64 ((a : Int) + n).toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : ((a : Int) + n).toNat < 2 ^ 64)]
  by_cases hn0 : 0 ≤ n
  · have hmod : (n % ↑(2 ^ 64 : Nat)).toNat = n.toNat := by
      rw [Int.emod_eq_of_lt hn0 (by omega)]
    rw [hmod, Nat.mod_eq_of_lt (by omega)]; omega
  · have hmod : (n % ↑(2 ^ 64 : Nat)).toNat = (n + ↑(2 ^ 64 : Nat)).toNat := by
      have h1 : n % ↑(2 ^ 64 : Nat) = (n + ↑(2 ^ 64 : Nat)) % ↑(2 ^ 64 : Nat) := by omega
      rw [h1, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hmod]
    have hadd : a + (n + ↑(2 ^ 64 : Nat)).toNat = ((a : Int) + n).toNat + 2 ^ 64 := by omega
    rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem bv64_add_sext12 (a : Nat) (n : Int) (ha : a < 2 ^ 64)
    (hn1 : -2048 ≤ n) (hn2 : n < 2048)
    (hres1 : 0 ≤ (a : Int) + n) (hres2 : (a : Int) + n < 2 ^ 64) :
    BitVec.ofNat 64 a + signExtend12 (imm12 n) = BitVec.ofNat 64 ((a : Int) + n).toNat := by
  unfold signExtend12 imm12
  rw [signExtend_ofInt_eq (by decide) (by decide) n (by omega) (by omega)]
  exact bv64_add_ofInt a n ha (by omega) (by omega) hres1 hres2

theorem bv64_add_sext13 (a : Nat) (n : Int) (ha : a < 2 ^ 64)
    (hn1 : -4096 ≤ n) (hn2 : n < 4096)
    (hres1 : 0 ≤ (a : Int) + n) (hres2 : (a : Int) + n < 2 ^ 64) :
    BitVec.ofNat 64 a + signExtend13 (imm13 n) = BitVec.ofNat 64 ((a : Int) + n).toNat := by
  unfold signExtend13 imm13
  rw [signExtend_ofInt_eq (by decide) (by decide) n (by omega) (by omega)]
  exact bv64_add_ofInt a n ha (by omega) (by omega) hres1 hres2

theorem bv64_add_sext21 (a : Nat) (n : Int) (ha : a < 2 ^ 64)
    (hn1 : -1048576 ≤ n) (hn2 : n < 1048576)
    (hres1 : 0 ≤ (a : Int) + n) (hres2 : (a : Int) + n < 2 ^ 64) :
    BitVec.ofNat 64 a + signExtend21 (imm21 n) = BitVec.ofNat 64 ((a : Int) + n).toNat := by
  unfold signExtend21 imm21
  rw [signExtend_ofInt_eq (by decide) (by decide) n (by omega) (by omega)]
  exact bv64_add_ofInt a n ha (by omega) (by omega) hres1 hres2

theorem bv64_and_not1 (a : Nat) (heven : a % 2 = 0) (_ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a &&& ~~~1#64 = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat, hi,
    decide_true, Bool.true_and]
  cases i with
  | zero =>
    simp [Nat.testBit_zero, heven]
  | succ i' =>
    have h1 : (1 : Nat).testBit (i' + 1) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [h1]

theorem bv64_add_4 (a : Nat) (h : a + 4 < 2 ^ 64) :
    BitVec.ofNat 64 a + 4 = BitVec.ofNat 64 (a + 4) :=
  bv64_add_ofNat a 4 h

theorem bv64_sub_ofNat (a b : Nat) (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show a - b < 2 ^ 64 by omega)]
  have h1 : 2 ^ 64 - b + a = 2 ^ 64 + (a - b) := by omega
  rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

theorem bv64_shl_ofNat (a k : Nat) (h : a * 2 ^ k < 2 ^ 64) :
    BitVec.ofNat 64 a <<< k = BitVec.ofNat 64 (a * 2 ^ k) := by
  have ha : a < 2 ^ 64 := by
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    nlinarith
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.shiftLeft_eq, Nat.mod_eq_of_lt h]

theorem bv64_shr_ofNat (a k : Nat) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a >>> k = BitVec.ofNat 64 (a / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self a _) ha)]

theorem bv64_and_pow2_sub_one (a k : Nat) (ha : a < 2 ^ 64) (hk : k ≤ 64) :
    BitVec.ofNat 64 a &&& BitVec.ofNat 64 (2 ^ k - 1) = BitVec.ofNat 64 (a % 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  have hpow : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hk
  have h1 : 2 ^ k - 1 < 2 ^ 64 := by omega
  have h2 : a % 2 ^ k < 2 ^ 64 := lt_of_lt_of_le (Nat.mod_lt a (by positivity)) hpow
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2,
    Nat.and_two_pow_sub_one_eq_mod]

theorem accessValid_of_nat (addr : Nat) (halign : addr % 8 = 0) (hbound : addr + 8 ≤ MEMORY_BYTES) :
    accessValid (BitVec.ofNat 64 addr) 8 = true := by
  unfold accessValid rangeValid
  have hlt : addr < 2 ^ 64 := by dsimp [MEMORY_BYTES] at hbound; omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  simp [hbound, halign]

theorem hashArgumentsValid_of_nat (s : MachineState) (src nbytes dst : Nat)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 src)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 nbytes)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 dst)
    (hsrc_al : src % 8 = 0) (hn_pos : 0 < nbytes) (hn_al : nbytes % 64 = 0)
    (hsrc_bd : src + nbytes ≤ MEMORY_BYTES)
    (hdst_al : dst % 8 = 0) (hdst_bd : dst + 32 ≤ MEMORY_BYTES) :
    hashArgumentsValid s = true := by
  unfold hashArgumentsValid rangeValid
  have hs : src < 2 ^ 64 := by dsimp [MEMORY_BYTES] at hsrc_bd; omega
  have hn : nbytes < 2 ^ 64 := by dsimp [MEMORY_BYTES] at hsrc_bd; omega
  have hd : dst < 2 ^ 64 := by dsimp [MEMORY_BYTES] at hdst_bd; omega
  dsimp only
  rw [ha0, ha1, ha2, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hd]
  simp [hsrc_al, hn_pos, hn_al, hsrc_bd, hdst_al, hdst_bd]

theorem memoryArgumentsValid_LD (s : MachineState) (rd rs1 : Reg) (imm : BitVec 12) (addr : Nat)
    (haddr : s.getReg rs1 + signExtend12 imm = BitVec.ofNat 64 addr)
    (halign : addr % 8 = 0) (hbound : addr + 8 ≤ MEMORY_BYTES) :
    memoryArgumentsValid s (.LD rd rs1 imm) = true := by
  unfold memoryArgumentsValid memAccess
  simp only [haddr]
  exact accessValid_of_nat addr halign hbound

theorem memoryArgumentsValid_SD (s : MachineState) (rs1 rs2 : Reg) (imm : BitVec 12) (addr : Nat)
    (haddr : s.getReg rs1 + signExtend12 imm = BitVec.ofNat 64 addr)
    (halign : addr % 8 = 0) (hbound : addr + 8 ≤ MEMORY_BYTES) :
    memoryArgumentsValid s (.SD rs1 rs2 imm) = true := by
  unfold memoryArgumentsValid memAccess
  simp only [haddr]
  exact accessValid_of_nat addr halign hbound

/-! ### 5. Fast Single-Instruction `RunsP` Stepping Combinators -/

/-- Helper: `fetch` from `CodeAt` using `prog[k]? = some instr` (discharged by `rfl` on concrete lists!). -/
theorem fetch_of_codeAt_opt {img : Image} {base : Nat} {prog : List Instr}
    {k : Nat} {instr : Instr} {s : MachineState}
    (hcode : CodeAt img base prog)
    (hk : prog[k]? = some instr)
    (hpc : s.pc = BitVec.ofNat 64 (base + 4 * k))
    (hlt : base + 4 * k < 2 ^ 64) :
    fetch img s = some (.base instr) := by
  have hk_lt : k < prog.length := by
    by_contra h
    rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hk
    cases hk
  have heq : prog[k] = instr := by
    rw [List.getElem?_eq_getElem hk_lt] at hk
    exact Option.some.inj hk
  rw [← heq]
  exact fetch_of_codeAt hcode hk_lt hpc hlt

/-- Generic 1-step `RunsP` rule for any non-ECALL supported instruction at index `k` of a `CodeAt` slice. -/
theorem RunsP.step_at {α : Type} {img : Image} {base : Nat} {prog : List Instr}
    {k : Nat} {instr : Instr} {s s' : MachineState}
    {spec : OracleComp HashSpec α} {P : α → MachineState → Prop} {ms mc : Nat}
    (hcode : CodeAt img base prog)
    (hk : prog[k]? = some instr)
    (hpc : s.pc = BitVec.ofNat 64 (base + 4 * k))
    (hlt : base + 4 * k < 2 ^ 64)
    (hsup : Supported instr) (hne : instr ≠ .ECALL)
    (hmem : memoryArgumentsValid s instr = true)
    (hs' : execInstrBr s instr = s')
    (hnext : RunsP img s' spec P ms mc) :
    RunsP img s spec P (ms + 1) (mc + 1) := by
  have hfetch := fetch_of_codeAt_opt hcode hk hpc hlt
  have hstep : ordinaryStep s (.base instr) = some s' := by
    cases instr with
    | ECALL => exact absurd rfl hne
    | EBREAK | CSRS _ _ | LI _ _ | MV _ _ | NOP => exact False.elim hsup
    | _ => simp only [ordinaryStep, hmem, ↓reduceIte, hs']
  exact RunsP.step_prepend hfetch hsup hne hstep hnext

/-- Hash `ECALL` rule at index `k` of a `CodeAt` slice. -/
theorem RunsP.hash_at {α : Type} {img : Image} {base : Nat} {prog : List Instr}
    {k : Nat} {s : MachineState} {q : Query}
    {cont : BitVec 256 → OracleComp HashSpec α} {P : α → MachineState → Prop} {ms mc : Nat}
    (hcode : CodeAt img base prog)
    (hk : prog[k]? = some .ECALL)
    (hpc : s.pc = BitVec.ofNat 64 (base + 4 * k))
    (hlt : base + 4 * k < 2 ^ 64)
    (hx5 : s.getReg .x5 = 0#64)
    (hval : hashArgumentsValid s = true)
    (hq : hashInput s = q)
    (hnext : ∀ ans : BitVec 256, RunsP img (writeHash s ans) (cont ans) P ms mc) :
    RunsP img s (queryH q >>= cont) P (ms + 1) (mc + ORACLE_QUERY_RISCV_CYCLES * q.blocks) :=
  RunsP.hash_prepend (fetch_of_codeAt_opt hcode hk hpc hlt) hx5 hval hq hnext

/-- Convenience: `memAccess` is `none` for all non-memory base instructions. -/
theorem memoryArgumentsValid_alu (s : MachineState) (instr : Instr)
    (h : memAccess s instr = none) :
    memoryArgumentsValid s instr = true := by
  simp [memoryArgumentsValid, h]

/-- Specialized `RunsP.step_at` for ALU/branch/jump instructions (no memory check needed). -/
theorem RunsP.step_alu {α : Type} {img : Image} {base : Nat} {prog : List Instr}
    {k : Nat} {instr : Instr} {s : MachineState}
    {spec : OracleComp HashSpec α} {P : α → MachineState → Prop} {ms mc : Nat}
    (hcode : CodeAt img base prog)
    (hk : prog[k]? = some instr)
    (hpc : s.pc = BitVec.ofNat 64 (base + 4 * k))
    (hlt : base + 4 * k < 2 ^ 64)
    (hsup : Supported instr) (hne : instr ≠ .ECALL)
    (hnomem : memAccess s instr = none)
    (hnext : RunsP img (execInstrBr s instr) spec P ms mc) :
    RunsP img s spec P (ms + 1) (mc + 1) :=
  RunsP.step_at hcode hk hpc hlt hsup hne (memoryArgumentsValid_alu s instr hnomem) rfl hnext

/-- Specialized `RunsP.step_at` for `LD`. -/
theorem RunsP.step_ld {α : Type} {img : Image} {base : Nat} {prog : List Instr}
    {k : Nat} {rd rs1 : Reg} {imm : BitVec 12} {addr : Nat} {s : MachineState}
    {spec : OracleComp HashSpec α} {P : α → MachineState → Prop} {ms mc : Nat}
    (hcode : CodeAt img base prog)
    (hk : prog[k]? = some (.LD rd rs1 imm))
    (hpc : s.pc = BitVec.ofNat 64 (base + 4 * k))
    (hlt : base + 4 * k < 2 ^ 64)
    (haddr : s.getReg rs1 + signExtend12 imm = BitVec.ofNat 64 addr)
    (halign : addr % 8 = 0) (hbound : addr + 8 ≤ MEMORY_BYTES)
    (hnext : RunsP img ((s.setReg rd (s.getMem (BitVec.ofNat 64 addr))).setPC (s.pc + 4)) spec P ms mc) :
    RunsP img s spec P (ms + 1) (mc + 1) :=
  RunsP.step_at hcode hk hpc hlt trivial (fun h => by cases h)
    (memoryArgumentsValid_LD s rd rs1 imm addr haddr halign hbound)
    (by simp only [execInstrBr, haddr]) hnext

/-- Specialized `RunsP.step_at` for `SD`. -/
theorem RunsP.step_sd {α : Type} {img : Image} {base : Nat} {prog : List Instr}
    {k : Nat} {rs1 rs2 : Reg} {imm : BitVec 12} {addr : Nat} {s : MachineState}
    {spec : OracleComp HashSpec α} {P : α → MachineState → Prop} {ms mc : Nat}
    (hcode : CodeAt img base prog)
    (hk : prog[k]? = some (.SD rs1 rs2 imm))
    (hpc : s.pc = BitVec.ofNat 64 (base + 4 * k))
    (hlt : base + 4 * k < 2 ^ 64)
    (haddr : s.getReg rs1 + signExtend12 imm = BitVec.ofNat 64 addr)
    (halign : addr % 8 = 0) (hbound : addr + 8 ≤ MEMORY_BYTES)
    (hnext : RunsP img ((s.setMem (BitVec.ofNat 64 addr) (s.getReg rs2)).setPC (s.pc + 4)) spec P ms mc) :
    RunsP img s spec P (ms + 1) (mc + 1) :=
  RunsP.step_at hcode hk hpc hlt trivial (fun h => by cases h)
    (memoryArgumentsValid_SD s rs1 rs2 imm addr haddr halign hbound)
    (by simp only [execInstrBr, haddr]) hnext

/-- `setReg .x0 v = id` helper for `JAL .x0` / `JALR .x0`. -/
theorem setReg_x0 (s : MachineState) (v : Word) : s.setReg .x0 v = s := rfl

theorem getReg_x0 (s : MachineState) : s.getReg .x0 = 0#64 := rfl

theorem getReg_setMem (s : MachineState) (a v : Word) (r : Reg) :
    (s.setMem a v).getReg r = s.getReg r := by
  cases r <;> rfl

theorem pc_setPC (s : MachineState) (p : Word) : (s.setPC p).pc = p := rfl

theorem pc_writeHash (s : MachineState) (ans : BitVec 256) :
    (writeHash s ans).pc = s.pc + 4 := rfl

end ShrincsGolfCandidate.RiscvStep
