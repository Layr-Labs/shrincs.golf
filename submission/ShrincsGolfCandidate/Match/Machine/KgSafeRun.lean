-- PiHiker, modified 2026-12-15. Updated the keygen image size in comments.
-- Based on @abhay, Layr-Labs/shrincs.golf PR 925,
-- 649d9f9df4ce746c269b46f653a196a5ae3f8326 (Apache-2.0).
-- This version of the file is rayonx's (Layr-Labs/shrincs.golf PR 942, submission af0327b7). Included 2026-12-15;
-- only the image size in one comment was corrected.
import ShrincsGolfCandidate.Match.Machine.KgVmBoot
import ShrincsGolfCandidate.Match.Machine.SrAll
import ShrincsGolfCandidate.Match.Machine.SrBatchAll
import ShrincsGolfCandidate.Match.Machine.PkCalls
import ShrincsGolfCandidate.Match.Machine.RodInit
import ShrincsGolfCandidate.Match.Machine.IfaceSign
import ShrincsGolfCandidate.S2795.Machine.TreeLeafBase
import ShrincsGolfCandidate.Match.ProgramSearchDefs
import ShrincsGolfCandidate.Match.Machine.TreeAll
import ShrincsGolfCandidate.Match.Machine.TreeAllAt

/-!
# Certified Keygen VM Guest Execution, Memory Safety & Emulation Lifting (`KgSafeRun.lean`)

1. Defines `SafeExec` (every step stays on `LivePC` and accesses memory strictly outside `[VM_LO, VM_HI)`)
   and proves the generic emulation lifting theorem `execute_emulate_eval` from `KgVmExec`.
2. Proves `Sr.SrAt kgGuestImage KG_PC_ms_search` so all pre-built `Sr*` search theorems apply verbatim.
3. Proves functional correctness (`SimRun`) and `LivePC` + memory safety (`PSteps` / `SafeExec`) for
   the compact guest keygen image (`kgGuestImage`), then lifts to `emuKeygenImage` (`2,956 B`).
-/

namespace ShrincsGolfCandidate.S2769.Machine.KgSafe

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.S2769.Fold (foldA foldM)
open ShrincsGolfCandidate.S2769.Scheme.Fold (foldChainM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2769.Machine.KgVm

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

private theorem wadd (a b : Word) : (a + b).toNat = (a.toNat + b.toNat) % 2 ^ 64 := BitVec.toNat_add a b
private theorem wof (n : Nat) : (BitVec.ofNat 64 n).toNat = n % 2 ^ 64 := BitVec.toNat_ofNat n 64

theorem live_take {code : List (BitVec 32)} {base : Word} {off len : Nat}
    (h : ∀ j < len, LivePC (base + BitVec.ofNat 64 (4 * j))) :
    ∀ j < ((code.drop off).take len).length, LivePC (base + BitVec.ofNat 64 (4 * j)) := fun j hj =>
  h j (lt_of_lt_of_le hj (List.length_take_le len _))

/-! ## Section 1: `SafeExec` & Generic Emulation Lifting -/

/-- Every reachable step of `Riscv.execute img fuel s` (under every oracle answer function)
fetches from a `LivePC` and accesses memory strictly outside `[VM_LO, VM_HI)`. -/
def SafeExec (img : Image) : Nat → MachineState → Prop
  | 0, _ => True
  | fuel + 1, s =>
    LivePC s.pc ∧
    match fetch img s with
    | none => True
    | some (.base .ECALL) =>
      if s.getReg .x5 = 0#64 ∧ hashArgumentsValid s = true then
        SafeHash s ∧ ∀ ans : BitVec 256, SafeExec img fuel (writeHash s ans)
      else True
    | some i =>
      SafeInstr s i ∧
      match ordinaryStep s i with
      | none => True
      | some s' => SafeExec img fuel s'

theorem SafeExec.mono {img : Image} :
    ∀ {f₁ f₂ : Nat} {s : MachineState}, f₁ ≤ f₂ → SafeExec img f₂ s → SafeExec img f₁ s
  | 0, _, _, _, _ => trivial
  | _ + 1, 0, _, hle, _ => absurd hle (by omega)
  | f₁ + 1, f₂ + 1, s, hle, ⟨hlive, hrest⟩ => by
    refine ⟨hlive, ?_⟩
    cases hf : fetch img s with
    | none => trivial
    | some i =>
      rw [hf] at hrest
      cases i with
      | base j =>
        cases j <;> dsimp only at hrest ⊢
        case ECALL =>
          split_ifs at hrest ⊢ with hcond
          exact ⟨hrest.1, fun ans => SafeExec.mono (by omega) (hrest.2 ans)⟩
        all_goals
          refine ⟨hrest.1, ?_⟩
          cases hs : ordinaryStep s _ with
          | none => trivial
          | some s' => rw [hs] at hrest; exact SafeExec.mono (by omega) hrest.2
      | word _ _ _ _ =>
        dsimp only at hrest ⊢
        refine ⟨hrest.1, ?_⟩
        cases hs : ordinaryStep s _ with
        | none => trivial
        | some s' => rw [hs] at hrest; exact SafeExec.mono (by omega) hrest.2
      | sraiw _ _ _ =>
        dsimp only at hrest ⊢
        refine ⟨hrest.1, ?_⟩
        cases hs : ordinaryStep s _ with
        | none => trivial
        | some s' => rw [hs] at hrest; exact SafeExec.mono (by omega) hrest.2

theorem SafeExec.of_psteps {img : Image} {s t : MachineState} {k c : Nat}
    (h : PSteps img LivePC s k c t) :
    ∀ {fuel : Nat}, SafeExec img (fuel - k) t → SafeExec img fuel s := by
  induction h with
  | refl s => intro fuel hs; simpa using hs
  | @step s t u i k c hf hs hsafe hlive tail ih =>
    intro fuel htail
    cases fuel with
    | zero => trivial
    | succ f =>
      have hne : i ≠ .base .ECALL := ordinaryStep_ne_ecall hs
      refine ⟨hlive, ?_⟩
      rw [hf]
      have hsub : f - k = f + 1 - (k + 1) := by omega
      cases i with
      | base j =>
        cases j
        case ECALL => exact absurd rfl hne
        all_goals
          refine ⟨hsafe, ?_⟩
          rw [hs]
          exact ih (hsub ▸ htail)
      | word _ _ _ _ =>
        refine ⟨hsafe, ?_⟩
        rw [hs]
        exact ih (hsub ▸ htail)
      | sraiw _ _ _ =>
        refine ⟨hsafe, ?_⟩
        rw [hs]
        exact ih (hsub ▸ htail)

theorem SafeExec.of_halt {img : Image} {s : MachineState}
    (hlive : LivePC s.pc) (hf : fetch img s = some (.base .ECALL)) (h5 : s.getReg .x5 = 1#64) :
    ∀ fuel, SafeExec img fuel s
  | 0 => trivial
  | _ + 1 => by
    refine ⟨hlive, ?_⟩
    rw [hf]
    have hne : ¬ (s.getReg .x5 = 0#64 ∧ hashArgumentsValid s = true) := by rw [h5]; simp
    simp [hne]

theorem SafeExec.of_hash {img : Image} {s : MachineState}
    (hlive : LivePC s.pc) (hf : fetch img s = some (.base .ECALL))
    (h5 : s.getReg .x5 = 0#64) (hv : hashArgumentsValid s = true) (hsafe : SafeHash s)
    {fuel : Nat} (hcont : ∀ ans : BitVec 256, SafeExec img (fuel - 1) (writeHash s ans)) :
    SafeExec img fuel s := by
  cases fuel with
  | zero => trivial
  | succ f =>
    refine ⟨hlive, ?_⟩
    rw [hf]
    simp only [h5, hv, and_self, ↓reduceIte]
    exact ⟨hsafe, fun ans => hcont ans⟩

private theorem readBuffer_of_mem_eq {s1 s2 : MachineState} (hm : ∀ a, s1.getMem a = s2.getMem a)
    (addr n : Nat) : readBuffer s1 addr n = readBuffer s2 addr n := by
  unfold readBuffer; congr 1; apply Finset.sum_congr rfl
  intro i _; simp only [MachineState.getByte, hm]

private theorem execute_ordinary_step {img : Image} {s s' : MachineState} {i : Instruction}
    (fuel : Nat) (hf : fetch img s = some i) (hs : ordinaryStep s i = some s') :
    Riscv.execute img (fuel + 1) s =
      (fun r => r.charge (instructionCycles i) 0) <$> Riscv.execute img fuel s' :=
  (Steps.step hf hs (Steps.refl s')).execute fuel

private theorem eval_query_bind {α : Type} (ans : Hash) (q : Query) (f : BitVec 256 → OracleComp HashSpec α) :
    evalWithAnswerFn ans ((liftM (OracleSpec.query (spec := HashSpec) q) : OracleComp HashSpec (BitVec 256)) >>= f) =
      evalWithAnswerFn ans (f (ans q)) := by
  rw [evalWithAnswerFn_bind]; rfl

private theorem hashCalls_query_bind {α : Type} (ans : Hash) (q : Query) (f : BitVec 256 → OracleComp HashSpec α) :
    hashCalls ans ((liftM (OracleSpec.query (spec := HashSpec) q) : OracleComp HashSpec (BitVec 256)) >>= f) =
      1 + hashCalls ans (f (ans q)) := rfl

/-- Generic VM emulation lifting theorem: if `HostMatches kgUops64 h g` and `SafeExec kgGuestImage fuel g`,
then whenever `kgGuestImage` terminates with `.success`, `emuKeygenImage` terminates with `.success`,
produces the exact same 16-byte public key buffer, makes the exact same number of compressions and
hash calls, and uses at most `30 * fuel + ORACLE_QUERY_RISCV_CYCLES * compressions + 26` cycles. -/
theorem execute_emulate_eval (ans : Hash) :
    ∀ (fuel hostFuel : Nat) (h g : MachineState),
      HostMatches kgUops64 h g →
      SafeExec kgGuestImage fuel g →
      30 * fuel + 26 ≤ hostFuel →
      let ge := evalWithAnswerFn ans (Riscv.execute kgGuestImage fuel g)
      let he := evalWithAnswerFn ans (Riscv.execute emuKeygenImage hostFuel h)
      ge.exit = .success →
        he.exit = .success ∧
        readBuffer he.state 32 16 = readBuffer ge.state 32 16 ∧
        he.compressions = ge.compressions ∧
        hashCalls ans (Riscv.execute emuKeygenImage hostFuel h) =
          hashCalls ans (Riscv.execute kgGuestImage fuel g) ∧
        he.cycles ≤ 30 * fuel + ORACLE_QUERY_RISCV_CYCLES * ge.compressions + 26
  | 0, _, _, g, _, _, _, hok => by
    simp [Riscv.execute, evalWithAnswerFn] at hok
  | fuel + 1, hostFuel, h, g, hm, ⟨hlive, hsafe⟩, hfuel, hok => by
    cases hf : fetch kgGuestImage g with
    | none =>
      simp [Riscv.execute, hf, evalWithAnswerFn] at hok
    | some i =>
      rw [hf] at hsafe
      have := Classical.dec (i = .base .ECALL)
      by_cases hec : i = .base .ECALL
      · subst hec
        dsimp only at hsafe
        by_cases h50 : g.getReg .x5 = 0#64
        · by_cases hv : hashArgumentsValid g = true
          · simp only [h50, hv, and_self, ↓reduceIte] at hsafe
            obtain ⟨hsafe_h, hcont⟩ := hsafe
            obtain ⟨he, ke, hke, ste, hfe, hpe, hs0, hs1, hs2, hs4, h5e, h10e, h11e, h12e, h28e, hmeme⟩ :=
              emu_ecall_pre hm hlive hf
            obtain ⟨hv_he, hq_he⟩ := emu_hash_input_eq hm h10e h11e h12e hmeme hv hsafe_h
            set q := hashInput g
            have hgb : Riscv.execute kgGuestImage (fuel + 1) g =
                (liftM (OracleSpec.query (spec := HashSpec) q) : OracleComp HashSpec (BitVec 256)) >>= fun a =>
                  (fun r => r.charge (ORACLE_QUERY_RISCV_CYCLES * q.blocks) q.blocks) <$>
                    Riscv.execute kgGuestImage fuel (writeHash g a) :=
              execute_hash fuel hf h50 hv
            have hke_f : (hostFuel - ke) + ke = hostFuel := by omega
            have h1_f : (hostFuel - ke - 1) + 1 = hostFuel - ke := by omega
            have hhe_exec : Riscv.execute emuKeygenImage hostFuel h =
                (fun r => r.charge ke 0) <$>
                  ((liftM (OracleSpec.query (spec := HashSpec) q) : OracleComp HashSpec (BitVec 256)) >>= fun a =>
                    (fun r => r.charge (ORACLE_QUERY_RISCV_CYCLES * q.blocks) q.blocks) <$>
                      Riscv.execute emuKeygenImage (hostFuel - ke - 1) (writeHash he a)) := by
              have h1 := ste.execute (hostFuel - ke); rw [hke_f] at h1
              have h2 := execute_hash (hostFuel - ke - 1) hfe (h5e.trans h50) hv_he; rw [h1_f, hq_he] at h2
              rw [h1, h2]
            set a := ans q
            obtain ⟨h', stpost, hm'⟩ := emu_hash_post a hm hpe hs0 hs1 hs2 hs4 h12e h28e hmeme hv hsafe_h
            have hp_f : (hostFuel - ke - 1 - 3) + 3 = hostFuel - ke - 1 := by omega
            have hpost_exec : Riscv.execute emuKeygenImage (hostFuel - ke - 1) (writeHash he a) =
                (fun r => r.charge 6 0) <$> Riscv.execute emuKeygenImage (hostFuel - ke - 1 - 3) h' := by
              have h1 := stpost.execute (hostFuel - ke - 1 - 3); rwa [hp_f] at h1
            have hok' : (evalWithAnswerFn ans (Riscv.execute kgGuestImage fuel (writeHash g a))).exit = .success := by
              rw [hgb, eval_query_bind, evalWithAnswerFn_map] at hok
              exact hok
            have ih := execute_emulate_eval ans fuel (hostFuel - ke - 1 - 3) h' (writeHash g a) hm'
              (hcont a) (by omega) hok'
            rw [hhe_exec, hgb]
            simp only [evalWithAnswerFn_map, eval_query_bind, Base.hashCalls_map, hashCalls_query_bind, Execution.charge]
            rw [show ans q = a from rfl, hpost_exec]
            simp only [evalWithAnswerFn_map, Base.hashCalls_map, Execution.charge, Nat.zero_add]
            refine ⟨ih.1, ih.2.1, by rw [ih.2.2.1], by rw [ih.2.2.2.1], ?_⟩
            have hmul : ORACLE_QUERY_RISCV_CYCLES * (q.blocks + (evalWithAnswerFn ans (Riscv.execute kgGuestImage fuel (writeHash g a))).compressions) =
                ORACLE_QUERY_RISCV_CYCLES * q.blocks + ORACLE_QUERY_RISCV_CYCLES * (evalWithAnswerFn ans (Riscv.execute kgGuestImage fuel (writeHash g a))).compressions :=
              Nat.mul_add ..
            have := ih.2.2.2.2
            omega
          · simp [Riscv.execute, hf, h50, hv, evalWithAnswerFn] at hok
        · by_cases h51 : g.getReg .x5 = 1#64
          · obtain ⟨he, ke, hke, ste, hfe, _, _, _, _, _, h5e, h10e, _, _, _, hmeme⟩ :=
              emu_ecall_pre hm hlive hf
            have hke_f : (hostFuel - ke) + ke = hostFuel := by omega
            have h1_f : (hostFuel - ke - 1) + 1 = hostFuel - ke := by omega
            have hhe_exec : Riscv.execute emuKeygenImage hostFuel h =
                (fun (r : Execution) => r.charge ke 0) <$>
                  (pure ({ exit := if he.getReg .x10 = 0 then .success else .failure,
                           state := he, cycles := 1, compressions := 0 } : Execution) : OracleComp HashSpec Execution) := by
              have h1 := ste.execute (hostFuel - ke); rw [hke_f] at h1
              have h2 := execute_halt (hostFuel - ke - 1) hfe (h5e.trans h51); rw [h1_f] at h2
              rw [h1, h2]
            have hge_exec : Riscv.execute kgGuestImage (fuel + 1) g =
                pure ({ exit := if g.getReg .x10 = 0 then .success else .failure,
                        state := g, cycles := 1, compressions := 0 } : Execution) :=
              execute_halt fuel hf h51
            have hrb_he : readBuffer he 32 16 = readBuffer h 32 16 := readBuffer_of_mem_eq hmeme 32 16
            have hrb_h : readBuffer h 32 16 = readBuffer g 32 16 := hm.readBuffer_eq (Or.inl (by decide))
            rw [hge_exec] at hok
            rw [hhe_exec, hge_exec]
            simp only [evalWithAnswerFn_map, evalWithAnswerFn_pure, Base.hashCalls_map, Execution.charge, h10e] at hok ⊢
            refine ⟨hok, by rw [hrb_he, hrb_h], trivial, rfl, by omega⟩
          · simp [Riscv.execute, hf, h50, h51, evalWithAnswerFn] at hok
      · have hsafe_ord : SafeInstr g i ∧ match ordinaryStep g i with | none => True | some g' => SafeExec kgGuestImage fuel g' := by
          cases i with
          | base j => cases j <;> first | exact absurd rfl hec | exact hsafe
          | word _ _ _ _ => exact hsafe
          | sraiw _ _ _ => exact hsafe
        cases hs : ordinaryStep g i with
        | none =>
          exfalso
          unfold Riscv.execute at hok; rw [hf] at hok
          cases i with
          | base j => cases j <;> first | exact absurd rfl hec | (simp [hs, evalWithAnswerFn] at hok)
          | word _ _ _ _ => simp [hs, evalWithAnswerFn] at hok
          | sraiw _ _ _ => simp [hs, evalWithAnswerFn] at hok
        | some g' =>
          rw [hs] at hsafe_ord
          obtain ⟨h', k, c, hk, hc, st, hm'⟩ := emu_ordinary_step hm hlive hf hs hsafe_ord.1
          have hge_exec := execute_ordinary_step fuel hf hs
          have hkf : (hostFuel - k) + k = hostFuel := by omega
          have hhe_exec : Riscv.execute emuKeygenImage hostFuel h =
              (fun r => r.charge c 0) <$> Riscv.execute emuKeygenImage (hostFuel - k) h' := by
            have h1 := st.execute (hostFuel - k); rwa [hkf] at h1
          have hok' : (evalWithAnswerFn ans (Riscv.execute kgGuestImage fuel g')).exit = .success := by
            simpa [hge_exec, evalWithAnswerFn_map, Execution.charge] using hok
          have ih := execute_emulate_eval ans fuel (hostFuel - k) h' g' hm' hsafe_ord.2 (by omega) hok'
          rw [hhe_exec, hge_exec]
          simp only [evalWithAnswerFn_map, Base.hashCalls_map, Execution.charge, Nat.zero_add]
          refine ⟨ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, ?_⟩
          have := ih.2.2.2.2
          omega

/-! ## Section 2: `CodeAt` Slices for `kgGuestImage` & `srAt_guest` -/

abbrev KG_PC_start_head_g : Word := 0x1000#64
abbrev KG_PC_rodec_g      : Word := 0x1050#64
abbrev KG_PC_ms_enter_g   : Word := 0x1ab4#64
abbrev KG_PC_coefs_g      : Word := 0x1b68#64
abbrev KG_PC_ht_tree_g    : Word := 0x1c44#64
abbrev KG_PC_run_fold_g   : Word := 0x1cf0#64
abbrev KG_PC_run_chain_g  : Word := 0x1da0#64
abbrev KG_PC_rows_g       : Word := 0x1e38#64
abbrev KG_PC_poly_at_g    : Word := 0x1f2c#64
abbrev KG_PC_mulmod_g     : Word := 0x1f70#64
abbrev KG_PC_pk_chain_g   : Word := 0x23e4#64

def CODE_kg_start_head_g : List (BitVec 32) := kgGuestCode.take 20
def CODE_kg_rodec_g      : List (BitVec 32) := (kgGuestCode.drop 20).take 18
def CODE_kg_ms_enter_g   : List (BitVec 32) := (kgGuestCode.drop 685).take 12
def CODE_KG_coefs_g      : List (BitVec 32) := (kgGuestCode.drop 730).take 55
def CODE_KG_ht_tree_g    : List (BitVec 32) := (kgGuestCode.drop 785).take 43
def CODE_run_foldKG_g    : List (BitVec 32) := (kgGuestCode.drop 828).take 44
def CODE_run_chainKG_g   : List (BitVec 32) := (kgGuestCode.drop 872).take 38
def CODE_kg_rows_g       : List (BitVec 32) := (kgGuestCode.drop 910).take 61
def CODE_KG_poly_at_g    : List (BitVec 32) := (kgGuestCode.drop 971).take 17
def CODE_pk_chainKG_g    : List (BitVec 32) := (kgGuestCode.drop 1273).take 66

private theorem codeAt_guest_slice (idx len : Nat) (h : idx + len ≤ 1503) :
    CodeAt kgGuestImage (BitVec.ofNat 64 (0x1000 + 4 * idx)) ((kgGuestCode.drop idx).take len) := by
  refine ⟨by rw [bv_ofNat_toNat_of_lt (by omega)]; omega,
    by rw [bv_ofNat_toNat_of_lt (by omega)]; omega,
    by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega, ?_⟩
  have hq : ((BitVec.ofNat 64 (0x1000 + 4 * idx)).toNat - 0x1000) / 4 = idx := by
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  change ((kgGuestCode.drop idx).take len) <+: kgGuestCode.drop (((BitVec.ofNat 64 (0x1000 + 4 * idx)).toNat - 0x1000) / 4)
  rw [hq]
  exact List.take_prefix len (kgGuestCode.drop idx)

private theorem codeAt_guest_eq (idx len : Nat) (code : List (BitVec 32)) (h : idx + len ≤ 1503)
    (heq : (kgGuestCode.drop idx).take len = code) :
    CodeAt kgGuestImage (BitVec.ofNat 64 (0x1000 + 4 * idx)) code :=
  heq ▸ codeAt_guest_slice idx len h

theorem codeAt_g_start_head : CodeAt kgGuestImage KG_PC_start_head_g CODE_kg_start_head_g :=
  codeAt_guest_slice 0 20 (by decide)
theorem codeAt_g_rodec : CodeAt kgGuestImage KG_PC_rodec_g CODE_kg_rodec_g :=
  codeAt_guest_slice 20 18 (by decide)
theorem codeAt_g_ms_enter : CodeAt kgGuestImage KG_PC_ms_enter_g CODE_kg_ms_enter_g :=
  codeAt_guest_slice 685 12 (by decide)
theorem codeAt_g_coefs : CodeAt kgGuestImage KG_PC_coefs_g CODE_KG_coefs_g :=
  codeAt_guest_slice 730 55 (by decide)
theorem codeAt_g_ht_tree : CodeAt kgGuestImage KG_PC_ht_tree_g CODE_KG_ht_tree_g :=
  codeAt_guest_slice 785 43 (by decide)
theorem codeAt_g_run_fold : CodeAt kgGuestImage KG_PC_run_fold_g CODE_run_foldKG_g :=
  codeAt_guest_slice 828 44 (by decide)
theorem codeAt_g_run_chain : CodeAt kgGuestImage KG_PC_run_chain_g CODE_run_chainKG_g :=
  codeAt_guest_slice 872 38 (by decide)
theorem codeAt_g_rows : CodeAt kgGuestImage KG_PC_rows_g CODE_kg_rows_g :=
  codeAt_guest_slice 910 61 (by decide)
theorem codeAt_g_poly_at : CodeAt kgGuestImage KG_PC_poly_at_g CODE_KG_poly_at_g :=
  codeAt_guest_slice 971 17 (by decide)
theorem codeAt_g_mulmod : CodeAt kgGuestImage KG_PC_mulmod_g mulmodC :=
  codeAt_guest_eq 988 50 mulmodC (by decide) (by decide +kernel)
theorem codeAt_g_pk_chain : CodeAt kgGuestImage KG_PC_pk_chain_g CODE_pk_chainKG_g :=
  codeAt_guest_slice 1273 66 (by decide)

theorem codeAt_g_hout_nodem : CodeAt kgGuestImage (Sr.ad KG_PC_ms_search 643) CODE_hout_nodem :=
  codeAt_guest_eq 697 13 CODE_hout_nodem (by decide) (by decide +kernel)
theorem codeAt_g_hash_merge_m : CodeAt kgGuestImage (Sr.ad KG_PC_ms_search 656) CODE_hash_merge_m :=
  codeAt_guest_eq 710 20 CODE_hash_merge_m (by decide) (by decide +kernel)

/-- All four `SrAt` code ranges are verbatim identical to `#898`'s `keygenImage`,
so every pre-built `Sr*` theorem (`Sr.lazyTop`, `Sr.batch_of_hash`, `Sr.Top.fillS`, `Sr.Top.retS`)
applies directly to `kgGuestImage`. -/
theorem srAt_guest : Sr.SrAt kgGuestImage KG_PC_ms_search :=
  ⟨⟨codeAt_guest_eq 38 16 CODE_ms_go (by decide) (by decide +kernel),
    codeAt_guest_eq 415 5 CODE_ms_base (by decide) (by decide +kernel),
    codeAt_guest_eq 420 15 CODE_ms_kids (by decide) (by decide +kernel),
    codeAt_guest_eq 450 24 CODE_ms_htip (by decide) (by decide +kernel),
    Or.inr rfl,
    codeAt_guest_eq 1357 128 CODE_ms_fix (by decide) (by decide +kernel),
    codeAt_guest_eq 1237 36 CODE_KG_tip_pad (by decide) (by decide +kernel),
    codeAt_guest_eq 1485 18 CODE_KG_ms_f (by decide) (by decide +kernel),
    codeAt_guest_eq 474 14 CODE_ms_append (by decide) (by decide +kernel),
    codeAt_guest_eq 488 33 CODE_ms_link (by decide) (by decide +kernel),
    codeAt_guest_eq 521 28 CODE_ms_mark (by decide) (by decide +kernel),
    codeAt_guest_eq 627 10 CODE_ms_pair (by decide) (by decide +kernel),
    codeAt_guest_eq 637 18 CODE_ms_next_pair (by decide) (by decide +kernel),
    codeAt_guest_eq 655 30 CODE_ms_read (by decide) (by decide +kernel),
    codeAt_g_hout_nodem,
    codeAt_g_hash_merge_m⟩,
   codeAt_guest_eq 54 361 CODE_ms_search (by decide) (by decide +kernel),
   codeAt_guest_eq 435 15 CODE_ms_hjoin (by decide) (by decide +kernel),
   codeAt_guest_eq 549 78 CODE_ms_twins (by decide) (by decide +kernel)⟩

/-- Helper: every PC in a contiguous live index range `[idx, idx + len)` satisfies `LivePC`. -/
theorem livePC_of_range (idx len : Nat) (h : idx + len ≤ N_UOPS)
    (hl : (List.range len).all (fun j => isLiveIdx (idx + j)) = true) :
    ∀ j < len, LivePC (BitVec.ofNat 64 (0x1000 + 4 * idx) + BitVec.ofNat 64 (4 * j)) := by
  intro j hj
  have hmem : j ∈ List.range len := List.mem_range.mpr hj
  have hlive : isLiveIdx (idx + j) = true := List.all_eq_true.mp hl j hmem
  have hto : (BitVec.ofNat 64 (0x1000 + 4 * idx) + BitVec.ofNat 64 (4 * j)).toNat = 0x1000 + 4 * (idx + j) := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, N_UOPS] at h ⊢; omega
  refine ⟨by rw [hto]; omega, by rw [hto]; omega, ?_⟩
  rw [hto, show (0x1000 + 4 * (idx + j) - 0x1000) / 4 = idx + j by omega]
  exact hlive

theorem livePC_at (idx : Nat) (hl : isLiveIdx idx = true) :
    LivePC (BitVec.ofNat 64 (0x1000 + 4 * idx)) := by
  have hlt := isLiveIdx_lt hl
  have hto : (BitVec.ofNat 64 (0x1000 + 4 * idx)).toNat = 0x1000 + 4 * idx := by
    simp only [BitVec.toNat_ofNat, N_UOPS] at hlt ⊢; omega
  refine ⟨by rw [hto]; omega, by rw [hto]; omega, ?_⟩
  rw [hto, show (0x1000 + 4 * idx - 0x1000) / 4 = idx by omega]
  exact hl

/-! ## Section 3a: `KgDec` (`kg_rodec` + `kg_rows` -> `guest_start`, `PSteps`) -/

namespace KgDecG

theorem kg_len : kgData.length = 16 := by decide +kernel

def startMem : MachineState := initialMachine.writeBytesAsWords 0xfffff0#64 kgData

def TableRegion (s : MachineState) : Prop :=
  ∀ k < 80, let a := BitVec.ofNat 64 (0xfffd80 + 8 * k)
            s.getMem a = startMem.getMem a

def seed : SymState :=
  ⟨(RegFile.init.set .x2 (.c 0xfffff0#64)).set .x9 (.c 0#64),
    [(⟨none, 0xfffff0#64⟩, .c 0x1a08444abbab8b96#64),
     (⟨none, 0xfffff8#64⟩, .c 0x01830e470f0713c8#64)], []⟩

theorem seed_eq (s : MachineState) (hpc : s.pc = 0x1000#64)
    (hsp : s.getReg .x2 = 0xfffff0#64) (hx9 : s.getReg .x9 = 0#64) (h : TableRegion s) :
    seed.toState s 0x1000#64 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact hsp.symm | exact hx9.symm
  · funext a
    change memEval s seed.mem a = s.getMem a
    change (if a = 0xfffff0#64 then 0x1a08444abbab8b96#64 else
      if a = 0xfffff8#64 then 0x01830e470f0713c8#64 else s.getMem a) = _
    split
    · subst a; exact (show 0x1a08444abbab8b96#64 = startMem.getMem 0xfffff0#64 by decide +kernel).trans (h 78 (by decide)).symm
    · split
      · subst a; exact (show 0x01830e470f0713c8#64 = startMem.getMem 0xfffff8#64 by decide +kernel).trans (h 79 (by decide)).symm
      · rfl
  · exact hpc.symm

shrincs_block enter := symRunAux {} (CODE_kg_start_head_g.take 1) KG_PC_start_head_g 4 seed
shrincs_block initRows := symRunAux {} CODE_kg_rodec_g KG_PC_rodec_g 25 enter.res.st
shrincs_block row1a := symRunAux {} (CODE_kg_rows_g.take 2) KG_PC_rows_g 6 initRows.res.st
shrincs_block row1b := symRunAux {} ((CODE_kg_rows_g.drop 2).take 34) (KG_PC_rows_g + 8#64) 40 row1a.res.st
shrincs_block row2a := symRunAux {} ((CODE_kg_rows_g.drop 1).take 1) (KG_PC_rows_g + 4#64) 4 row1b.res.st
shrincs_block row2b := symRunAux {} ((CODE_kg_rows_g.drop 4).take 32) (KG_PC_rows_g + 16#64) 40 row2a.res.st
shrincs_block row3a := symRunAux {} ((CODE_kg_rows_g.drop 1).take 1) (KG_PC_rows_g + 4#64) 4 row2b.res.st
shrincs_block row3b := symRunAux {} ((CODE_kg_rows_g.drop 4).take 32) (KG_PC_rows_g + 16#64) 40 row3a.res.st
shrincs_block row4a := symRunAux {} ((CODE_kg_rows_g.drop 1).take 1) (KG_PC_rows_g + 4#64) 4 row3b.res.st
shrincs_block row4b := symRunAux {} ((CODE_kg_rows_g.drop 4).take 32) (KG_PC_rows_g + 16#64) 40 row4a.res.st
shrincs_block row5a := symRunAux {} ((CODE_kg_rows_g.drop 1).take 1) (KG_PC_rows_g + 4#64) 4 row4b.res.st
shrincs_block row5b := symRunAux {} ((CODE_kg_rows_g.drop 2).take 34) (KG_PC_rows_g + 8#64) 40 row5a.res.st
shrincs_block row6a := symRunAux {} ((CODE_kg_rows_g.drop 1).take 1) (KG_PC_rows_g + 4#64) 4 row5b.res.st
shrincs_block row6b := symRunAux {} ((CODE_kg_rows_g.drop 4).take 32) (KG_PC_rows_g + 16#64) 40 row6a.res.st
shrincs_block row7a := symRunAux {} ((CODE_kg_rows_g.drop 1).take 1) (KG_PC_rows_g + 4#64) 4 row6b.res.st
shrincs_block row7b := symRunAux {} ((CODE_kg_rows_g.drop 4).take 32) (KG_PC_rows_g + 16#64) 40 row7a.res.st
shrincs_block row8a := symRunAux {} ((CODE_kg_rows_g.drop 1).take 1) (KG_PC_rows_g + 4#64) 4 row7b.res.st
shrincs_block row8b := symRunAux {} ((CODE_kg_rows_g.drop 4).take 32) (KG_PC_rows_g + 16#64) 40 row8a.res.st
shrincs_block finish := symRunAux {} ((CODE_kg_rows_g.drop 36).take 25) (KG_PC_rows_g + 144#64) 35 row8b.res.st

private theorem checked (s : MachineState) {code : List (BitVec 32)} {pc : Word}
    {fuel : Nat} {σ : SymState} {r : Result}
    (hr : symRunAux {} code pc fuel σ = some r) (hc : CodeAt kgGuestImage pc code)
    (hp : ∀ j < code.length, LivePC (pc + BitVec.ofNat 64 (4 * j)))
    (hs : symRunConstSafe {} code pc fuel σ = true) (ho : r.st.obl = []) :
    PSteps kgGuestImage LivePC (σ.toState s pc) r.steps r.cycles (r.toState s) :=
  (symRunAux_psteps_sound {} kgGuestImage LivePC s code pc fuel σ r hr hs hc hp (by simp [ho])).1

private def fixed (ws : SymMem) : Bool :=
  ws.all fun p => match p with
    | (⟨none, a⟩, .c _) => decide (0xfffd80 ≤ a.toNat)
    | _ => false

private theorem mem_fixed (ws : SymMem) (h : fixed ws = true) (s t : MachineState)
    (a : Word) (ha : a.toNat < 0xfffd80 ∨ s.getMem a = t.getMem a) :
    memEval s ws a = if a.toNat < 0xfffd80 then s.getMem a else memEval t ws a := by
  induction ws with
  | nil => rw [memEval_nil, memEval_nil]; split <;> simp_all
  | cons p ps ih =>
    simp only [fixed, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨⟨b, k⟩, e⟩ := p
    cases b <;> cases e <;> try cases h.1
    next v =>
      have hk : 0xfffd80 ≤ k.toNat := of_decide_eq_true h.1
      rw [memEval_cons, memEval_cons, ih h.2]
      change (if a = k then v else _) = if _ then _ else (if a = k then v else _)
      by_cases hl : a.toNat < 0xfffd80
      · simp only [if_pos hl, if_neg (show a ≠ k from by intro he; subst a; omega)]
      · simp only [if_neg hl]

private theorem fixed_end : fixed finish.res.st.mem = true := by decide +kernel
private theorem rows_eq : ∀ k < 80,
    memEval startMem finish.res.st.mem (BitVec.ofNat 64 (0xfffd80 + 8 * k)) =
      msWords.getD (240 + k) 0 := by decide +kernel

private theorem live_rows_sub (off len : Nat) (h : off + len ≤ 61) :
    ∀ j < len, LivePC ((KG_PC_rows_g + BitVec.ofNat 64 (4 * off)) + BitVec.ofNat 64 (4 * j)) := by
  intro j hj
  have h1 := livePC_of_range 910 61 (by decide) (by decide +kernel) (off + j) (by omega)
  have heq : (KG_PC_rows_g + BitVec.ofNat 64 (4 * off)) + BitVec.ofNat 64 (4 * j) =
      BitVec.ofNat 64 (0x1000 + 4 * 910) + BitVec.ofNat 64 (4 * (off + j)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [KG_PC_rows_g, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [heq]; exact h1

theorem kg_rodec (s : MachineState) (hpc : s.pc = 0x1000#64)
    (hsp : s.getReg .x2 = 0xfffff0#64) (hx9 : s.getReg .x9 = 0#64) (h : TableRegion s) :
    ∃ t k cyc, k ≤ 350 ∧ cyc ≤ 400 ∧ PSteps kgGuestImage LivePC s k cyc t ∧
      t.pc = 0x1004#64 ∧ t.getReg .x2 = 0xfffd80#64 ∧ t.getReg .x3 = 0x1000#64 ∧
      MsTabAt t 0xfffd80#64 3 ∧ (∀ a : Word, a.toNat < 0xfffd80 → t.getMem a = s.getMem a) := by
  have h_enter := checked s enter (CodeAt.sub codeAt_g_start_head 0 1 (by decide))
    (livePC_of_range 0 1 (by decide) (by decide +kernel)) (by decide +kernel) rfl
  have h_initRows := checked s initRows codeAt_g_rodec
    (livePC_of_range 20 18 (by decide) (by decide +kernel)) (by decide +kernel) rfl
  have h_row1a := checked s row1a (CodeAt.sub codeAt_g_rows 0 2 (by decide))
    (live_rows_sub 0 2 (by decide)) (by decide +kernel) rfl
  have h_row1b := checked s row1b (CodeAt.sub codeAt_g_rows 2 34 (by decide))
    (live_rows_sub 2 34 (by decide)) (by decide +kernel) rfl
  have h_row2a := checked s row2a (CodeAt.sub codeAt_g_rows 1 1 (by decide))
    (live_rows_sub 1 1 (by decide)) (by decide +kernel) rfl
  have h_row2b := checked s row2b (CodeAt.sub codeAt_g_rows 4 32 (by decide))
    (live_rows_sub 4 32 (by decide)) (by decide +kernel) rfl
  have h_row3a := checked s row3a (CodeAt.sub codeAt_g_rows 1 1 (by decide))
    (live_rows_sub 1 1 (by decide)) (by decide +kernel) rfl
  have h_row3b := checked s row3b (CodeAt.sub codeAt_g_rows 4 32 (by decide))
    (live_rows_sub 4 32 (by decide)) (by decide +kernel) rfl
  have h_row4a := checked s row4a (CodeAt.sub codeAt_g_rows 1 1 (by decide))
    (live_rows_sub 1 1 (by decide)) (by decide +kernel) rfl
  have h_row4b := checked s row4b (CodeAt.sub codeAt_g_rows 4 32 (by decide))
    (live_rows_sub 4 32 (by decide)) (by decide +kernel) rfl
  have h_row5a := checked s row5a (CodeAt.sub codeAt_g_rows 1 1 (by decide))
    (live_rows_sub 1 1 (by decide)) (by decide +kernel) rfl
  have h_row5b := checked s row5b (CodeAt.sub codeAt_g_rows 2 34 (by decide))
    (live_rows_sub 2 34 (by decide)) (by decide +kernel) rfl
  have h_row6a := checked s row6a (CodeAt.sub codeAt_g_rows 1 1 (by decide))
    (live_rows_sub 1 1 (by decide)) (by decide +kernel) rfl
  have h_row6b := checked s row6b (CodeAt.sub codeAt_g_rows 4 32 (by decide))
    (live_rows_sub 4 32 (by decide)) (by decide +kernel) rfl
  have h_row7a := checked s row7a (CodeAt.sub codeAt_g_rows 1 1 (by decide))
    (live_rows_sub 1 1 (by decide)) (by decide +kernel) rfl
  have h_row7b := checked s row7b (CodeAt.sub codeAt_g_rows 4 32 (by decide))
    (live_rows_sub 4 32 (by decide)) (by decide +kernel) rfl
  have h_row8a := checked s row8a (CodeAt.sub codeAt_g_rows 1 1 (by decide))
    (live_rows_sub 1 1 (by decide)) (by decide +kernel) rfl
  have h_row8b := checked s row8b (CodeAt.sub codeAt_g_rows 4 32 (by decide))
    (live_rows_sub 4 32 (by decide)) (by decide +kernel) rfl
  have h_finish := checked s finish (CodeAt.sub codeAt_g_rows 36 25 (by decide))
    (live_rows_sub 36 25 (by decide)) (by decide +kernel) rfl
  rw [seed_eq s hpc hsp hx9 h] at h_enter
  refine ⟨finish.res.toState s, _, _, by decide, by decide,
    ((((((((((((((((((h_enter.trans h_initRows).trans h_row1a).trans h_row1b).trans h_row2a).trans h_row2b).trans h_row3a).trans h_row3b).trans h_row4a).trans h_row4b).trans h_row5a).trans h_row5b).trans h_row6a).trans h_row6b).trans h_row7a).trans h_row7b).trans h_row8a).trans h_row8b).trans h_finish),
    rfl, rfl, rfl, ?_, ?_⟩
  · intro k hk
    change k < 80 at hk
    have hv : ¬ (BitVec.ofNat 64 (0xfffd80 + 8 * k)).toNat < 0xfffd80 := by
      rw [bv_ofNat_toNat_of_lt (by omega)]; omega
    rw [show (0xfffd80#64 + BitVec.ofNat 64 (8 * k) : Word) = BitVec.ofNat 64 (0xfffd80 + 8 * k) from bv_ofNat_add 0xfffd80 (8 * k)]
    exact (mem_fixed _ fixed_end s startMem _ (.inr (h k hk))).trans
      ((if_neg hv).trans (rows_eq k hk))
  · intro a ha
    exact (mem_fixed _ fixed_end s s a (.inl ha)).trans (if_pos ha)

theorem guest_init (sk : SecretKey) :
    let s := natKgInit sk
    s.pc = 0x1000#64 ∧ s.getReg .x2 = 0xfffff0#64 ∧ s.getReg .x9 = 0#64 ∧
      SkSeedInMem s (skSeedOf sk) ∧ TableRegion s ∧
      (∀ a, 0x1000 ≤ a → a < 0xdd3000 → a % 8 = 0 → s.getMem (BitVec.ofNat 64 a) = 0#64) := by
  have hfold : natKgInit sk =
      ((RodInit.dataSt 0xfffff0 kgData).writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).setReg .x2 0xfffff0#64 := by
    simp only [natKgInit, dataBase_kgGuest, RodInit.dataSt]; rfl
  rw [hfold]
  set d := RodInit.dataSt 0xfffff0 kgData with hd
  have m : ∀ a, ((d.writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).setReg .x2 0xfffff0#64).getMem a =
    (d.writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).getMem a := fun _ => rfl
  have hr9 : ((d.writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).setReg .x2 0xfffff0#64).getReg .x9 = 0#64 := by
    have hwb : ∀ (s : MachineState) (b : Word) (bs : List Byte), (s.writeBytesAsWords b bs).getReg .x9 = s.getReg .x9 := by
      intro s b bs
      induction bs using WellFounded.induction (measure List.length).wf generalizing s b with
      | h bs ih =>
        cases bs with
        | nil => rw [MachineState.writeBytesAsWords]
        | cons b' bs' =>
          rw [MachineState.writeBytesAsWords]
          exact ih _ (by show ((b' :: bs').drop 8).length < (b' :: bs').length; simp) _ _
    rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide), hwb]; exact hwb _ _ _
  refine ⟨by simp only [hd, MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]; rfl,
    MachineState.getReg_setReg_eq (by decide), hr9,
    ⟨(m _).trans ((RodInit.load_bytes _ 0 sk rfl (by decide) 2 (by decide)).trans (RodInit.seed_lo sk)),
     (m _).trans ((RodInit.load_bytes _ 0 sk rfl (by decide) 3 (by decide)).trans (RodInit.seed_hi sk))⟩, ?_, ?_⟩
  · intro k hk
    have hl : (BitVec.ofNat 64 (0xfffd80 + 8 * k)).toNat = 0xfffd80 + 8 * k :=
      bv_ofNat_toNat_of_lt (by omega)
    exact (m _).trans (RodInit.load_ne _ 0 32 _ _ (RodInit.len_bytes sk) (by decide)
      (.inr (by rw [hl]; omega)))
  · intro a h1 h2 _
    have hto : (BitVec.ofNat 64 a).toNat = a := bv_ofNat_toNat_of_lt (by omega)
    rw [m, RodInit.load_ne _ 0 32 _ _ (RodInit.len_bytes sk) (by decide) (.inr (by rw [hto]; omega))]
    exact RodInit.load_ne initialMachine 0xfffff0 16 kgData (BitVec.ofNat 64 a) kg_len (by decide) (.inl (by rw [hto]; omega))

theorem guest_start (sk : SecretKey) :
    ∃ u k cyc, k ≤ 350 ∧ cyc ≤ 400 ∧ PSteps kgGuestImage LivePC (natKgInit sk) k cyc u ∧
      u.pc = 0x1004#64 ∧ u.getReg .x2 = 0xfffd80#64 ∧ u.getReg .x3 = 0x1000#64 ∧
      SkSeedInMem u (skSeedOf sk) ∧ MsTabAt u 0xfffd80#64 3 ∧
      (∀ a, 0x1000 ≤ a → a < 0xdd3000 → a % 8 = 0 → u.getMem (BitVec.ofNat 64 a) = 0#64) := by
  obtain ⟨h1, h2, h9, h3, h4, h6⟩ := guest_init sk
  obtain ⟨u, k, cyc, hk, hcyc, hst, hpc, hsp, hgp, ro, m⟩ := kg_rodec _ h1 h2 h9 h4
  refine ⟨u, k, cyc, hk, hcyc, hst, hpc, hsp, hgp,
    ⟨(m _ (by decide)).trans h3.1, (m _ (by decide)).trans h3.2⟩, ro, fun a ha1 ha2 ha8 => ?_⟩
  exact (m _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (h6 a ha1 ha2 ha8)

end KgDecG

/-! ## Section 3b: `LiveSimRun`, `mulmod`, `KG_poly_at`, `KG_coefs` -/

/-- `SafeSimRun`-like inductive predicate carrying `LivePC` on every step and hash call.
Yields BOTH `SimRun` (functional correctness) AND `SafeExec` (memory safety + `LivePC`)! -/
inductive LiveSimRun (image : Image) : MachineState → {α : Type} → OracleComp HashSpec α →
    Nat → (MachineState → α → ExecCost → Prop) → Prop where
  | of_steps_val {s t : MachineState} {k cyc : Nat} {α : Type}
      (val : α) (h : PSteps image LivePC s k cyc t) :
      LiveSimRun image s (pure val) k (fun t' a c => t' = t ∧ a = val ∧ c = ⟨k, cyc, 0, 0⟩)
  | of_hash {s : MachineState} {q : Query}
      (hlive : LivePC s.pc) (hf : fetch image s = some (.base .ECALL)) (ht0 : s.getReg .x5 = 0#64)
      (hv : hashArgumentsValid s = true) (hsafe : SafeHash s) (hq : hashInput s = q) :
      LiveSimRun image s (hQuery q) 1
        (fun t a c => t = writeHash s a ∧ c = ⟨1, ORACLE_QUERY_RISCV_CYCLES * q.blocks, q.blocks, 1⟩)
  | bind_var {s : MachineState} {α β : Type}
      {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
      {m₁ M : Nat} {m₂ : MachineState → α → ExecCost → Nat}
      {P₁ : MachineState → α → ExecCost → Prop}
      {P₂ : MachineState → α → ExecCost → MachineState → β → ExecCost → Prop}
      (h₁ : LiveSimRun image s ideal₁ m₁ P₁) (hm : m₁ ≤ M)
      (hbound : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ → c₁.steps + m₂ t a c₁ ≤ M)
      (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ →
        LiveSimRun image t (ideal₂ a) (m₂ t a c₁) (P₂ t a c₁)) :
      LiveSimRun image s (ideal₁ >>= ideal₂) M
        (fun u b c => ∃ t a c₁ c₂, P₁ t a c₁ ∧ c₁.steps ≤ m₁ ∧
          P₂ t a c₁ u b c₂ ∧ c₂.steps ≤ m₂ t a c₁ ∧ c = c₁.add c₂)
  | conseq {s : MachineState} {α : Type}
      {ideal : OracleComp HashSpec α} {m₁ m₂ : Nat}
      {P₁ P₂ : MachineState → α → ExecCost → Prop}
      (h : LiveSimRun image s ideal m₁ P₁) (hm : m₁ ≤ m₂)
      (himp : ∀ t a c, P₁ t a c → c.steps ≤ m₁ → P₂ t a c) :
      LiveSimRun image s ideal m₂ P₂

theorem LiveSimRun.toSafeSimRun0 {image : Image} {s : MachineState} {α : Type}
    {ideal : OracleComp HashSpec α} {m : Nat} {P : MachineState → α → ExecCost → Prop}
    (h : LiveSimRun image s ideal m P) : SafeSimRun0 image s ideal m P := by
  induction h with
  | of_steps_val val hst => exact .of_steps_val val hst.toSafe
  | of_hash _ hf ht0 hv hsafe hq => exact .of_hash hf ht0 hv hsafe hq
  | bind_var _ hm hbound _ ih₁ ih₂ => exact .bind_var ih₁ hm hbound ih₂
  | conseq _ hm himp ih => exact .conseq ih hm himp

theorem LiveSimRun.withOut {image : Image} {s : MachineState} {α : Type}
    {ideal : OracleComp HashSpec α} {m : Nat} {P : MachineState → α → ExecCost → Prop}
    (h : LiveSimRun image s ideal m P) :
    LiveSimRun image s ideal m (fun t a c => P t a c ∧ Out ideal a) := by
  induction h with
  | of_steps_val val hst =>
    exact (LiveSimRun.of_steps_val val hst).conseq le_rfl fun _ _ _ ⟨ht, ha, hc⟩ _ =>
      ⟨⟨ht, ha, hc⟩, ha ▸ fun _ hQ => hQ⟩
  | of_hash hlive hf ht0 hv hsafe hq =>
    exact (LiveSimRun.of_hash hlive hf ht0 hv hsafe hq).conseq le_rfl fun _ a _ hp _ =>
      ⟨hp, fun _ hQ => hQ a⟩
  | @bind_var _ _ _ _ ideal₂ _ _ _ _ _ _ hm hbound _ ih₁ ih₂ =>
    exact (LiveSimRun.bind_var ih₁ hm (fun t a c₁ hp hst => hbound t a c₁ hp.1 hst)
      (fun t a c₁ hp hst => ih₂ t a c₁ hp.1 hst)).conseq le_rfl
      fun u b c ⟨t, a, c₁, c₂, ⟨hp₁, ho₁⟩, hst₁, ⟨hp₂, ho₂⟩, hst₂, hc⟩ _ =>
        ⟨⟨t, a, c₁, c₂, hp₁, hst₁, hp₂, hst₂, hc⟩,
          fun Q hQ => ho₂ Q (ho₁ (fun a' => PathInv Q (ideal₂ a')) (PathInv.bind_split hQ))⟩
  | conseq _ hm himp ih =>
    exact ih.conseq hm fun t a c ⟨hp, ho⟩ hst => ⟨himp t a c hp hst, ho⟩

theorem LiveSimRun.inv {image : Image} {s : MachineState} {α : Type}
    {ideal : OracleComp HashSpec α} {m : Nat} {P : MachineState → α → ExecCost → Prop}
    {Q : α → Prop} (h : LiveSimRun image s ideal m P) (hQ : PathInv Q ideal) :
    LiveSimRun image s ideal m (fun t a c => P t a c ∧ Q a) :=
  h.withOut.conseq le_rfl fun _ _ _ ⟨hp, ho⟩ _ => ⟨hp, ho Q hQ⟩

theorem LiveSimRun.of_pure {image : Image} {s : MachineState} {α : Type} {val : α}
    {P : MachineState → α → ExecCost → Prop} (hp : P s val ⟨0, 0, 0, 0⟩) :
    LiveSimRun image s (pure val) 0 P :=
  (LiveSimRun.of_steps_val val (PSteps.refl s)).conseq le_rfl fun _ _ _ ⟨ht, ha, hc⟩ _ =>
    ht ▸ ha ▸ hc ▸ hp

theorem LiveSimRun.toSimRun {image : Image} {s : MachineState} {α : Type}
    {ideal : OracleComp HashSpec α} {m : Nat} {P : MachineState → α → ExecCost → Prop}
    (h : LiveSimRun image s ideal m P) : SimRun image s ideal m P :=
  h.withOut.toSafeSimRun0.toSimRun0

theorem LiveSimRun.safeExec {image : Image} {s : MachineState} {α : Type}
    {ideal : OracleComp HashSpec α} {m : Nat} {P : MachineState → α → ExecCost → Prop}
    (h : LiveSimRun image s ideal m P) :
    ∀ fuel, (∀ t a c, P t a c → c.steps ≤ m → SafeExec image (fuel - c.steps) t) →
      SafeExec image fuel s := by
  induction h with
  | @of_steps_val s t k cyc _ val hst =>
    intro fuel hcont
    exact SafeExec.of_psteps hst (hcont t val ⟨k, cyc, 0, 0⟩ ⟨rfl, rfl, rfl⟩ le_rfl)
  | @of_hash s q hlive hf ht0 hv hsafe hq =>
    intro fuel hcont
    exact SafeExec.of_hash hlive hf ht0 hv hsafe (fun a => hcont (writeHash s a) a _ ⟨rfl, rfl⟩ le_rfl)
  | @bind_var s _ _ _ _ m₁ M m₂ P₁ P₂ _ _ hbound _ ih₁ ih₂ =>
    intro fuel hcont
    apply ih₁ fuel
    intro t a c₁ hp₁ hst₁
    apply ih₂ t a c₁ hp₁ hst₁ (fuel - c₁.steps)
    intro u b c₂ hp₂ hst₂
    have hsub : fuel - c₁.steps - c₂.steps = fuel - (c₁.add c₂).steps := by simp [ExecCost.add]; omega
    rw [hsub]
    exact hcont u b (c₁.add c₂) ⟨t, a, c₁, c₂, hp₁, hst₁, hp₂, hst₂, rfl⟩
      (by simp only [ExecCost.add]; exact Nat.le_trans (Nat.add_le_add_left hst₂ _) (hbound t a c₁ hp₁ hst₁))
  | @conseq s _ _ m₁ m₂ P₁ P₂ _ hm himp ih =>
    intro fuel hcont
    exact ih fuel (fun t a c hp hst => hcont t a c (himp t a c hp hst) (Nat.le_trans hst hm))

theorem LiveSimRun.bind_flat {image : Image} {s : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ m₂ : Nat} {P₁ : MachineState → α → ExecCost → Prop} {Q : MachineState → β → ExecCost → Prop}
    (h₁ : LiveSimRun image s ideal₁ m₁ P₁)
    (h₂ : ∀ t a c₁, P₁ t a c₁ → c₁.steps ≤ m₁ → LiveSimRun image t (ideal₂ a) m₂ (fun u b c₂ => Q u b (c₁.add c₂))) :
    LiveSimRun image s (ideal₁ >>= ideal₂) (m₁ + m₂) Q :=
  (LiveSimRun.bind_var h₁ (Nat.le_add_right m₁ m₂) (fun _ _ _ _ hs => Nat.add_le_add_right hs m₂) h₂).conseq
    le_rfl (fun _ _ _ ⟨_, _, _, _, _, _, hq, _, hc⟩ _ => hc ▸ hq)

theorem LiveSimRun.steps_then {image : Image} {s t : MachineState} {k cyc : Nat}
    {α : Type} {ideal : OracleComp HashSpec α} {m : Nat} {P : MachineState → α → ExecCost → Prop}
    (hs : PSteps image LivePC s k cyc t) (hr : LiveSimRun image t ideal m P) :
    LiveSimRun image s ideal (k + m)
      (fun u a c => ∃ c', P u a c' ∧ c'.steps ≤ m ∧ c = (ExecCost.mk k cyc 0 0).add c') := by
  have hb := LiveSimRun.bind_var (LiveSimRun.of_steps_val () hs) (Nat.le_add_right k m)
    (fun _ _ _ ⟨_, _, hc⟩ _ => by rw [hc])
    (fun t' _ _ ⟨ht, _, _⟩ _ => ht ▸ hr)
  rw [pure_bind] at hb
  exact hb.conseq le_rfl fun u a c ⟨_, _, c₁, c₂, ⟨_, _, hc₁⟩, _, hp₂, hst₂, hc⟩ _ => ⟨c₂, hp₂, hst₂, hc₁ ▸ hc⟩

theorem LiveSimRun.steps_run {image : Image} {s t : MachineState} {k cyc m M : Nat}
    {α : Type} {ideal : OracleComp HashSpec α} {P : MachineState → α → ExecCost → Prop}
    (hs : PSteps image LivePC s k cyc t) (hr : LiveSimRun image t ideal m (fun u a c => P u a ((ExecCost.mk k cyc 0 0).add c)))
    (hM : k + m ≤ M) : LiveSimRun image s ideal M P :=
  (LiveSimRun.steps_then hs hr).conseq hM fun _ _ _ ⟨_, hp, _, hc⟩ _ => hc ▸ hp

theorem LiveSimRun.then_steps_var {image : Image} {s : MachineState}
    {α : Type} {ideal : OracleComp HashSpec α} {m M : Nat}
    {P Q : MachineState → α → ExecCost → Prop}
    (hr : LiveSimRun image s ideal m P)
    (hs : ∀ t a c, P t a c → c.steps ≤ m →
      ∃ k cyc u, k ≤ M ∧ PSteps image LivePC t k cyc u ∧ Q u a (c.add ⟨k, cyc, 0, 0⟩)) :
    LiveSimRun image s ideal (m + M) Q := by
  have hb := LiveSimRun.bind_var hr (Nat.le_add_right m M)
    (fun _ _ _ _ hst => Nat.add_le_add_right hst M)
    (fun t a c₁ hp hst => by
      obtain ⟨k, cyc, u, hk, hsteps, hq⟩ := hs t a c₁ hp hst
      exact (LiveSimRun.of_steps_val a hsteps).conseq hk
        (fun u' a' c₂ ⟨hu', ha', hc₂⟩ _ => ha' ▸ hu' ▸ hc₂ ▸ hq))
  rw [bind_pure] at hb
  exact hb.conseq le_rfl fun _ _ _ ⟨_, _, _, _, _, _, hq, _, hc⟩ _ => hc ▸ hq

theorem LiveSimRun.map {image : Image} {s : MachineState} {α β : Type}
    {ideal : OracleComp HashSpec α} {m : Nat} {P : MachineState → α → ExecCost → Prop}
    (hr : LiveSimRun image s ideal m P) (f : α → β) :
    LiveSimRun image s (f <$> ideal) m (fun t b c => ∃ a, P t a c ∧ b = f a) := by
  rw [map_eq_bind_pure_comp]
  have hb := LiveSimRun.bind_var hr le_rfl (fun _ _ _ _ hst => by omega)
    (fun t a _ _ _ => LiveSimRun.of_steps_val (f a) (PSteps.refl t))
  exact hb.conseq le_rfl fun _ _ _ ⟨_, a, _, _, hp, _, ⟨hu, hb', hc₂⟩, _, hc⟩ _ =>
    ⟨a, hu ▸ (by simpa [ExecCost.add, hc₂] using hc) ▸ hp, hb'⟩

theorem seqM_run_live {image : Image} {α : Type} {f : Nat → OracleComp HashSpec α}
    {I : Nat → List α → MachineState → Prop} {n m K B : Nat}
    (hstep : ∀ i xs s, i < n → I i xs s →
      LiveSimRun image s (f i) m fun t x c => I (i + 1) (xs ++ [x]) t ∧ Cost c K B) :
    ∀ k j xs s, j + k = n → I j xs s →
      LiveSimRun image s (seqM f k j) (k * m) fun t ys c =>
        I n (xs ++ ys) t ∧ Cost c (k * K) (k * B) := by
  intro k
  induction k with
  | zero =>
    intro j xs s hj hI
    obtain rfl : j = n := by omega
    refine (LiveSimRun.of_steps_val [] (PSteps.refl s)).conseq (by omega) ?_
    rintro t ys c ⟨rfl, rfl, rfl⟩ _
    exact ⟨by simpa using hI, by simp [Cost]⟩
  | succ k ih =>
    intro j xs s hj hI
    have h1 := hstep j xs s (by omega) hI
    have h2 : LiveSimRun image s (f j >>= fun x => (x :: ·) <$> seqM f k (j + 1)) (m + k * m) fun t ys c =>
        I n (xs ++ ys) t ∧ Cost c ((k + 1) * K) ((k + 1) * B) :=
      h1.bind_flat fun t x c1 ⟨hIt, hc1⟩ _ =>
        ((ih (j + 1) (xs ++ [x]) t (by omega) hIt).map (x :: ·)).conseq le_rfl fun u zs c2 ⟨ys, ⟨hIu, hc2⟩, hzs⟩ _ => by
          subst hzs
          exact ⟨by simpa [List.append_assoc] using hIu,
            by simp only [Cost, ExecCost.add, ORACLE_QUERY_RISCV_CYCLES] at hc1 hc2 ⊢
               have := hc1.1; have := hc1.2; have := hc2.1; have := hc2.2
               constructor <;> nlinarith⟩
    have heq : seqM f (k + 1) j = (f j >>= fun x => (x :: ·) <$> seqM f k (j + 1)) := by
      rw [seqM]; simp only [map_eq_bind_pure_comp]; rfl
    rw [heq]
    exact h2.conseq (by ring_nf; omega) fun _ _ _ h _ => h

theorem Steps.det {img : Image} {s t₁ t₂ : MachineState} {k c₁ c₂ : Nat}
    (h₁ : Steps img s k c₁ t₁) (h₂ : Steps img s k c₂ t₂) : t₁ = t₂ ∧ c₁ = c₂ := by
  induction h₁ generalizing t₂ c₂ with
  | refl => cases h₂; exact ⟨rfl, rfl⟩
  | step hf₁ hs₁ _ ih =>
    cases h₂ with
    | step hf₂ hs₂ h₂' =>
      rw [hf₁] at hf₂; cases hf₂
      rw [hs₁] at hs₂; cases hs₂
      obtain ⟨rfl, rfl⟩ := ih h₂'; exact ⟨rfl, rfl⟩

theorem call_step_live {p tgt : Word} (hc : CallAt kgGuestImage p tgt) (hlive : LivePC p)
    (s : MachineState) (hpc : s.pc = p) :
    ∃ t, PSteps kgGuestImage LivePC s 1 1 t ∧ t.pc = tgt ∧
      t.getReg .x1 &&& ~~~1#64 = p + 4#64 ∧ RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨w, off, hw, hd, ht⟩ := hc
  have hf : fetch kgGuestImage s = some (.base (.JAL .x1 off)) := by
    rw [CodeAt.fetch_at hw 0 w rfl s (hpc.trans (BitVec.add_zero p).symm), hd]
  refine ⟨_, PSteps.of_jal hf (hpc ▸ hlive), by change s.pc + signExtend21 off = tgt; rw [hpc]; exact ht,
    by rw [jal_getReg_x1, hpc]; exact bv_ret_align hw 1,
    fun r hr => jal_getReg_ne s _ _ (by simpa using hr), jal_getMem s _ _⟩

/-! ### `mulmod` (`PSteps` + pre-built `mmCall` math via `Steps.det`) -/

private def mmAG : List (BitVec 32) := mulmodC.take 16
private def mmBG : List (BitVec 32) := (mulmodC.drop 16).take 7
private def mmCG : List (BitVec 32) := (mulmodC.drop 23).take 11
private def mmDG : List (BitVec 32) := (mulmodC.drop 34).take 15
shrincs_block mmSymAG := symRun {} mmAG 0x1000#64 30
shrincs_block mmSymBG := symRun {} mmBG 0x1000#64 30
shrincs_block mmSymCG := symRun {} mmCG 0x1000#64 30
shrincs_block mmSymDG := symRun {} mmDG 0x1000#64 30

private theorem live_mulmod_sub (off len : Nat) (h : off + len ≤ 50) :
    ∀ j < len, LivePC ((KG_PC_mulmod_g + BitVec.ofNat 64 (4 * off)) + BitVec.ofNat 64 (4 * j)) := by
  intro j hj
  have h1 := livePC_of_range 988 50 (by decide) (by decide +kernel) (off + j) (by omega)
  have heq : (KG_PC_mulmod_g + BitVec.ofNat 64 (4 * off)) + BitVec.ofNat 64 (4 * j) =
      BitVec.ofNat 64 (0x1000 + 4 * 988) + BitVec.ofNat 64 (4 * (off + j)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [KG_PC_mulmod_g, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [heq]; exact h1

private theorem mulmod_psteps_raw (s : MachineState) (hpc : s.pc = KG_PC_mulmod_g) :
    ∃ t, PSteps kgGuestImage LivePC s 50 74 t := by
  have s1 := symRun_psteps_reloc mmSymAG rfl (by simpa [mmAG] using CodeAt.sub codeAt_g_mulmod 0 16 (by decide))
    (fun j hj => by simpa [BitVec.add_zero] using live_mulmod_sub 0 16 (by decide) j (lt_of_lt_of_le hj (by decide))) s hpc trivial
  set t1 := mmSymAG.res.st.toState s (mmSymAG.res.pc.eval s + (KG_PC_mulmod_g - 0x1000#64))
  have p1 : t1.pc = KG_PC_mulmod_g + BitVec.ofNat 64 (4 * 16) := bv_reloc_eq KG_PC_mulmod_g _ _ (by simp [mmSymAG.res, E.eval])
  have s2 := symRun_psteps_reloc mmSymBG rfl (by simpa [mmBG] using CodeAt.sub codeAt_g_mulmod 16 7 (by decide))
    (fun j hj => live_mulmod_sub 16 7 (by decide) j (lt_of_lt_of_le hj (by decide))) t1 p1 trivial
  set t2 := mmSymBG.res.st.toState t1 (mmSymBG.res.pc.eval t1 + (KG_PC_mulmod_g + BitVec.ofNat 64 (4 * 16) - 0x1000#64))
  have p2 : t2.pc = KG_PC_mulmod_g + BitVec.ofNat 64 (4 * 23) := bv_reloc_off KG_PC_mulmod_g _ _ _ (by simp [mmSymBG.res, E.eval])
  have s3 := symRun_psteps_reloc mmSymCG rfl (by simpa [mmCG] using CodeAt.sub codeAt_g_mulmod 23 11 (by decide))
    (fun j hj => live_mulmod_sub 23 11 (by decide) j (lt_of_lt_of_le hj (by decide))) t2 p2 trivial
  set t3 := mmSymCG.res.st.toState t2 (mmSymCG.res.pc.eval t2 + (KG_PC_mulmod_g + BitVec.ofNat 64 (4 * 23) - 0x1000#64))
  have p3 : t3.pc = KG_PC_mulmod_g + BitVec.ofNat 64 (4 * 34) := bv_reloc_off KG_PC_mulmod_g _ _ _ (by simp [mmSymCG.res, E.eval])
  have s4 := symRun_psteps_reloc mmSymDG rfl (by simpa [mmDG] using CodeAt.sub codeAt_g_mulmod 34 15 (by decide))
    (fun j hj => live_mulmod_sub 34 15 (by decide) j (lt_of_lt_of_le hj (by decide))) t3 p3 trivial
  set t4 := mmSymDG.res.st.toState t3 (mmSymDG.res.pc.eval t3 + (KG_PC_mulmod_g + BitVec.ofNat 64 (4 * 34) - 0x1000#64))
  have p4 : t4.pc = KG_PC_mulmod_g + BitVec.ofNat 64 (4 * 49) := bv_reloc_off KG_PC_mulmod_g _ _ _ (by simp [mmSymDG.res, E.eval])
  have s5 := PSteps.of_ret (P := LivePC) codeAt_g_mulmod 49 rfl t4 p4 (by rw [p4]; exact livePC_at 1037 (by decide))
  exact ⟨_, (((s1.trans s2).trans s3).trans s4).trans s5⟩

theorem mmCall_live {s : MachineState} {off : BitVec 21}
    (hlive : LivePC s.pc)
    (hf : fetch kgGuestImage s = some (.base (.JAL .x1 off)))
    (htgt : s.pc + signExtend21 off = KG_PC_mulmod_g)
    (hal : (s.pc + 4#64) &&& ~~~1#64 = s.pc + 4#64) (acc x c : Nat)
    (hacc : acc < P_F) (hx : x ≤ 2 ^ 32) (hcP : c < P_F) (hcx : x = 2 ^ 32 → c < 2 ^ 32)
    (ha : NatRegs s .x10 .x11 .x12 acc) (h13 : s.getReg .x13 = BitVec.ofNat 64 x) (hcr : NatRegs s .x14 .x15 .x16 c) :
    ∃ t, PSteps kgGuestImage LivePC s 51 75 t ∧ t.pc = s.pc + 4#64 ∧
      RegsPreserved (.x1 :: mulmodClob) s t ∧ (∀ m, t.getMem m = s.getMem m) ∧
      NatRegs t .x10 .x11 .x12 ((acc * x + c) % P_F) ∧ t.getReg .x17 = BitVec.ofNat 64 ((acc * x + c) / P_F) := by
  obtain ⟨t, st_s, hp, hr, hm, hv1, hv2⟩ :=
    FieldRun.mmCall codeAt_g_mulmod hf htgt hal acc x c hacc hx hcP hcx ha h13 hcr
  have s0 := PSteps.of_jal hf hlive
  obtain ⟨t', st_m⟩ := mulmod_psteps_raw ((s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) htgt
  have st_p : PSteps kgGuestImage LivePC s 51 75 t' := (s0.trans st_m).of_eq rfl rfl
  have hdet := (Steps.det st_p.toSteps st_s).1
  subst hdet
  exact ⟨t', st_p, hp, hr, hm, hv1, hv2⟩

/-! ### Shared 16-byte `ra`-only frame + `KG_poly_at_g` + `KG_coefs_g` -/

abbrev KG_COEF_A_G : BitVec 64 := 0x4200#64

private theorem getD_snoc {α : Type} (xs : List α) (a d : α) (j : Nat) (hj : j ≤ xs.length) :
    (xs ++ [a]).getD j d = if j < xs.length then xs.getD j d else a := by
  by_cases h : j < xs.length
  · rw [if_pos h, List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ h, List.getElem_append_left h]
  · obtain rfl : j = xs.length := by omega
    rw [if_neg h, List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]; simp

private def save1C_g : List (BitVec 32) := [0xff010113#32, 0x00113023#32]
private def rest1C_g : List (BitVec 32) := [0x00013083#32, 0x01010113#32]
shrincs_block rest1Sym_g := symRun {} rest1C_g 0x1000#64 10

private theorem psteps_addi {s : MachineState} {rd rs1 : Reg} {imm : BitVec 12}
    (hlive : LivePC s.pc) (hf : fetch kgGuestImage s = some (.base (.ADDI rd rs1 imm))) :
    PSteps kgGuestImage LivePC s 1 1 ((s.setReg rd (s.getReg rs1 + signExtend12 imm)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.ADDI rd rs1 imm)) =
      some ((s.setReg rd (s.getReg rs1 + signExtend12 imm)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  exact PSteps.step hf hs trivial hlive (PSteps.refl _)

private theorem psteps_sd {s : MachineState} {rs1 rs2 : Reg} {off : BitVec 12}
    (hlive : LivePC s.pc) (hf : fetch kgGuestImage s = some (.base (.SD rs1 rs2 off)))
    (hv : safeAccessValid (s.getReg rs1 + signExtend12 off) 8 = true) :
    PSteps kgGuestImage LivePC s 1 1 ((s.setMem (s.getReg rs1 + signExtend12 off) (s.getReg rs2)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.SD rs1 rs2 off)) =
      some ((s.setMem (s.getReg rs1 + signExtend12 off) (s.getReg rs2)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, safeAccessValid_accessValid hv, execInstrBr]
  exact PSteps.step hf hs (by simpa [SafeInstr, memAccess] using safeAccessValid_safeWord hv) hlive (PSteps.refl _)

private theorem psteps_getReg_setMem (s : MachineState) (a v : Word) (r : Reg) :
    (s.setMem a v).getReg r = s.getReg r := by cases r <;> rfl

private theorem save1_live {p : Word} (hc : CodeAt kgGuestImage p save1C_g)
    (hP0 : LivePC p) (hP1 : LivePC (p + 4#64))
    (s : MachineState) (hpc : s.pc = p)
    (F : Nat) (hF8 : F % 8 = 0) (hFlo : 0xfe0000 ≤ F) (hFhi : F + 16 ≤ MEMORY_BYTES)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (F + 16)) :
    ∃ t, PSteps kgGuestImage LivePC s 2 2 t ∧ t.pc = p + 8#64 ∧ RegsPreserved [.x2] s t ∧
      t.getReg .x2 = BitVec.ofNat 64 F ∧ t.getMem (BitVec.ofNat 64 F) = s.getReg .x1 ∧
      MemEqOutside [(F, F + 16)] s t := by
  have hmb : MEMORY_BYTES = 16777216 := rfl
  have hse : (signExtend12 0xff0#12).toNat = 2 ^ 64 - 16 := by decide
  have hsub : s.getReg .x2 + signExtend12 0xff0#12 = BitVec.ofNat 64 F := by
    rw [hsp]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hse, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hf0 : fetch kgGuestImage s = some (.base (.ADDI .x2 .x2 0xff0#12)) := by
    rw [CodeAt.fetch_at hc 0 0xff010113#32 rfl s (hpc.trans (BitVec.add_zero p).symm)]; rfl
  have st0 := psteps_addi (hpc ▸ hP0) hf0
  set u := (s.setReg .x2 (s.getReg .x2 + signExtend12 0xff0#12)).setPC (s.pc + 4#64) with hu
  have upc : u.pc = p + BitVec.ofNat 64 (4 * 1) := by change s.pc + 4#64 = _; rw [hpc]
  have u2 : u.getReg .x2 = BitVec.ofNat 64 F := by
    rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hsub]
  have u1 : u.getReg .x1 = s.getReg .x1 := by
    rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
  have hf1 : fetch kgGuestImage u = some (.base (.SD .x2 .x1 0#12)) := by
    rw [CodeAt.fetch_at hc 1 0x00113023#32 rfl u upc]; rfl
  have haddr : u.getReg .x2 + signExtend12 0#12 = BitVec.ofNat 64 F := by
    rw [u2, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hv : safeAccessValid (u.getReg .x2 + signExtend12 0#12) 8 = true := by
    rw [haddr]; apply safeAccessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega)]; omega
    · rw [bv_ofNat_toNat_of_lt (by omega)]; omega
    · right; rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_HI; omega
  have st1 := psteps_sd (upc.symm ▸ hP1) hf1 hv
  set t := (u.setMem (u.getReg .x2 + signExtend12 0#12) (u.getReg .x1)).setPC (u.pc + 4#64) with ht
  refine ⟨t, st0.trans st1, ?_, ?_, ?_, ?_, ?_⟩
  · change u.pc + 4#64 = _; rw [upc, BitVec.add_assoc]; rfl
  · intro r hr
    have hne : r ≠ .x2 := fun h => hr (by simp [h])
    rw [ht, MachineState.getReg_setPC, psteps_getReg_setMem, hu, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hne)]
  · rw [ht, MachineState.getReg_setPC, psteps_getReg_setMem, u2]
  · rw [ht, MachineState.getMem_setPC, haddr, MachineState.getMem_setMem_eq, u1]
  · intro a ha
    have ha' := ha _ (List.mem_singleton.mpr rfl); dsimp only at ha'
    have hne : a ≠ BitVec.ofNat 64 F := by
      rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at ha'; omega
    rw [ht, MachineState.getMem_setPC, haddr, MachineState.getMem_setMem_ne hne, hu,
      MachineState.getMem_setPC, MachineState.getMem_setReg]

private theorem live_poly_sub (off len : Nat) (h : off + len ≤ 17) :
    ∀ j < len, LivePC ((KG_PC_poly_at_g + BitVec.ofNat 64 (4 * off)) + BitVec.ofNat 64 (4 * j)) := by
  intro j hj
  have h1 := livePC_of_range 971 17 (by decide) (by decide +kernel) (off + j) (by omega)
  have heq : (KG_PC_poly_at_g + BitVec.ofNat 64 (4 * off)) + BitVec.ofNat 64 (4 * j) =
      BitVec.ofNat 64 (0x1000 + 4 * 971) + BitVec.ofNat 64 (4 * (off + j)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [KG_PC_poly_at_g, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [heq]; exact h1

private theorem rest1_poly_live (s : MachineState) (hpc : s.pc = KG_PC_poly_at_g + BitVec.ofNat 64 (4 * 14))
    (F : Nat) (hF8 : F % 8 = 0) (hFlo : 0xfe0000 ≤ F) (hFhi : F + 16 ≤ MEMORY_BYTES)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 F) :
    ∃ t, PSteps kgGuestImage LivePC s 3 3 t ∧ t.pc = s.getMem (BitVec.ofNat 64 F) &&& ~~~1#64 ∧
      RegsPreserved [.x1, .x2] s t ∧ t.getReg .x1 = s.getMem (BitVec.ofNat 64 F) ∧
      t.getReg .x2 = BitVec.ofNat 64 (F + 16) ∧ ∀ a, t.getMem a = s.getMem a := by
  have hMB : MEMORY_BYTES < 2 ^ 63 := by unfold MEMORY_BYTES; omega
  have hc2 : CodeAt kgGuestImage (KG_PC_poly_at_g + BitVec.ofNat 64 (4 * 14)) rest1C_g := by
    have h := CodeAt.sub codeAt_g_poly_at 14 2 (by decide)
    have heq : (CODE_KG_poly_at_g.drop 14).take 2 = rest1C_g := by decide +kernel
    rwa [heq] at h
  have s1 := symRun_psteps_reloc rest1Sym_g rfl hc2 (by simpa [rest1C_g] using live_poly_sub 14 2 (by decide)) s hpc (by
    simp only [Result.obligsSafe, rest1Sym_g.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hsp, BitVec.add_zero]
    apply safeAccessValid_of_nat; (rw [bv_ofNat_toNat_of_lt (by omega)]; omega); (rw [bv_ofNat_toNat_of_lt (by omega)]; omega); (right; rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_HI; omega))
  set u := rest1Sym_g.res.st.toState s (rest1Sym_g.res.pc.eval s + (KG_PC_poly_at_g + BitVec.ofNat 64 (4 * 14) - 0x1000#64)) with hu
  have upc : u.pc = KG_PC_poly_at_g + BitVec.ofNat 64 (4 * 16) := bv_reloc_off KG_PC_poly_at_g _ _ _ (by simp [rest1Sym_g.res, E.eval])
  have u1 : u.getReg .x1 = s.getMem (BitVec.ofNat 64 F) := by
    rw [hu, SymState.toState_getReg]; simp only [rest1Sym_g.res, RegFile.get, E.eval, hsp, BitVec.add_zero]
  have u2 : u.getReg .x2 = BitVec.ofNat 64 (F + 16) := by
    rw [hu, SymState.toState_getReg]; simp only [rest1Sym_g.res, RegFile.get, E.eval, BinOp.eval, hsp]; exact bv_ofNat_add F 16
  have ur : RegsPreserved [.x1, .x2] s u := SymState.regsPreserved rfl s _
  have um : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have s2 := PSteps.of_ret (P := LivePC) codeAt_g_poly_at 16 (by decide +kernel) u upc (by rw [upc]; exact livePC_at 987 (by decide))
  refine ⟨_, s1.trans s2, by change u.getReg .x1 &&& ~~~1#64 = _; rw [u1],
    fun r hr => (MachineState.getReg_setPC ..).trans (ur r hr),
    (MachineState.getReg_setPC ..).trans u1, (MachineState.getReg_setPC ..).trans u2,
    fun a => (MachineState.getMem_setPC ..).trans (um a)⟩

private def paInitG : List (BitVec 32) := (CODE_KG_poly_at_g.drop 2).take 6
private def paLoadG : List (BitVec 32) := (CODE_KG_poly_at_g.drop 8).take 3
private def paStepG : List (BitVec 32) := (CODE_KG_poly_at_g.drop 12).take 2
shrincs_block paSymInitG := symRun {} paInitG (KG_PC_poly_at_g + BitVec.ofNat 64 (4 * 2)) 20
shrincs_block paSymLoadG := symRun {} paLoadG (KG_PC_poly_at_g + BitVec.ofNat 64 (4 * 8)) 15
shrincs_block paSymStepG := symRun {} paStepG (KG_PC_poly_at_g + BitVec.ofNat 64 (4 * 12)) 15

private theorem pa_step_live (x acc c i : Nat) (hx : x < 2 ^ 32) (hi : i < 25)
    (hacc : acc < P_F) (hcP : c < P_F) (s : MachineState)
    (hpc : s.pc = KG_PC_poly_at_g + BitVec.ofNat 64 (4 * 8))
    (h8 : s.getReg .x8 = KG_COEF_A_G + BitVec.ofNat 64 (32 * i))
    (h9 : s.getReg .x9 = KG_COEF_A_G) (h13 : s.getReg .x13 = BitVec.ofNat 64 x)
    (hA : NatRegs s .x10 .x11 .x12 acc)
    (hn : NodeAt s (KG_COEF_A_G + BitVec.ofNat 64 (32 * i)) (BitVec.ofNat 129 c)) :
    ∃ t, PSteps kgGuestImage LivePC s 56 80 t ∧
      t.pc = KG_PC_poly_at_g + BitVec.ofNat 64 (4 * if i = 0 then 14 else 8) ∧
      RegsPreserved (.x8 :: callerClob) s t ∧ (∀ m, t.getMem m = s.getMem m) ∧
      (∀ j, i = j + 1 → t.getReg .x8 = KG_COEF_A_G + BitVec.ofNat 64 (32 * j)) ∧
      t.getReg .x13 = BitVec.ofNat 64 x ∧ NatRegs t .x10 .x11 .x12 ((acc * x + c) % P_F) := by
  have hMB : MEMORY_BYTES = 16777216 := rfl
  have hA8 : (KG_COEF_A_G + BitVec.ofNat 64 (32 * i)).toNat = 0x4200 + 32 * i :=
    FieldRun.add_nat (by change 0x4200 + 32 * i < 2 ^ 64; omega)
  rw [FieldRun.nodeAt_nat hcP] at hn
  have s1 := symRun_psteps_sound paSymLoadG (CodeAt.sub codeAt_g_poly_at 8 3 (by decide))
    (live_take (live_poly_sub 8 3 (by decide))) s hpc (by
      simp only [Result.obligsSafe, paSymLoadG.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h8]
      refine ⟨?_, ?_, ?_⟩ <;> (apply safeAccessValid_of_nat; (simp only [BitVec.toNat_add, hA8, BitVec.toNat_ofNat]; omega); (simp only [BitVec.toNat_add, hA8, BitVec.toNat_ofNat]; omega); (left; simp only [BitVec.toNat_add, hA8, BitVec.toNat_ofNat, VM_LO]; omega)))
  set t1 := paSymLoadG.res.toState s
  have r1 : RegsPreserved [.x14, .x15, .x16] s t1 := SymState.regsPreserved rfl s _
  have m1 : ∀ m, t1.getMem m = s.getMem m := SymState.memEq_of_nil rfl s _
  have v1 : NatRegs t1 .x14 .x15 .x16 c := by
    simp only [NatRegs, t1, Result.toState_getReg, paSymLoadG.res, RegFile.get, E.eval, BinOp.eval, h8, hn.1, hn.2.1, hn.2.2, and_self]
  have p1 : t1.pc = KG_PC_poly_at_g + BitVec.ofNat 64 (4 * 11) := rfl
  have hf : fetch kgGuestImage t1 = some (.base (.JAL .x1 (BitVec.ofInt 21 24))) := by
    rw [CodeAt.fetch_at codeAt_g_poly_at 11 0x018000ef#32 (by decide +kernel) t1 p1]; rfl
  obtain ⟨t2, s2, p2, r2, m2, v2, -⟩ := mmCall_live (p1.symm ▸ livePC_at 982 (by decide)) hf
    (by rw [p1]; decide) (by rw [p1]; decide) acc x c hacc hx.le hcP (fun h => absurd h (by omega))
    ⟨(r1 _ (by decide)).trans hA.1, (r1 _ (by decide)).trans hA.2.1, (r1 _ (by decide)).trans hA.2.2⟩
    ((r1 _ (by decide)).trans h13) v1
  have p2' : t2.pc = KG_PC_poly_at_g + BitVec.ofNat 64 (4 * 12) := p2.trans (by rw [p1]; decide)
  have s3 := symRun_psteps_sound paSymStepG (CodeAt.sub codeAt_g_poly_at 12 2 (by decide))
    (live_take (live_poly_sub 12 2 (by decide))) t2 p2' trivial
  have r12 : RegsPreserved callerClob s t2 := r1.trans r2 (by decide) (by decide)
  have e8 := (r12 .x8 (by decide)).trans h8
  have e9 := (r12 .x9 (by decide)).trans h9
  have eg : (KG_COEF_A_G + BitVec.ofNat 64 (32 * i) + 18446744073709551584#64).toNat = 0x4200 + 32 * i - 32 := by
    rw [BitVec.toNat_add, hA8, BitVec.toNat_ofNat]; omega
  refine ⟨_, ((s1.trans s2).trans s3).of_eq rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Result.toState_pc, paSymStepG.res, E.eval, BinOp.eval, CmpOp.eval, e8, e9, bv_uge_eq, eg, decide_eq_true_eq]
    rw [show (KG_COEF_A_G : Word).toNat = 0x4200 from rfl]
    by_cases h0 : i = 0
    · rw [if_pos h0, if_neg (by omega)]; decide
    · rw [if_neg h0, if_pos (by omega)]; decide
  · exact r12.trans (SymState.regsPreserved (clob := [.x8]) rfl t2 _) (by decide) (by decide)
  · intro m; dsimp only [Result.toState]; rw [SymState.memEq_of_nil rfl t2 _ m, m2, m1]
  · rintro j rfl
    simp only [Result.toState_getReg, paSymStepG.res, RegFile.get, E.eval, BinOp.eval, e8]
    apply BitVec.eq_of_toNat_eq
    rw [eg, FieldRun.add_nat (by rw [show KG_COEF_A_G.toNat = 0x4200 from rfl]; omega), show KG_COEF_A_G.toNat = 0x4200 from rfl]; omega
  · exact ((r2 .x13 (by decide)).trans (r1 .x13 (by decide))).trans h13
  · exact v2

private theorem pa_loop_live (x : Nat) (cs : List Nat) (hx : x < 2 ^ 32)
    (hlen : cs.length ≤ 25) (hlt : ∀ y ∈ cs, y < P_F) :
    ∀ i < cs.length, ∀ s : MachineState,
      s.pc = KG_PC_poly_at_g + BitVec.ofNat 64 (4 * 8) →
      s.getReg .x8 = KG_COEF_A_G + BitVec.ofNat 64 (32 * i) →
      s.getReg .x9 = KG_COEF_A_G → s.getReg .x13 = BitVec.ofNat 64 x →
      NatRegs s .x10 .x11 .x12 (polyAt x (cs.drop (i + 1))) →
      (∀ j < cs.length, NodeAt s (KG_COEF_A_G + BitVec.ofNat 64 (32 * j)) (BitVec.ofNat 129 (cs.getD j 0))) →
      ∃ t, PSteps kgGuestImage LivePC s (56 * (i + 1)) (80 * (i + 1)) t ∧
        t.pc = KG_PC_poly_at_g + BitVec.ofNat 64 (4 * 14) ∧
        RegsPreserved (.x8 :: callerClob) s t ∧ (∀ m, t.getMem m = s.getMem m) ∧
        NatRegs t .x10 .x11 .x12 (polyAt x cs) := by
  intro i
  induction i with
  | zero =>
    intro hi s hpc h8 h9 h13 hacc hmem
    obtain ⟨t, st, pt, rt, mt, -, -, vt⟩ := pa_step_live x _ _ 0 hx (by omega)
      (polyAt_lt x _) (hlt _ (FieldRun.getD_mem hi)) s hpc h8 h9 h13 hacc (hmem _ hi)
    rw [← FieldRun.polyAt_drop x cs 0 hi] at vt
    exact ⟨t, st, pt, rt, mt, vt⟩
  | succ i ih =>
    intro hi s hpc h8 h9 h13 hacc hmem
    obtain ⟨t, st, pt, rt, mt, e8, e13, vt⟩ := pa_step_live x _ _ (i + 1) hx (by omega)
      (polyAt_lt x _) (hlt _ (FieldRun.getD_mem hi)) s hpc h8 h9 h13 hacc (hmem _ hi)
    rw [← FieldRun.polyAt_drop x cs (i + 1) hi] at vt
    obtain ⟨u, su, pu, ru, mu, vu⟩ := ih (by omega) t pt (e8 i rfl) ((rt .x9 (by decide)).trans h9) e13 vt
      (fun j hj => by have h := hmem j hj; simpa only [NodeAt, mt] using h)
    exact ⟨u, (st.trans su).of_eq (by ring) (by ring), pu, rt.trans ru (fun _ h => h) (fun _ h => h),
      fun m => (mu m).trans (mt m), vu⟩

theorem kg_polyAt_live (s : MachineState) (hpc : s.pc = KG_PC_poly_at_g) (x : Nat) (cs : List Nat)
    (hx : x < 2 ^ 32) (hcs : CoefAt s KG_COEF_A_G cs) (hsp : StackMS s 16)
    (hsp_hi : 0xfe0010 ≤ (s.getReg .x2).toNat)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 x) (ha1 : s.getReg .x11 = KG_COEF_A_G) :
    ∃ t k cyc, k ≤ 1420 ∧ cyc ≤ 2020 ∧ PSteps kgGuestImage LivePC s k cyc t ∧
      NodeRegs t .x10 .x11 .x12 (BitVec.ofNat 129 (polyAt x cs)) ∧
      Ret s t (.x8 :: .x9 :: callerClob) [stk s 16] := by
  obtain ⟨hs8, hslo, hshi⟩ := hsp
  have hMB : MEMORY_BYTES = 0x1000000 := rfl
  have hpos := hcs.pos; have hlen := hcs.len
  obtain ⟨F, hFn⟩ : ∃ F, (s.getReg .x2).toNat = F + 16 := ⟨(s.getReg .x2).toNat - 16, by omega⟩
  have hspF : s.getReg .x2 = BitVec.ofNat 64 (F + 16) := by rw [← hFn, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hcSave : CodeAt kgGuestImage KG_PC_poly_at_g save1C_g := by
    have h := CodeAt.sub codeAt_g_poly_at 0 2 (by decide)
    have heq : (CODE_KG_poly_at_g.drop 0).take 2 = save1C_g := by decide +kernel
    rwa [BitVec.add_zero, heq] at h
  obtain ⟨t1, s1, p1, r1, e2, w1, m1⟩ := save1_live hcSave (livePC_at 971 (by decide)) (livePC_at 972 (by decide))
    s hpc F (by omega) (by omega) (by omega) hspF
  have hA : (KG_COEF_A_G : Word).toNat = 0x4200 := rfl
  have hk : ∀ k < 808, t1.getMem (KG_COEF_A_G + BitVec.ofNat 64 k) = s.getMem (KG_COEF_A_G + BitVec.ofNat 64 k) :=
    fun k hk => m1 _ fun r hr => by rw [List.mem_singleton.1 hr, FieldRun.add_nat (by omega), hA]; omega
  have ha0' : t1.getReg .x10 = BitVec.ofNat 64 x := (r1 .x10 (by decide)).trans ha0
  have ha1' : t1.getReg .x11 = KG_COEF_A_G := (r1 .x11 (by decide)).trans ha1
  have sInit := symRun_psteps_sound paSymInitG (CodeAt.sub codeAt_g_poly_at 2 6 (by decide))
    (live_take (live_poly_sub 2 6 (by decide))) t1 (p1.trans (by decide)) (by
      simp only [Result.obligsSafe, paSymInitG.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, ha1']; decide)
  set t1' := paSymInitG.res.toState t1
  have rInit : RegsPreserved [.x8, .x9, .x10, .x11, .x12, .x13] t1 t1' := SymState.regsPreserved rfl t1 _
  have mInit : ∀ m, t1'.getMem m = t1.getMem m := SymState.memEq_of_nil rfl t1 _
  have h8' : t1'.getReg .x8 = KG_COEF_A_G + BitVec.ofNat 64 (32 * (cs.length - 1)) := by
    change t1.getMem (t1.getReg .x11 + 800#64) = _
    rw [ha1', hk 800 (by omega), hcs.last]
  have hN : ∀ j < cs.length, NodeAt t1' (KG_COEF_A_G + BitVec.ofNat 64 (32 * j)) (BitVec.ofNat 129 (cs.getD j 0)) := by
    intro j hj
    obtain ⟨h0, h1, h2⟩ := hcs.mem j hj
    rw [BitVec.add_assoc, bv_ofNat_add] at h1 h2
    exact ⟨(mInit _).trans ((hk _ (by omega)).trans h0),
      by rw [BitVec.add_assoc, bv_ofNat_add]; exact (mInit _).trans ((hk _ (by omega)).trans h1),
      by rw [BitVec.add_assoc, bv_ofNat_add]; exact (mInit _).trans ((hk _ (by omega)).trans h2)⟩
  obtain ⟨t2, s2, p2, r2, m2, v2⟩ := pa_loop_live x cs hx hlen hcs.lt (cs.length - 1) (by omega)
    t1' rfl h8' ha1' ha0' (by rw [List.drop_eq_nil_of_le (by omega), polyAt]; exact ⟨rfl, rfl, rfl⟩) hN
  have e2_t2 : t2.getReg .x2 = BitVec.ofNat 64 F := (r2 .x2 (by decide)).trans ((rInit .x2 (by decide)).trans e2)
  obtain ⟨t3, s3, p3, r3, _, e2', m3⟩ := rest1_poly_live t2 p2 F (by omega) (by omega) (by omega) e2_t2
  refine ⟨t3, _, _, by simp [paSymInitG.res]; omega, by simp [paSymInitG.res]; omega, ((s1.trans sInit).trans s2).trans s3, ?_, ?_, ?_, ?_⟩
  · have n2 := FieldRun.nodeRegs_nat (polyAt_lt x cs) v2
    exact ⟨(r3 .x10 (by decide)).trans n2.1, (r3 .x11 (by decide)).trans n2.2.1, (r3 .x12 (by decide)).trans n2.2.2⟩
  · rw [p3, m2, mInit, w1]
  · intro r hr
    by_cases h2 : r = .x2
    · subst h2; exact e2'.trans hspF.symm
    · rw [r3 r (by revert hr h2; cases r <;> decide), r2 r (by revert hr; cases r <;> decide),
        rInit r (by revert hr; cases r <;> decide), r1 r (by revert h2; cases r <;> decide)]
  · intro a ha
    rw [m3, m2, mInit, m1 a (by simp only [List.forall_mem_singleton, stk, hFn] at ha ⊢; omega)]

/-! ### `KG_coefs_g` (55w @ `0x1b68`, 32-bit `lwu`/`sw` division loop + PRF-12, `LiveSimRun`) -/

private abbrev KCF_G (k : Nat) : Word := KG_PC_coefs_g + BitVec.ofNat 64 (4 * k)

private theorem live_coefs_sub (off len : Nat) (h : off + len ≤ 55) :
    ∀ j < len, LivePC ((KCF_G off) + BitVec.ofNat 64 (4 * j)) := by
  intro j hj
  have h1 := livePC_of_range 730 55 (by decide) (by decide +kernel) (off + j) (by omega)
  have heq : KCF_G off + BitVec.ofNat 64 (4 * j) =
      BitVec.ofNat 64 (0x1000 + 4 * 730) + BitVec.ofNat 64 (4 * (off + j)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [KCF_G, KG_PC_coefs_g, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [heq]; exact h1

private theorem psteps_lwu_x14 {s : MachineState}
    (hlive : LivePC s.pc) (hf : fetch kgGuestImage s = some (.base (.LWU .x14 .x21 0#12)))
    (hv : safeAccessValid (s.getReg .x21) 4 = true) :
    PSteps kgGuestImage LivePC s 1 1
      ((s.setReg .x14 ((s.getWord32 (s.getReg .x21)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
  have haddr : s.getReg .x21 + signExtend12 0#12 = s.getReg .x21 := by
    rw [show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hs : ordinaryStep s (.base (.LWU .x14 .x21 0#12)) =
      some ((s.setReg .x14 ((s.getWord32 (s.getReg .x21)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, haddr, safeAccessValid_accessValid hv, execInstrBr]
  exact PSteps.step hf hs (by simpa [SafeInstr, memAccess, haddr] using safeAccessValid_safeWord hv) hlive (PSteps.refl _)

private theorem psteps_sw_x17 {s : MachineState}
    (hlive : LivePC s.pc) (hf : fetch kgGuestImage s = some (.base (.SW .x21 .x17 0#12)))
    (hv : safeAccessValid (s.getReg .x21) 4 = true) :
    PSteps kgGuestImage LivePC s 1 1
      ((s.setWord32 (s.getReg .x21) ((s.getReg .x17).truncate 32)).setPC (s.pc + 4#64)) := by
  have haddr : s.getReg .x21 + signExtend12 0#12 = s.getReg .x21 := by
    rw [show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hs : ordinaryStep s (.base (.SW .x21 .x17 0#12)) =
      some ((s.setWord32 (s.getReg .x21) ((s.getReg .x17).truncate 32)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, haddr, safeAccessValid_accessValid hv, execInstrBr]
  exact PSteps.step hf hs (by simpa [SafeInstr, memAccess, haddr] using safeAccessValid_safeWord hv) hlive (PSteps.refl _)

private theorem alignToDword_lo_g (j : Nat) (hj : j < 52) :
    alignToDword (BitVec.ofNat 64 (0x4000 + 8 * j)) = BitVec.ofNat 64 (0x4000 + 8 * j) ∧
    (byteOffset (BitVec.ofNat 64 (0x4000 + 8 * j))) / 4 = 0 :=
  (by decide +kernel : ∀ j < 52,
    alignToDword (BitVec.ofNat 64 (0x4000 + 8 * j)) = BitVec.ofNat 64 (0x4000 + 8 * j) ∧
    (byteOffset (BitVec.ofNat 64 (0x4000 + 8 * j))) / 4 = 0) j hj

private theorem alignToDword_hi_g (j : Nat) (hj : j < 52) :
    alignToDword (BitVec.ofNat 64 (0x4000 + 8 * j + 4)) = BitVec.ofNat 64 (0x4000 + 8 * j) ∧
    (byteOffset (BitVec.ofNat 64 (0x4000 + 8 * j + 4))) / 4 = 1 :=
  (by decide +kernel : ∀ j < 52,
    alignToDword (BitVec.ofNat 64 (0x4000 + 8 * j + 4)) = BitVec.ofNat 64 (0x4000 + 8 * j) ∧
    (byteOffset (BitVec.ofNat 64 (0x4000 + 8 * j + 4))) / 4 = 1) j hj

private theorem getReg_setWord32_g (s : MachineState) (a : Word) (v : BitVec 32) (r : Reg) :
    (s.setWord32 a v).getReg r = s.getReg r := by cases r <;> rfl

private theorem lwu4_ofNat_g {w : Nat} (hw : w < 2 ^ 64) :
    (UnOp.ld .wu 4).eval (BitVec.ofNat 64 w) = BitVec.ofNat 64 (w / 2 ^ 32) := by
  unfold UnOp.eval LoadKind.fromWord extractWord32
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

private theorem mask32_tb_g : ∀ k < 64, Nat.testBit 4294967295 k = decide (k < 32) := by decide

private theorem lwu0_replace_hi_g {w q : Nat} :
    (UnOp.ld .wu 0).eval (replaceWord32 (BitVec.ofNat 64 w) 1 ((BitVec.ofNat 64 q).truncate 32)) =
      BitVec.ofNat 64 (w % 2 ^ 32) := by
  unfold UnOp.eval LoadKind.fromWord extractWord32 replaceWord32
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · rw [Nat.testBit_mod_two_pow]; simp [h32, hi]
  · rw [Nat.testBit_mod_two_pow]; simp [h32]

private theorem replace_lo_hi_g {w q1 q0 : Nat} (hq0 : q0 < 2 ^ 32) :
    replaceWord32 (replaceWord32 (BitVec.ofNat 64 w) 1 ((BitVec.ofNat 64 q1).truncate 32)) 0
      ((BitVec.ofNat 64 q0).truncate 32) = BitVec.ofNat 64 (q1 * 2 ^ 32 + q0) := by
  unfold replaceWord32
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.truncate, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, hi, decide_true,
    Bool.true_and, Nat.one_mul, Nat.zero_mul, Nat.sub_zero, Nat.not_lt_zero, decide_false, Bool.not_false]
  rw [mask32_tb_g i hi]
  by_cases h32 : i < 32
  · simp only [h32, decide_true, Bool.not_true, Bool.and_false, Bool.false_or, Bool.true_and]
    rw [Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt hq0, Nat.testBit_or, Nat.testBit_two_pow_mul]
    simp [show ¬ (32 ≤ i) by omega]
  · have hge : 32 ≤ i := by omega
    have hlt : i - 32 < 64 := by omega
    have hlt32 : i - 32 < 32 := by omega
    rw [mask32_tb_g (i - 32) hlt]
    simp only [h32, hlt32, hlt, decide_false, decide_true, Bool.false_and, Bool.or_false,
      Bool.not_false, Bool.and_true, Bool.not_true, Bool.and_false, Bool.false_or, Bool.true_and]
    rw [Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt hq0, Nat.testBit_or, Nat.testBit_two_pow_mul,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hq0 (Nat.pow_le_pow_right (by decide) hge))]
    simp [hge]

def kgCfClob_g : List Reg := [.x9, .x18, .x19, .x20, .x21] ++ callerClob
private def limbClobKg_g : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x14, .x17, .x21, .x28, .x29, .x30, .x31]
private def kgDigClob_g : List Reg := .x19 :: .x13 :: .x15 :: .x16 :: limbClobKg_g
private def KgPrfRegs_g (s : MachineState) : Prop :=
  s.getReg .x5 = 0#64 ∧ s.getReg .x7 = 0x10000000#64 ∧ s.getReg .x10 = 0x1000#64 ∧
  s.getReg .x11 = 64#64 ∧ s.getReg .x3 = 0x1000#64

shrincs_block kgCfHeadSym_g := symRun {} ((CODE_KG_coefs_g.drop 2).take 6) (KCF_G 2) 20
shrincs_block kgCfTailSym_g := symRun {} ((CODE_KG_coefs_g.drop 8).take 2) (KCF_G 8) 10
shrincs_block kgCfBodySym_g := symRun { noAlias := true } ((CODE_KG_coefs_g.drop 10).take 21) (KCF_G 10) 40
shrincs_block kgPrfP1Sym_g := symRun {} ((CODE_KG_coefs_g.drop 31).take 1) (KCF_G 31) 10
shrincs_block kgPrfP2Sym_g := symRun {} ((CODE_KG_coefs_g.drop 33).take 3) (KCF_G 33) 10
shrincs_block kgDivInitSym_g := symRun {} ((CODE_KG_coefs_g.drop 36).take 8) (KCF_G 36) 30
shrincs_block kgDivDecBrSym_g := symRun {} ((CODE_KG_coefs_g.drop 47).take 2) (KCF_G 47) 10
shrincs_block kgDivStoreSym_g := symRun {} ((CODE_KG_coefs_g.drop 49).take 5) (KCF_G 49) 30

private theorem cf_half_live (r c j hi : Nat) (hr : r < P_F) (hc32 : c < 2 ^ 32) (hj : j < 52) (hhi : hi < 2)
    (s : MachineState) (hpc : s.pc = KCF_G 44)
    (h21 : s.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j + 4 * hi))
    (h18 : s.getReg .x18 = 0x4000#64) (h13 : s.getReg .x13 = BitVec.ofNat 64 (2 ^ 32))
    (h15 : s.getReg .x15 = 0#64) (h16 : s.getReg .x16 = 0#64) (hA : NatRegs s .x10 .x11 .x12 r)
    (hval : (s.getWord32 (BitVec.ofNat 64 (0x4000 + 8 * j + 4 * hi))).zeroExtend 64 = BitVec.ofNat 64 c) :
    ∃ t, PSteps kgGuestImage LivePC s 55 79 t ∧
      t.pc = KCF_G (if j = 0 ∧ hi = 0 then 49 else 44) ∧
      RegsPreserved limbClobKg_g s t ∧
      t.getMem (BitVec.ofNat 64 (0x4000 + 8 * j)) =
        replaceWord32 (s.getMem (BitVec.ofNat 64 (0x4000 + 8 * j))) hi
          ((BitVec.ofNat 64 ((r * 2 ^ 32 + c) / P_F)).truncate 32) ∧
      (∀ m, m ≠ BitVec.ofNat 64 (0x4000 + 8 * j) → t.getMem m = s.getMem m) ∧
      (hi = 1 → t.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j)) ∧
      (∀ i, hi = 0 → j = i + 1 → t.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * i + 4)) ∧
      NatRegs t .x10 .x11 .x12 ((r * 2 ^ 32 + c) % P_F) := by
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  have hAv : safeAccessValid (BitVec.ofNat 64 (0x4000 + 8 * j + 4 * hi)) 4 = true :=
    safeAccessValid_of_nat _ 4 (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega))
  have hAlW : alignToDword (BitVec.ofNat 64 (0x4000 + 8 * j + 4 * hi)) = BitVec.ofNat 64 (0x4000 + 8 * j) ∧
      (byteOffset (BitVec.ofNat 64 (0x4000 + 8 * j + 4 * hi))) / 4 = hi := by
    rcases (show hi = 0 ∨ hi = 1 by omega) with rfl | rfl
    · simpa using alignToDword_lo_g j hj
    · simpa using alignToDword_hi_g j hj
  have hfL : fetch kgGuestImage s = some (.base (.LWU .x14 .x21 0#12)) := by
    rw [CodeAt.fetch_at codeAt_g_coefs 44 0x000ae703#32 (by decide +kernel) s hpc]; rfl
  have s1 := psteps_lwu_x14 (hpc.symm ▸ livePC_at 774 (by decide)) hfL (by rw [h21]; exact hAv)
  set t1 := (s.setReg .x14 ((s.getWord32 (s.getReg .x21)).zeroExtend 64)).setPC (s.pc + 4#64) with ht1
  have p1 : t1.pc = KCF_G 45 := by change s.pc + 4#64 = _; rw [hpc]; decide
  have r1 : RegsPreserved [.x14] s t1 := fun r hr => by
    rw [ht1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by intro h; subst h; simp at hr)]
  have v1 : t1.getReg .x14 = BitVec.ofNat 64 c := by
    rw [ht1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), h21]; exact hval
  have m1 : ∀ m, t1.getMem m = s.getMem m := fun m => by rw [ht1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hf1 : fetch kgGuestImage t1 = some (.base (.JAL .x1 (BitVec.ofInt 21 852))) := by
    rw [CodeAt.fetch_at codeAt_g_coefs 45 0x354000ef#32 (by decide +kernel) t1 p1]; rfl
  obtain ⟨t2, s2, p2, r2, m2, v2, u2⟩ := mmCall_live (p1.symm ▸ livePC_at 775 (by decide)) hf1
    (by rw [p1]; decide) (by rw [p1]; decide) r (2 ^ 32) c hr le_rfl (FieldRun.small_lt hc32) (fun _ => hc32)
    ⟨(r1 _ (by decide)).trans hA.1, (r1 _ (by decide)).trans hA.2.1, (r1 _ (by decide)).trans hA.2.2⟩
    ((r1 _ (by decide)).trans h13)
    (FieldRun.small_regs hc32 v1 ((r1 _ (by decide)).trans h15) ((r1 _ (by decide)).trans h16))
  have p2' : t2.pc = KCF_G 46 := p2.trans (by rw [p1]; decide)
  have r12 : RegsPreserved limbClobKg_g s t2 := r1.trans r2 (by decide) (by decide)
  have t2_21 : t2.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j + 4 * hi) :=
    (r2 .x21 (by decide)).trans ((r1 .x21 (by decide)).trans h21)
  have hfS : fetch kgGuestImage t2 = some (.base (.SW .x21 .x17 0#12)) := by
    rw [CodeAt.fetch_at codeAt_g_coefs 46 0x011aa023#32 (by decide +kernel) t2 p2']; rfl
  have s3 := psteps_sw_x17 (p2'.symm ▸ livePC_at 776 (by decide)) hfS (by rw [t2_21]; exact hAv)
  set t3 := (t2.setWord32 (t2.getReg .x21) ((t2.getReg .x17).truncate 32)).setPC (t2.pc + 4#64) with ht3
  have p3 : t3.pc = KCF_G 47 := by change t2.pc + 4#64 = _; rw [p2']; decide
  have r3 : ∀ r, t3.getReg r = t2.getReg r := fun r => by rw [ht3, MachineState.getReg_setPC, getReg_setWord32_g]
  have m3_eq : t3.getMem (BitVec.ofNat 64 (0x4000 + 8 * j)) =
      replaceWord32 (s.getMem (BitVec.ofNat 64 (0x4000 + 8 * j))) hi
        ((BitVec.ofNat 64 ((r * 2 ^ 32 + c) / P_F)).truncate 32) := by
    rw [ht3, MachineState.getMem_setPC, MachineState.setWord32, t2_21, hAlW.1, hAlW.2, u2,
        MachineState.getMem_setMem_eq, m2, m1]
  have m3_ne : ∀ m, m ≠ BitVec.ofNat 64 (0x4000 + 8 * j) → t3.getMem m = s.getMem m := fun m hm => by
    rw [ht3, MachineState.getMem_setPC, MachineState.setWord32, t2_21, hAlW.1,
        MachineState.getMem_setMem_ne hm, m2, m1]
  have s4 := symRun_psteps_sound kgDivDecBrSym_g (CodeAt.sub codeAt_g_coefs 47 2 (by decide))
    (live_take (live_coefs_sub 47 2 (by decide))) t3 p3 trivial
  have e21 : t3.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j + 4 * hi) := (r3 .x21).trans t2_21
  have e18 : t3.getReg .x18 = 0x4000#64 := (r3 .x18).trans ((r12 .x18 (by decide)).trans h18)
  have eg : (BitVec.ofNat 64 (0x4000 + 8 * j + 4 * hi) + 18446744073709551612#64).toNat = 0x4000 + 8 * j + 4 * hi - 4 := by
    simp only [wadd, wof]; omega
  refine ⟨_, (((s1.trans s2).trans s3).trans s4).of_eq rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Result.toState_pc, kgDivDecBrSym_g.res, E.eval, BinOp.eval, CmpOp.eval, e21, e18, bv_uge_eq, eg, decide_eq_true_eq]
    rw [show (0x4000#64 : Word).toNat = 0x4000 from rfl]
    by_cases h0 : j = 0 ∧ hi = 0
    · rw [if_pos h0, if_neg (by omega)]; decide
    · rw [if_neg h0, if_pos (by omega)]; decide
  · exact (r12.trans (show RegsPreserved [] t2 t3 from fun r _ => r3 r) (fun _ h => h) (by decide)).trans
      (SymState.regsPreserved (clob := [.x21]) rfl t3 _) (fun _ h => h) (by decide)
  · dsimp only [Result.toState]; rw [SymState.memEq_of_nil rfl t3 _]; exact m3_eq
  · intro m hm; dsimp only [Result.toState]; rw [SymState.memEq_of_nil rfl t3 _]; exact m3_ne m hm
  · intro h1; subst h1
    simp only [Result.toState_getReg, kgDivDecBrSym_g.res, RegFile.get, E.eval, BinOp.eval, e21]
    apply BitVec.eq_of_toNat_eq; rw [eg, wof]; omega
  · intro i h0 hji; subst h0; subst hji
    simp only [Result.toState_getReg, kgDivDecBrSym_g.res, RegFile.get, E.eval, BinOp.eval, e21]
    apply BitVec.eq_of_toNat_eq; rw [eg, wof]; omega
  · refine ⟨?_, ?_, ?_⟩ <;> simp only [Result.toState_getReg, kgDivDecBrSym_g.res, RegFile.get, E.eval, r3]
    · exact v2.1
    · exact v2.2.1
    · exact v2.2.2

private theorem cf_limb_live (r w j : Nat) (hr : r < P_F) (hw : w < 2 ^ 64) (hj : j < 52)
    (s : MachineState) (hpc : s.pc = KCF_G 44)
    (h21 : s.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j + 4))
    (h18 : s.getReg .x18 = 0x4000#64) (h13 : s.getReg .x13 = BitVec.ofNat 64 (2 ^ 32))
    (h15 : s.getReg .x15 = 0#64) (h16 : s.getReg .x16 = 0#64) (hA : NatRegs s .x10 .x11 .x12 r)
    (hn : s.getMem (BitVec.ofNat 64 (0x4000 + 8 * j)) = BitVec.ofNat 64 w) :
    ∃ t, PSteps kgGuestImage LivePC s 110 158 t ∧ t.pc = KCF_G (if j = 0 then 49 else 44) ∧
      RegsPreserved limbClobKg_g s t ∧
      t.getMem (BitVec.ofNat 64 (0x4000 + 8 * j)) = BitVec.ofNat 64 ((r * 2 ^ 64 + w) / P_F) ∧
      (∀ m, m ≠ BitVec.ofNat 64 (0x4000 + 8 * j) → t.getMem m = s.getMem m) ∧
      (∀ i, j = i + 1 → t.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * i + 4)) ∧
      NatRegs t .x10 .x11 .x12 ((r * 2 ^ 64 + w) % P_F) := by
  have hP : 0 < P_F := by norm_num [P_F]
  have hhi : w / 2 ^ 32 < 2 ^ 32 := by omega
  have hlo : w % 2 ^ 32 < 2 ^ 32 := by omega
  have hAl1 := alignToDword_hi_g j hj
  have hval1 : (s.getWord32 (BitVec.ofNat 64 (0x4000 + 8 * j + 4 * 1))).zeroExtend 64 = BitVec.ofNat 64 (w / 2 ^ 32) := by
    rw [show 0x4000 + 8 * j + 4 * 1 = 0x4000 + 8 * j + 4 by omega, MachineState.getWord32, hAl1.1, hAl1.2, hn]
    exact lwu4_ofNat_g hw
  obtain ⟨u, su, pu, ru, mu_eq, mu_ne, u21, -, vu⟩ :=
    cf_half_live r (w / 2 ^ 32) j 1 hr hhi hj (by omega) s hpc h21 h18 h13 h15 h16 hA hval1
  rw [if_neg (by omega)] at pu
  have hAl0 := alignToDword_lo_g j hj
  have hval0 : (u.getWord32 (BitVec.ofNat 64 (0x4000 + 8 * j + 4 * 0))).zeroExtend 64 = BitVec.ofNat 64 (w % 2 ^ 32) := by
    rw [show 0x4000 + 8 * j + 4 * 0 = 0x4000 + 8 * j by omega, MachineState.getWord32, hAl0.1, hAl0.2, mu_eq, hn]
    exact lwu0_replace_hi_g
  obtain ⟨t, st, pt, rt, mt_eq, mt_ne, -, t21, vt⟩ :=
    cf_half_live _ (w % 2 ^ 32) j 0 (Nat.mod_lt _ hP) hlo hj (by omega) u pu
      (by simpa using u21 rfl) ((ru .x18 (by decide)).trans h18) ((ru .x13 (by decide)).trans h13)
      ((ru .x15 (by decide)).trans h15) ((ru .x16 (by decide)).trans h16) vu hval0
  rw [← (FieldRun.half_math r w).1] at vt
  refine ⟨t, (su.trans st).of_eq rfl rfl, by simpa using pt, ru.trans rt (fun _ h => h) (fun _ h => h), ?_,
    fun m hm => (mt_ne m hm).trans (mu_ne m hm), fun i hi => t21 i rfl hi, vt⟩
  rw [mt_eq, mu_eq, hn, (FieldRun.half_math r w).2]
  exact replace_lo_hi_g (FieldRun.half_lt (Nat.mod_lt _ hP) hlo)

private theorem cf_limbs_live (n X : Nat) (hn : n ≤ 52) : ∀ j < n, ∀ s : MachineState,
    s.pc = KCF_G 44 → s.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j + 4) →
    s.getReg .x18 = 0x4000#64 → s.getReg .x13 = BitVec.ofNat 64 (2 ^ 32) →
    s.getReg .x15 = 0#64 → s.getReg .x16 = 0#64 →
    NatRegs s .x10 .x11 .x12 (X / 2 ^ (64 * (j + 1)) % P_F) → FieldRun.Lims s (j + 1) X →
    ∃ t, PSteps kgGuestImage LivePC s (110 * (j + 1)) (158 * (j + 1)) t ∧ t.pc = KCF_G 49 ∧
      RegsPreserved limbClobKg_g s t ∧ FieldRun.Lims t (j + 1) (X / P_F) ∧
      MemEqOutside [(0x4000, 0x4000 + 8 * (j + 1))] s t ∧ NatRegs t .x10 .x11 .x12 (X % P_F) := by
  have hP : 0 < P_F := by norm_num [P_F]
  have key : ∀ j < n, ∀ s : MachineState, s.pc = KCF_G 44 →
      s.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j + 4) → s.getReg .x18 = 0x4000#64 →
      s.getReg .x13 = BitVec.ofNat 64 (2 ^ 32) → s.getReg .x15 = 0#64 → s.getReg .x16 = 0#64 →
      NatRegs s .x10 .x11 .x12 (X / 2 ^ (64 * (j + 1)) % P_F) → FieldRun.Lims s (j + 1) X →
      ∃ t, PSteps kgGuestImage LivePC s 110 158 t ∧ t.pc = KCF_G (if j = 0 then 49 else 44) ∧
        RegsPreserved limbClobKg_g s t ∧
        t.getMem (BitVec.ofNat 64 (0x4000 + 8 * j)) = BitVec.ofNat 64 (X / P_F / 2 ^ (64 * j)) ∧
        (∀ m, m ≠ BitVec.ofNat 64 (0x4000 + 8 * j) → t.getMem m = s.getMem m) ∧
        (∀ i, j = i + 1 → t.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * i + 4)) ∧
        NatRegs t .x10 .x11 .x12 (X / 2 ^ (64 * j) % P_F) := by
    intro j hj s hpc h21 h18 h13 h15 h16 hA hL
    have hY : X / 2 ^ (64 * (j + 1)) = X / 2 ^ (64 * j) / 2 ^ 64 := by rw [Nat.div_div_eq_div_mul, ← pow_add]; rfl
    have hY2 : X / P_F / 2 ^ (64 * j) = X / 2 ^ (64 * j) / P_F := by rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
    have hl := hL j (by omega)
    rw [hY] at hA; rw [hY2]
    generalize X / 2 ^ (64 * j) = Y at *
    have hw : BitVec.ofNat 64 Y = BitVec.ofNat 64 (Y % 2 ^ 64) := BitVec.eq_of_toNat_eq (by simp only [wof]; omega)
    obtain ⟨t, st, pt, rt, l1, l2, e, vt⟩ :=
      cf_limb_live _ _ j (Nat.mod_lt _ hP) (Nat.mod_lt _ (by decide)) (by omega) s hpc h21 h18 h13 h15 h16 hA (hl.trans hw)
    rw [(FieldRun.limb_math Y).1] at vt; rw [(FieldRun.limb_math Y).2] at l1
    exact ⟨t, st, pt, rt, l1, l2, e, vt⟩
  intro j
  induction j with
  | zero =>
    intro hj s hpc h21 h18 h13 h15 h16 hA hL
    obtain ⟨t, st, pt, rt, l1, l2, -, vt⟩ := key 0 hj s hpc h21 h18 h13 h15 h16 hA hL
    refine ⟨t, st, pt, rt, fun i hi => ?_, fun m hm => l2 m ?_, by simpa using vt⟩
    · obtain rfl : i = 0 := (by omega)
      exact l1
    · rintro rfl; have := hm _ (List.mem_singleton_self _); rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
  | succ j ih =>
    intro hj s hpc h21 h18 h13 h15 h16 hA hL
    obtain ⟨t, st, pt, rt, l1, l2, e, vt⟩ := key (j + 1) hj s hpc h21 h18 h13 h15 h16 hA hL
    obtain ⟨u, su, pu, ru, lu, mu, vu⟩ := ih (by omega) t pt (e j rfl) ((rt _ (by decide)).trans h18) ((rt _ (by decide)).trans h13)
      ((rt _ (by decide)).trans h15) ((rt _ (by decide)).trans h16) vt
      (fun i hi => by rw [l2 _ (FieldRun.adr_ne (by omega) (by omega) (by omega))]; exact hL i (by omega))
    refine ⟨u, (st.trans su).of_eq (by ring) (by ring), pu, rt.trans ru (fun _ h => h) (fun _ h => h), fun i hi => ?_, fun m hm => ?_, vu⟩
    · by_cases h : i = j + 1
      · subst h; rw [mu, l1]
        intro r hr; rw [List.mem_singleton.1 hr, bv_ofNat_toNat_of_lt (by omega)]; right; simp only; omega
      · exact lu i (by omega)
    · have h0 := hm _ (List.mem_singleton_self _)
      rw [mu, l2]
      · rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at h0; simp only at h0; omega
      · intro r hr; rw [List.mem_singleton.1 hr]; simp only at h0 ⊢; omega

private theorem kg_cf_turn_live (seed : BitVec 128) (g ncalls c : Nat) (hnc : ncalls ≤ 13) (hc : c < ncalls)
    (s : MachineState) (hpc : s.pc = KCF_G 31) (h6 : s.getReg .x6 = packHdr0 TAG_PRF 0 3 g c 0 0)
    (hR : KgPrfRegs_g s) (h9 : s.getReg .x9 = BitVec.ofNat 64 (0x4000 + 32 * ncalls))
    (h12 : s.getReg .x12 = BitVec.ofNat 64 (0x4000 + 32 * c)) (hB : FieldRun.PrfBuf s seed 0) :
    LiveSimRun kgGuestImage s (hQuery (wirePrfHt 3 0 g c seed)) 5 (fun t a k =>
      t.pc = (if c + 1 < ncalls then KCF_G 31 else KCF_G 36) ∧ RegsPreserved [.x6, .x12] s t ∧
      t.getReg .x6 = packHdr0 TAG_PRF 0 3 g (c + 1) 0 0 ∧ t.getReg .x12 = BitVec.ofNat 64 (0x4000 + 32 * (c + 1)) ∧
      (∀ i < 4, t.getMem (BitVec.ofNat 64 (0x4000 + 32 * c + 8 * i)) = a.extractLsb' (64 * i) 64) ∧
      MemEqOutside [(0x1000, 0x1008), (0x4000 + 32 * c, 0x4000 + 32 * (c + 1))] s t ∧ k = ⟨5, 4 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  obtain ⟨h5, h7, h10, h11, h3⟩ := hR
  have s1 := symRun_psteps_sound kgPrfP1Sym_g (CodeAt.sub codeAt_g_coefs 31 1 (by decide))
    (live_take (live_coefs_sub 31 1 (by decide))) s hpc (by
      simp only [Result.obligsSafe, kgPrfP1Sym_g.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h3]; decide)
  set t1 := kgPrfP1Sym_g.res.toState s with ht1
  have r1 : ∀ r, t1.getReg r = s.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp)
  have a1 : t1.getMem 0x1000#64 = packHdr0 TAG_PRF 0 3 g c 0 0 := by
    have := FieldRun.read_reg kgPrfP1Sym_g.res.st s (KCF_G 32) .x3 0#64 (v := .reg .x6) rfl
    rw [h3] at this; exact this.trans h6
  have m1 : ∀ m, m ≠ 0x1000#64 → t1.getMem m = s.getMem m := fun m hm => by
    rw [ht1, Result.toState, SymState.toState_getMem, memEval_eq_of_ne]
    intro kv hkv; simp only [kgPrfP1Sym_g.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    subst hkv; simpa only [Addr.eval, E.eval, h3, BitVec.add_zero] using hm
  have p1 : t1.pc = KCF_G 32 := rfl
  have hf : fetch kgGuestImage t1 = some (.base .ECALL) :=
    (CodeAt.fetch_at codeAt_g_coefs 32 0x00000073#32 (by decide +kernel) t1 p1).trans decode_ecall
  have hva : hashArgumentsValid t1 = true := hashArgumentsValid_of t1 0x1000#64 (BitVec.ofNat 64 (0x4000 + 32 * c)) 1
    ((r1 _).trans h10) ((r1 _).trans h11) ((r1 _).trans h12)
    le_rfl (by decide) (by decide) (by rw [wof]; omega) (by rw [wof]; change _ ≤ 0x1000000; omega)
  have hq : hashInput t1 = wirePrfHt 3 0 g c seed := by
    unfold wirePrfHt wirePrf
    apply hashInput_eq_mkQuery t1 0x1000#64 1 le_rfl _ ((r1 _).trans h10) ((r1 _).trans h11) (by decide) (by decide)
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hB
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [a1, (m1 _ (by decide)).trans b1, (m1 _ (by decide)).trans b2, (m1 _ (by decide)).trans b3,
      (m1 _ (by decide)).trans b4, (m1 _ (by decide)).trans b5, (m1 _ (by decide)).trans b6, (m1 _ (by decide)).trans b7]
  refine ((LiveSimRun.steps_then s1 (LiveSimRun.of_hash (p1.symm ▸ livePC_at 762 (by decide)) hf (by rw [r1, h5]) hva
    ⟨Or.inl (by rw [r1, h10, r1, h11]; decide), Or.inl (by rw [r1, h12, bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega)⟩ hq)).then_steps_var (M := 3) ?_).conseq
    (by simp [kgPrfP1Sym_g.res]) (fun _ _ _ h _ => h)
  rintro z a k ⟨k', ⟨rfl, rfl⟩, -, rfl⟩ -
  have hwo := writeHash_getMem_words t1 a
  have hwn := writeHash_getMem_ne t1 a
  have e12 := (r1 .x12).trans h12
  rw [e12] at hwo hwn
  have rz : ∀ r, (writeHash t1 a).getReg r = s.getReg r := fun r => (writeHash_getReg t1 a r).trans (r1 r)
  have pz : (writeHash t1 a).pc = KCF_G 33 := by rw [writeHash_pc, p1]; decide
  generalize writeHash t1 a = z at *
  have s3 := symRun_psteps_sound kgPrfP2Sym_g (CodeAt.sub codeAt_g_coefs 33 3 (by decide))
    (live_take (live_coefs_sub 33 3 (by decide))) z pz trivial
  have e6 := (rz .x6).trans h6; have e7 := (rz .x7).trans h7
  have e9 := (rz .x9).trans h9; have e12' := (rz .x12).trans h12
  have h32 : BitVec.ofNat 64 (0x4000 + 32 * c) + 32#64 = BitVec.ofNat 64 (0x4000 + 32 * (c + 1)) := by
    rw [show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
  refine ⟨3, 3, kgPrfP2Sym_g.res.toState z, le_rfl, s3, ?_,
    fun r hr => (SymState.regsPreserved (clob := [.x6, .x12]) rfl z _ r hr).trans (rz r), ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Result.toState_pc, kgPrfP2Sym_g.res, E.eval, BinOp.eval, CmpOp.eval, e12', e9, h32]
    rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    by_cases hlt : c + 1 < ncalls
    · rw [if_pos hlt, if_pos (by rw [decide_eq_true_eq]; omega)]; decide
    · rw [if_neg hlt, if_neg (by rw [decide_eq_true_eq]; omega)]; decide
  · simp only [Result.toState_getReg, kgPrfP2Sym_g.res, RegFile.get, E.eval, BinOp.eval, e6, e7]; exact FieldRun.hdr_succ 3 g c (by omega)
  · simp only [Result.toState_getReg, kgPrfP2Sym_g.res, RegFile.get, E.eval, BinOp.eval, e12', h32]
  · intro i hi
    dsimp only [Result.toState]; rw [SymState.memEq_of_nil rfl z _]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
    · simpa using hwo.1
    · rw [show 8 * 1 = 8 from rfl, ← bv_ofNat_add]; exact hwo.2.1
    · rw [show 8 * 2 = 16 from rfl, ← bv_ofNat_add]; exact hwo.2.2.1
    · rw [show 8 * 3 = 24 from rfl, ← bv_ofNat_add]; exact hwo.2.2.2
  · intro m hm
    dsimp only [Result.toState]; rw [SymState.memEq_of_nil rfl z _]
    have h1 := hm _ (List.mem_cons_self ..); have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only at h1 h2
    have hne : ∀ k < 4, m ≠ BitVec.ofNat 64 (0x4000 + 32 * c) + BitVec.ofNat 64 (8 * k) := fun k hk e => by
      rw [bv_ofNat_add] at e; subst e; rw [bv_ofNat_toNat_of_lt (by omega)] at h2; omega
    rw [hwn m (by simpa using hne 0 (by decide)) (hne 1 (by decide)) (hne 2 (by decide)) (hne 3 (by decide)),
        m1 m (by rintro rfl; revert h1; decide)]
  · simp [ExecCost.add, wirePrfHt, wirePrf, mkQuery_blocks, kgPrfP1Sym_g.res]; decide

private theorem kg_cf_prf_live (seed : BitVec 128) (g ncalls : Nat) (hnc : ncalls ≤ 13) :
    ∀ n c, 0 < n → c + n = ncalls → ∀ s : MachineState, s.pc = KCF_G 31 → s.getReg .x6 = packHdr0 TAG_PRF 0 3 g c 0 0 →
      KgPrfRegs_g s → s.getReg .x9 = BitVec.ofNat 64 (0x4000 + 32 * ncalls) →
      s.getReg .x12 = BitVec.ofNat 64 (0x4000 + 32 * c) → FieldRun.PrfBuf s seed 0 →
      LiveSimRun kgGuestImage s (seqM (fun i => hQuery (wirePrfHt 3 0 g i seed)) n c) (5 * n) (fun t as k =>
        t.pc = KCF_G 36 ∧ RegsPreserved [.x6, .x12] s t ∧ as.length = n ∧
        (∀ j < n, ∀ i < 4, t.getMem (BitVec.ofNat 64 (0x4000 + 32 * (c + j) + 8 * i)) = (as.getD j 0).extractLsb' (64 * i) 64) ∧
        MemEqOutside [(0x1000, 0x1008), (0x4000 + 32 * c, 0x4000 + 32 * (c + n))] s t ∧
        k = ⟨5 * n, n * (4 + ORACLE_QUERY_RISCV_CYCLES), n, n⟩)
  | 0, _, hn, _, _, _, _, _, _, _, _ => by omega
  | 1, c, _, hc, s, hpc, h6, hR, h9, h12, hB => by
    have he : seqM (fun i => hQuery (wirePrfHt 3 0 g i seed)) 1 c = (fun a => [a]) <$> hQuery (wirePrfHt 3 0 g c seed) := by
      simp [seqM, map_eq_bind_pure_comp]
    rw [he, show 5 * 1 = 5 by decide]
    refine ((kg_cf_turn_live seed g ncalls c hnc (by omega) s hpc h6 hR h9 h12 hB).map (fun a => [a])).conseq le_rfl ?_
    rintro t as k ⟨a, ⟨p, r, -, -, w, m, rfl⟩, rfl⟩ -
    rw [if_neg (by omega)] at p
    refine ⟨p, r, rfl, fun j hj i hi => ?_, m, by simp⟩
    obtain rfl : j = 0 := by omega
    rw [Nat.add_zero, List.getD_cons_zero]; exact w i hi
  | n + 2, c, _, hc, s, hpc, h6, hR, h9, h12, hB => by
    have he : seqM (fun i => hQuery (wirePrfHt 3 0 g i seed)) (n + 2) c =
        hQuery (wirePrfHt 3 0 g c seed) >>= fun a => (a :: ·) <$> seqM (fun i => hQuery (wirePrfHt 3 0 g i seed)) (n + 1) (c + 1) := by
      simp [seqM, map_eq_bind_pure_comp]
    rw [he]
    refine (LiveSimRun.bind_flat (kg_cf_turn_live seed g ncalls c hnc (by omega) s hpc h6 hR h9 h12 hB) (m₂ := 5 * (n + 1)) ?_).conseq (by omega) (fun _ _ _ h _ => h)
    rintro t1 a k1 ⟨p1, r1, v6, v12, w1, m1, rfl⟩ -
    rw [if_pos (by omega)] at p1
    have hR1 : KgPrfRegs_g t1 := ⟨(r1 .x5 (by decide)).trans hR.1, (r1 .x7 (by decide)).trans hR.2.1, (r1 .x10 (by decide)).trans hR.2.2.1,
      (r1 .x11 (by decide)).trans hR.2.2.2.1, (r1 .x3 (by decide)).trans hR.2.2.2.2⟩
    have h9' : t1.getReg .x9 = BitVec.ofNat 64 (0x4000 + 32 * ncalls) := (r1 .x9 (by decide)).trans h9
    have hB1 : FieldRun.PrfBuf t1 seed 0 := by
      have km : ∀ o : Nat, 8 ≤ o → o < 64 → t1.getMem (BitVec.ofNat 64 (0x1000 + o)) = s.getMem (BitVec.ofNat 64 (0x1000 + o)) := fun o ho1 ho2 =>
        m1 _ (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      exact ⟨(km 8 (by decide) (by decide)).trans hB.1, (km 16 (by decide) (by decide)).trans hB.2.1,
        (km 24 (by decide) (by decide)).trans hB.2.2.1, (km 32 (by decide) (by decide)).trans hB.2.2.2.1,
        (km 40 (by decide) (by decide)).trans hB.2.2.2.2.1, (km 48 (by decide) (by decide)).trans hB.2.2.2.2.2.1,
        (km 56 (by decide) (by decide)).trans hB.2.2.2.2.2.2⟩
    refine ((kg_cf_prf_live seed g ncalls hnc (n + 1) (c + 1) (by omega) (by omega) t1 p1 v6 hR1 h9' v12 hB1).map (a :: ·)).conseq le_rfl ?_
    rintro t2 as k2 ⟨bs, ⟨p2, r2, hl2, w2, m2, rfl⟩, rfl⟩ -
    refine ⟨p2, r1.trans r2 (fun _ h => h) (fun _ h => h), by simp [hl2], fun j hj i hi => ?_, ?_, ?_⟩
    · cases j with
      | zero =>
        rw [Nat.add_zero, List.getD_cons_zero]
        exact (m2 _ (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (w1 i hi)
      | succ j =>
        rw [List.getD_cons_succ, show c + (j + 1) = (c + 1) + j by omega]
        exact w2 j (by omega) i hi
    · intro m hm
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hm
      rw [m2 m (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega),
          m1 m (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)]
    · simp only [ExecCost.add]; congr 1 <;> ring

private theorem kg_cf_dig_live (ncalls ncoefs X k : Nat) (hnc : 0 < ncalls ∧ ncalls ≤ 13) (hnco : ncoefs ≤ 25) (hk : k < ncoefs)
    (s : MachineState) (hpc : s.pc = KCF_G 36)
    (h9 : s.getReg .x9 = BitVec.ofNat 64 (0x4000 + 32 * ncalls)) (h18 : s.getReg .x18 = 0x4000#64)
    (h19 : s.getReg .x19 = BitVec.ofNat 64 (0x4200 + 32 * k)) (h20 : s.getReg .x20 = BitVec.ofNat 64 (0x4200 + 32 * ncoefs))
    (hX : X < 2 ^ (64 * (4 * ncalls))) (hL : FieldRun.Lims s (4 * ncalls) X) :
    ∃ t, PSteps kgGuestImage LivePC s (110 * (4 * ncalls) + 13) (158 * (4 * ncalls) + 13) t ∧
      t.pc = (if k + 1 = ncoefs then KCF_G 54 else KCF_G 36) ∧ RegsPreserved kgDigClob_g s t ∧
      t.getReg .x19 = BitVec.ofNat 64 (0x4200 + 32 * (k + 1)) ∧ FieldRun.Lims t (4 * ncalls) (X / P_F) ∧
      NodeAt t (BitVec.ofNat 64 (0x4200 + 32 * k)) (BitVec.ofNat 129 (X % P_F)) ∧
      MemEqOutside [(0x4000, 0x4000 + 32 * ncalls), (0x4200 + 32 * k, 0x4200 + 32 * (k + 1))] s t := by
  have hP : 0 < P_F := by norm_num [P_F]
  have s1 := symRun_psteps_sound kgDivInitSym_g (CodeAt.sub codeAt_g_coefs 36 8 (by decide))
    (live_take (live_coefs_sub 36 8 (by decide))) s hpc trivial (by decide +kernel)
  set t1 := kgDivInitSym_g.res.toState s with ht1
  have r1 : RegsPreserved kgDigClob_g s t1 := SymState.regsPreserved rfl s _
  have m1 : ∀ m, t1.getMem m = s.getMem m := SymState.memEq_of_nil rfl s _
  have p1 : t1.pc = KCF_G 44 := rfl
  have hneg4 : (18446744073709551612#64 : Word).toNat = 2 ^ 64 - 4 := by decide
  have t1_21 : t1.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * (4 * ncalls - 1) + 4) := by
    simp only [ht1, Result.toState_getReg, kgDivInitSym_g.res, RegFile.get, E.eval, BinOp.eval, h9]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hneg4, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega
  have t1_13 : t1.getReg .x13 = BitVec.ofNat 64 (2 ^ 32) := by
    simp only [ht1, Result.toState_getReg, kgDivInitSym_g.res, RegFile.get, E.eval]; decide
  have t1_A : NatRegs t1 .x10 .x11 .x12 0 := ⟨rfl, rfl, rfl⟩
  have hnl : (4 * ncalls - 1) + 1 = 4 * ncalls := by omega
  obtain ⟨t2, s2, p2, r2, l2, m2, v2⟩ := cf_limbs_live (4 * ncalls) X (by omega) (4 * ncalls - 1) (by omega) t1 p1 t1_21
    ((r1 _ (by decide)).trans h18) t1_13 rfl rfl (by rw [hnl, Nat.div_eq_of_lt hX]; exact t1_A) (fun j hj => by rw [m1]; exact hL j (by omega))
  rw [hnl] at s2 l2 m2
  have e19 : t2.getReg .x19 = BitVec.ofNat 64 (0x4200 + 32 * k) := by rw [r2 _ (by decide), show t1.getReg .x19 = s.getReg .x19 from rfl, h19]
  have e20 : t2.getReg .x20 = BitVec.ofNat 64 (0x4200 + 32 * ncoefs) := by rw [r2 _ (by decide), r1 _ (by decide), h20]
  have s3 := symRun_psteps_sound kgDivStoreSym_g (CodeAt.sub codeAt_g_coefs 49 5 (by decide))
    (live_take (live_coefs_sub 49 5 (by decide))) t2 p2 (by
      simp only [Result.obligsSafe, kgDivStoreSym_g.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, e19]
      have hMB : 0x200000 ≤ MEMORY_BYTES := by decide
      refine ⟨?_, ?_, ?_⟩ <;> (apply safeAccessValid_of_nat; (simp only [wadd, wof]; omega); (simp only [wadd, wof]; omega); (left; simp only [wadd, wof, VM_LO]; omega))) (by decide +kernel)
  have eg : BitVec.ofNat 64 (0x4200 + 32 * k) + 32#64 = BitVec.ofNat 64 (0x4200 + 32 * (k + 1)) := bv_ofNat_add _ 32
  have hmem : ∀ m, (∀ i < 3, m ≠ BitVec.ofNat 64 (0x4200 + 32 * k + 8 * i)) → (kgDivStoreSym_g.res.toState t2).getMem m = t2.getMem m := by
    intro m hm; rw [Result.toState, SymState.toState_getMem, memEval_eq_of_ne]
    intro kv hkv; simp only [kgDivStoreSym_g.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, e19]
    · have := hm 2 (by omega); rwa [← bv_ofNat_add] at this
    · have := hm 1 (by omega); rwa [← bv_ofNat_add] at this
    · have := hm 0 (by omega); rwa [← bv_ofNat_add] at this
  refine ⟨_, ((s1.trans s2).trans s3).of_eq (by simp only [kgDivInitSym_g.res, kgDivStoreSym_g.res]; omega) (by simp only [kgDivInitSym_g.res, kgDivStoreSym_g.res]; omega), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Result.toState_pc, kgDivStoreSym_g.res, E.eval, BinOp.eval, CmpOp.eval, e19, e20, eg, bv_ult_eq, decide_eq_true_eq]
    rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    by_cases h0 : k + 1 = ncoefs
    · rw [if_pos h0, if_neg (by omega)]; decide
    · rw [if_neg h0, if_pos (by omega)]; decide
  · exact (r1.trans r2 (fun _ h => h) (by decide)).trans (SymState.regsPreserved (clob := [.x19]) rfl t2 _) (fun _ h => h) (by decide)
  · simp only [Result.toState_getReg, kgDivStoreSym_g.res, RegFile.get, E.eval, BinOp.eval, e19, eg]
  · intro j hj; rw [hmem _ fun i hi => FieldRun.adr_ne (by omega) (by omega) (by omega)]; exact l2 j hj
  · rw [FieldRun.nodeAt_nat (Nat.mod_lt _ hP), ← e19]
    have a0 := FieldRun.read_reg kgDivStoreSym_g.res.st t2 (kgDivStoreSym_g.res.pc.eval t2) .x19 0#64 (v := .reg .x10) rfl
    rw [BitVec.add_zero] at a0
    exact ⟨a0.trans v2.1,
      (FieldRun.read_reg kgDivStoreSym_g.res.st t2 (kgDivStoreSym_g.res.pc.eval t2) .x19 8#64 (v := .reg .x11) rfl).trans v2.2.1,
      (FieldRun.read_reg kgDivStoreSym_g.res.st t2 (kgDivStoreSym_g.res.pc.eval t2) .x19 16#64 (v := .reg .x12) rfl).trans v2.2.2⟩
  · intro m hm
    have h1 := hm _ (List.mem_cons_self ..); have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only at h1 h2
    rw [hmem m fun i hi => by rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at h2; omega,
        m2 m fun r hr => by rw [List.mem_singleton.1 hr]; dsimp only; omega, m1]

private theorem kg_cf_digs_live (ncalls ncoefs : Nat) (hnc : 0 < ncalls ∧ ncalls ≤ 13) (hnco : ncoefs ≤ 25) :
    ∀ d k X, k + d + 1 = ncoefs → ∀ s : MachineState, s.pc = KCF_G 36 →
      s.getReg .x9 = BitVec.ofNat 64 (0x4000 + 32 * ncalls) →
      s.getReg .x18 = 0x4000#64 → s.getReg .x19 = BitVec.ofNat 64 (0x4200 + 32 * k) →
      s.getReg .x20 = BitVec.ofNat 64 (0x4200 + 32 * ncoefs) →
      X < 2 ^ (64 * (4 * ncalls)) → FieldRun.Lims s (4 * ncalls) X →
      ∃ t, PSteps kgGuestImage LivePC s ((110 * (4 * ncalls) + 13) * (d + 1)) ((158 * (4 * ncalls) + 13) * (d + 1)) t ∧
        t.pc = KCF_G 54 ∧ RegsPreserved kgDigClob_g s t ∧
        (∀ i < d + 1, NodeAt t (BitVec.ofNat 64 (0x4200 + 32 * (k + i))) (BitVec.ofNat 129 (X / P_F ^ i % P_F))) ∧
        MemEqOutside [(0x4000, 0x4000 + 32 * ncalls), (0x4200 + 32 * k, 0x4200 + 32 * ncoefs)] s t
  | 0, k, X, hk, s, hpc, h9, h18, h19, h20, hX, hL => by
    obtain ⟨t, st, pt, rt, -, -, nt, mt⟩ := kg_cf_dig_live ncalls ncoefs X k hnc hnco (by omega) s hpc h9 h18 h19 h20 hX hL
    rw [if_pos (by omega)] at pt
    refine ⟨t, st.of_eq (by omega) (by omega), pt, rt, fun i hi => ?_, ?_⟩
    · obtain rfl : i = 0 := (by omega)
      rw [Nat.add_zero, pow_zero, Nat.div_one]; exact nt
    · rw [show ncoefs = k + 1 by omega]; exact mt
  | d + 1, k, X, hk, s, hpc, h9, h18, h19, h20, hX, hL => by
    obtain ⟨t, st, pt, rt, et, lt, nt, mt⟩ := kg_cf_dig_live ncalls ncoefs X k hnc hnco (by omega) s hpc h9 h18 h19 h20 hX hL
    rw [if_neg (by omega)] at pt
    obtain ⟨u, su, pu, ru, nu, mu⟩ := kg_cf_digs_live ncalls ncoefs hnc hnco d (k + 1) (X / P_F) (by omega) t pt
      ((rt _ (by decide)).trans h9) ((rt _ (by decide)).trans h18) et ((rt _ (by decide)).trans h20)
      (lt_of_le_of_lt (Nat.div_le_self _ _) hX) lt
    refine ⟨u, (st.trans su).of_eq (by ring) (by ring), pu, rt.trans ru (fun _ h => h) (fun _ h => h), fun i hi => ?_, fun m hm => ?_⟩
    · cases i with
      | zero =>
        have hf : ∀ j < 3, u.getMem (BitVec.ofNat 64 (0x4200 + 32 * k + 8 * j)) = t.getMem (BitVec.ofNat 64 (0x4200 + 32 * k + 8 * j)) := fun j hj => mu _ fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rw [bv_ofNat_toNat_of_lt (by omega)]; rcases hr with rfl | rfl <;> simp only <;> omega
        obtain ⟨n0, n1, n2⟩ := nt
        rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add] at n1
        rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add] at n2
        rw [pow_zero, Nat.div_one]
        exact ⟨(hf 0 (by omega)).trans n0, by rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; exact (hf 1 (by omega)).trans n1,
          by rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]; exact (hf 2 (by omega)).trans n2⟩
      | succ i =>
        have h := nu i (by omega)
        rw [Nat.div_div_eq_div_mul, ← pow_succ', show k + 1 + i = k + (i + 1) by omega] at h; exact h
    · have h1 := hm _ (List.mem_cons_self ..); have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      simp only at h1 h2
      rw [mu, mt] <;> (intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> simp only <;> omega)

theorem kg_coefs_live (s : MachineState) (hpc : s.pc = KG_PC_coefs_g) (seed : BitVec 128) (g : Nat) (hg : g < 35)
    (hsp : StackMS s 16) (hsp_hi : 0xfe0010 ≤ (s.getReg .x2).toNat) (hgp : s.getReg .x3 = 0x1000#64) (hseed : SkSeedInMem s seed)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 g) (ha4 : s.getReg .x25 = KG_COEF_A_G) :
    LiveSimRun kgGuestImage s (S2769.Scheme.coefsM seed 3 0 g) 143500 (fun t cs c =>
      Ret s t kgCfClob_g [(0x1000, 0x1040), (0x4000, 0x41a0), (0x4200, 0x4528), stk s 16] ∧
      CoefAt t KG_COEF_A_G cs ∧ cs.length = S2769.grpCoefs 3 g ∧ Cost c 206000 (S2769.grpCalls 3 g)) := by
  have hMB : MEMORY_BYTES = 0x1000000 := rfl
  have hgm : S2769.grpLeaves 3 g = if g = 34 then 4 else 12 := by
    unfold S2769.grpLeaves; have : htN 3 = 412 := rfl; rw [this]; split_ifs <;> omega
  set ncalls : Nat := S2769.grpCalls 3 g with hnc_def
  set ncoefs : Nat := S2769.grpCoefs 3 g with hnco_def
  have hnc_eq : ncalls = if g = 34 then 5 else 13 := by unfold ncalls S2769.grpCalls; rw [hgm]; split_ifs <;> omega
  have hnco_eq : ncoefs = if g = 34 then 9 else 25 := by unfold ncoefs S2769.grpCoefs; rw [hgm]; split_ifs <;> omega
  have hnc_bd : 0 < ncalls ∧ ncalls ≤ 13 := by split_ifs at hnc_eq <;> omega
  have hnco_bd : 1 ≤ ncoefs ∧ ncoefs ≤ 25 := by split_ifs at hnco_eq <;> omega
  obtain ⟨hs8, hslo, hshi⟩ := hsp
  obtain ⟨F, hFn⟩ : ∃ F, (s.getReg .x2).toNat = F + 16 := ⟨(s.getReg .x2).toNat - 16, by omega⟩
  have hspF : s.getReg .x2 = BitVec.ofNat 64 (F + 16) := by rw [← hFn, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hcSave : CodeAt kgGuestImage KG_PC_coefs_g save1C_g := by
    have h := CodeAt.sub codeAt_g_coefs 0 2 (by decide)
    have heq : (CODE_KG_coefs_g.drop 0).take 2 = save1C_g := by decide +kernel
    rwa [BitVec.add_zero, heq] at h
  obtain ⟨t1, s1, p1, r1, e2, w1, m1⟩ := save1_live hcSave (livePC_at 730 (by decide)) (livePC_at 731 (by decide))
    s hpc F (by omega) (by omega) (by omega) hspF
  have hgp1 : t1.getReg .x3 = 0x1000#64 := (r1 .x3 (by decide)).trans hgp
  have ha2' : t1.getReg .x12 = BitVec.ofNat 64 g := (r1 .x12 (by decide)).trans ha2
  have ha4' : t1.getReg .x25 = KG_COEF_A_G := (r1 .x25 (by decide)).trans ha4
  have hseed1 : SkSeedInMem t1 seed := hseed.of_memEqOutside m1 (fun r hr => by rw [List.mem_singleton.1 hr]; left; omega)
    (fun r hr => by rw [List.mem_singleton.1 hr]; left; omega)
  have sH := symRun_psteps_sound kgCfHeadSym_g (CodeAt.sub codeAt_g_coefs 2 6 (by decide))
    (live_take (live_coefs_sub 2 6 (by decide))) t1 (p1.trans (by decide)) trivial
  set th := kgCfHeadSym_g.res.toState t1 with hth
  have rH : RegsPreserved [.x5, .x6, .x9, .x18, .x19] t1 th := SymState.regsPreserved rfl t1 _
  have mH : ∀ a, th.getMem a = t1.getMem a := SymState.memEq_of_nil rfl t1 _
  obtain ⟨t1', kbr, hkbr, sBr, p1', r1', m1', f5', f9', f18', f19'⟩ :
      ∃ t1' kbr, kbr ≤ 8 ∧ PSteps kgGuestImage LivePC t1 kbr kbr t1' ∧ t1'.pc = KCF_G 10 ∧
      RegsPreserved [.x5, .x6, .x9, .x18, .x19] t1 t1' ∧ (∀ a, t1'.getMem a = t1.getMem a) ∧
      t1'.getReg .x5 = KG_COEF_A_G + BitVec.ofNat 64 (32 * (ncoefs - 1)) ∧
      t1'.getReg .x9 = BitVec.ofNat 64 (0x4000 + 32 * ncalls) ∧
      t1'.getReg .x18 = 0x4000#64 ∧ t1'.getReg .x19 = KG_COEF_A_G := by
    by_cases hg34 : g = 34
    · rw [if_pos hg34] at hnc_eq hnco_eq
      have ph : th.pc = KCF_G 8 := by
        simp only [hth, Result.toState_pc, kgCfHeadSym_g.res, E.eval, BinOp.eval, CmpOp.eval, ha2', hg34]; decide
      have sT := symRun_psteps_sound kgCfTailSym_g (CodeAt.sub codeAt_g_coefs 8 2 (by decide))
        (live_take (live_coefs_sub 8 2 (by decide))) th ph trivial
      set tt := kgCfTailSym_g.res.toState th with htt
      refine ⟨tt, 8, le_rfl, (sH.trans sT).of_eq (by simp [kgCfHeadSym_g.res, kgCfTailSym_g.res]) (by simp [kgCfHeadSym_g.res, kgCfTailSym_g.res]),
        rfl, rH.trans (SymState.regsPreserved (clob := [.x5, .x9]) rfl th _) (fun _ h => h) (by decide),
        fun a => (SymState.memEq_of_nil rfl th _ a).trans (mH a), ?_, ?_, rfl, ha4'⟩
      · simp only [htt, Result.toState_getReg, kgCfTailSym_g.res, RegFile.get, E.eval, BinOp.eval, rH .x25 (by decide), ha4', hnco_eq]
      · simp only [htt, Result.toState_getReg, kgCfTailSym_g.res, RegFile.get, E.eval, BinOp.eval, show th.getReg .x18 = 0x4000#64 from rfl, hnc_eq]; decide
    · rw [if_neg hg34] at hnc_eq hnco_eq
      have hne34 : BitVec.ofNat 64 g ≠ 34#64 := by
        intro e; have := congrArg BitVec.toNat e; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      have ph : th.pc = KCF_G 10 := by
        simp only [hth, Result.toState_pc, kgCfHeadSym_g.res, E.eval, CmpOp.eval, ha2',
          bne_iff_ne, ne_eq, hne34, not_false_eq_true, ↓reduceIte]; rfl
      refine ⟨th, 6, by decide, sH.of_eq (by simp [kgCfHeadSym_g.res]) (by simp [kgCfHeadSym_g.res]), ph, rH, mH, ?_, ?_, rfl, ha4'⟩
      · simp only [hth, Result.toState_getReg, kgCfHeadSym_g.res, RegFile.get, E.eval, BinOp.eval, ha4', hnco_eq]
      · simp only [hth, Result.toState_getReg, kgCfHeadSym_g.res, RegFile.get, E.eval, hnc_eq]
  have hgp1' : t1'.getReg .x3 = 0x1000#64 := (r1' .x3 (by decide)).trans hgp1
  have ha2'' : t1'.getReg .x12 = BitVec.ofNat 64 g := (r1' .x12 (by decide)).trans ha2'
  have ha4'' : t1'.getReg .x25 = KG_COEF_A_G := (r1' .x25 (by decide)).trans ha4'
  have s2 := symRun_psteps_sound kgCfBodySym_g (CodeAt.sub codeAt_g_coefs 10 21 (by decide))
    (live_take (live_coefs_sub 10 21 (by decide))) t1' p1' (by
      simp only [Result.obligsSafe, kgCfBodySym_g.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hgp1', ha4'']; decide)
  set t2 := kgCfBodySym_g.res.toState t1' with ht2
  have p2 : t2.pc = KCF_G 31 := rfl
  have r2 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x20] t1' t2 := SymState.regsPreserved rfl t1' _
  have f6 : t2.getReg .x6 = packHdr0 TAG_PRF 0 3 g 0 0 0 := by
    rw [← packHdr0_prfHt 3 g 0 (by decide) (by omega) (by decide)]
    simp only [ht2, Result.toState_getReg, kgCfBodySym_g.res, RegFile.get, E.eval, BinOp.eval, ha2'']
    rw [show (16#64 : Word).toNat % 64 = 16 from rfl, show (BitVec.ofNat 64 0 : Word) <<< 28 = 0#64 from rfl, BitVec.or_zero]
    rw [show (12288#64 ||| BitVec.ofNat 64 g <<< 16) ||| 1#64 = (1#64 ||| (BitVec.ofNat 64 3 <<< 12)) ||| BitVec.ofNat 64 g <<< 16 by
      rw [BitVec.or_comm 12288#64, BitVec.or_assoc, show (12288#64 ||| 1#64 : Word) = 1#64 ||| (BitVec.ofNat 64 3 <<< 12) by decide, BitVec.or_comm]]
  have fR : KgPrfRegs_g t2 := ⟨rfl, by simp only [ht2, Result.toState_getReg, kgCfBodySym_g.res, RegFile.get, E.eval, BinOp.eval], hgp1', rfl, hgp1'⟩
  have f9 : t2.getReg .x9 = BitVec.ofNat 64 (0x4000 + 32 * ncalls) := (r2 .x9 (by decide)).trans f9'
  have f12 : t2.getReg .x12 = 0x4000#64 := f18'
  have f18 : t2.getReg .x18 = 0x4000#64 := (r2 .x18 (by decide)).trans f18'
  have f19 : t2.getReg .x19 = 0x4200#64 := (r2 .x19 (by decide)).trans f19'
  have f20 : t2.getReg .x20 = BitVec.ofNat 64 (0x4200 + 32 * ncoefs) := by
    apply BitVec.eq_of_toNat_eq
    simp only [ht2, Result.toState_getReg, kgCfBodySym_g.res, RegFile.get, E.eval, BinOp.eval, f5',
      show KG_COEF_A_G = BitVec.ofNat 64 0x4200 from rfl, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have fB : FieldRun.PrfBuf t2 seed 0 := by
    have rd3 : ∀ (off : Word) (v : E), readMem { noAlias := true } ⟨some (.reg .x3), off⟩ kgCfBodySym_g.res.st.mem = some (v, []) →
        t2.getMem (0x1000#64 + off) = v.eval t1' := fun off v hr => by
      rw [← hgp1', ht2, Result.toState, SymState.toState_getMem]; exact readMem_sound hr t1' (by simp)
    exact ⟨rd3 8#64 (.c 0#64) rfl, (rd3 16#64 (.ld (.c 16#64)) rfl).trans ((m1' _).trans hseed1.1),
      (rd3 24#64 (.ld (.c 24#64)) rfl).trans ((m1' _).trans hseed1.2), rd3 32#64 (.c 0#64) rfl, rd3 40#64 (.c 0#64) rfl,
      rd3 48#64 (.c 0#64) rfl, rd3 56#64 (.c 0#64) rfl⟩
  have fL : t2.getMem (KG_COEF_A_G + 800#64) = KG_COEF_A_G + BitVec.ofNat 64 (32 * (ncoefs - 1)) := by
    have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.reg .x25), 800#64⟩) (ws := kgCfBodySym_g.res.st.mem) rfl t1' (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro o (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp only [Oblig.holds, Addr.eval, E.eval, hgp1', ha4''] <;> decide)
    rw [ht2, Result.toState, SymState.toState_getMem]; simp only [Addr.eval, E.eval, BinOp.eval, ha4'', f5'] at h ⊢; exact h
  have m2 : MemEqOutside [(0x1000, 0x1040), (0x4520, 0x4528)] t1' t2 := by
    refine SymState.memEqOutside t1' _ fun kv hkv m hm => ?_
    have h1 := hm _ (List.mem_cons_self ..); have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only at h1 h2
    simp only [kgCfBodySym_g.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, hgp1', ha4''] <;> rintro rfl <;> revert h1 h2 <;> decide
  unfold S2769.Scheme.coefsM
  rw [← hnc_def, ← hnco_def]
  have hR := ((kg_cf_prf_live seed g ncalls hnc_bd.2 ncalls 0 hnc_bd.1 (Nat.zero_add _) t2 p2 f6 fR f9 f12 fB).map
    (fun as => coefsOf ncoefs (joinAns as))).then_steps_var (M := 143350) (Q := fun t cs c =>
      Ret s t kgCfClob_g [(0x1000, 0x1040), (0x4000, 0x41a0), (0x4200, 0x4528), stk s 16] ∧
      CoefAt t KG_COEF_A_G cs ∧ cs.length = ncoefs ∧ Cost c 205950 ncalls) (by
    rintro t3 cs c ⟨as, ⟨p3, r3, hlen, hw, m3, rfl⟩, rfl⟩ -
    have hL : FieldRun.Lims t3 (4 * ncalls) (joinAns as) := fun j hj => by
      have h := FieldRun.joinAns_limb as (j / 4) (j % 4) (by omega) (Nat.mod_lt _ (by decide))
      have h' := hw (j / 4) (by omega) (j % 4) (Nat.mod_lt _ (by decide))
      rw [Nat.div_add_mod] at h; rw [h, ← h']; congr 2; omega
    have hX : joinAns as < 2 ^ (64 * (4 * ncalls)) := by have := FieldRun.joinAns_lt as; rwa [hlen] at this
    obtain ⟨t4, s4, p4, r4, n4, m4⟩ := kg_cf_digs_live ncalls ncoefs hnc_bd hnco_bd.2 (ncoefs - 1) 0 (joinAns as) (by omega)
      t3 p3 ((r3 .x9 (by decide)).trans f9) ((r3 .x18 (by decide)).trans f18) ((r3 .x19 (by decide)).trans f19) ((r3 .x20 (by decide)).trans f20) hX hL
    have e2_4 : t4.getReg .x2 = BitVec.ofNat 64 F := (r4 .x2 (by decide)).trans ((r3 .x2 (by decide)).trans ((r2 .x2 (by decide)).trans ((r1' .x2 (by decide)).trans e2)))
    have hfJ : fetch kgGuestImage t4 = some (.base (.JAL .x0 (BitVec.ofInt 21 804))) := by
      rw [CodeAt.fetch_at codeAt_g_coefs 54 0x3240006f#32 (by decide +kernel) t4 p4]; rfl
    have sJ := PSteps.of_jal (P := LivePC) hfJ (by rw [p4]; simpa using live_coefs_sub 54 1 (by decide) 0 (by decide))
    set t4j := (t4.setReg .x0 (t4.pc + 4#64)).setPC (t4.pc + signExtend21 (BitVec.ofInt 21 804)) with ht4j
    have r4j : ∀ r, t4j.getReg r = t4.getReg r := fun r => by rw [ht4j, MachineState.getReg_setPC]; simp [MachineState.setReg]
    have m4j : ∀ a, t4j.getMem a = t4.getMem a := fun a => by rw [ht4j, MachineState.getMem_setPC, MachineState.getMem_setReg]
    have p4j : t4j.pc = KG_PC_poly_at_g + BitVec.ofNat 64 (4 * 14) := by change t4.pc + _ = _; rw [p4]; decide
    obtain ⟨t5, s5r, p5, r5, _, e2_5, m5⟩ := rest1_poly_live t4j p4j F (by omega) (by omega) (by omega) ((r4j .x2).trans e2_4)
    have s5 : PSteps kgGuestImage LivePC t4 4 4 t5 := (sJ.trans s5r).of_eq rfl rfl
    have M41 : MemEqOutside [(0x1000, 0x1040), (0x4000, 0x41a0), (0x4200, 0x4528)] t1 t4 := fun a ha => by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
      rw [m4 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega),
          m3 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega),
          m2 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega), m1']
    have hstep_bd : (110 * (4 * ncalls) + 13) * (ncoefs - 1 + 1) + 4 ≤ 143350 := by
      split_ifs at hnc_eq hnco_eq <;> rw [hnc_eq, hnco_eq] <;> decide
    have hcyc_bd : (158 * (4 * ncalls) + 13) * (ncoefs - 1 + 1) + 4 + ncalls * 4 ≤ 205950 := by
      split_ifs at hnc_eq hnco_eq <;> rw [hnc_eq, hnco_eq] <;> decide
    refine ⟨_, _, t5, hstep_bd, s4.trans s5, ⟨?_, ?_, ?_⟩, ?_, FieldRun.coefsOf_length _ _, ?_⟩
    · rw [p5, m4j, M41 _ (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; rw [bv_ofNat_toNat_of_lt (by omega)]; omega), w1]
    · intro r hr
      by_cases h2 : r = .x2
      · subst h2; exact e2_5.trans hspF.symm
      · rw [r5 r (by revert hr h2; cases r <;> decide), r4j r, r4 r (by revert hr; cases r <;> decide),
            r3 r (by revert hr; cases r <;> decide), r2 r (by revert hr; cases r <;> decide),
            r1' r (by revert hr; cases r <;> decide), r1 r (by revert h2; cases r <;> decide)]
    · intro a ha
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, stk, hFn] at ha
      rw [m5, m4j, M41 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨ha.1, ha.2.1, ha.2.2.1⟩),
          m1 a (by simp only [List.forall_mem_singleton]; omega)]
    · refine ⟨by rw [FieldRun.coefsOf_length]; omega, by rw [FieldRun.coefsOf_length]; omega, FieldRun.coefsOf_lt _ _, fun i hi => ?_, ?_⟩
      · rw [FieldRun.coefsOf_length] at hi
        have h := n4 i (by omega)
        rw [← FieldRun.coefsOf_getD ncoefs _ i hi, Nat.zero_add, ← bv_ofNat_add] at h
        simpa only [NodeAt, m5, m4j] using h
      · have hA800 : (KG_COEF_A_G + 800#64).toNat = 0x4520 := by decide
        rw [FieldRun.coefsOf_length, m5, m4j,
            m4 _ (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, hA800]; omega),
            m3 _ (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, hA800]; omega), fL]
    · simp only [Cost, ExecCost.add, ORACLE_QUERY_RISCV_CYCLES]; constructor <;> omega)
  have hR2 := LiveSimRun.steps_then ((s1.trans sBr).trans s2) hR
  rw [map_eq_bind_pure_comp] at hR2
  have hst_tot : 2 + kbr + kgCfBodySym_g.res.steps + (5 * ncalls + 143350) ≤ 143500 := by
    have hkbs : kgCfBodySym_g.res.steps = 21 := rfl
    have hnc13 : ncalls ≤ 13 := hnc_bd.2
    clear * - hkbr hkbs hnc13; omega
  refine hR2.conseq hst_tot ?_
  rintro t cs c ⟨c', ⟨h1, h2, h3, h4⟩, -, rfl⟩ -
  refine ⟨h1, h2, h3, ?_⟩
  obtain ⟨hc1, hc2⟩ := h4
  simp only [Cost, ExecCost.add, ORACLE_QUERY_RISCV_CYCLES] at hc1 hc2 ⊢
  have hkbc : kgCfBodySym_g.res.cycles = 21 := rfl
  clear * - hkbr hkbc hc1 hc2; constructor <;> omega

/-! ## Section 3c: `run_chainKG_g` (38w @ `0x1da0`) & `run_foldKG_g` (44w @ `0x1cf0`) -/

private abbrev RCH_G (k : Nat) : Word := KG_PC_run_chain_g + BitVec.ofNat 64 (4 * k)
private abbrev RFL_G (k : Nat) : Word := KG_PC_run_fold_g + BitVec.ofNat 64 (4 * k)

private theorem live_rch_sub (off len : Nat) (h : off + len ≤ 38) :
    ∀ j < len, LivePC (RCH_G off + BitVec.ofNat 64 (4 * j)) := by
  intro j hj
  have h1 := livePC_of_range 872 38 (by decide) (by decide +kernel) (off + j) (by omega)
  have heq : RCH_G off + BitVec.ofNat 64 (4 * j) =
      BitVec.ofNat 64 (0x1000 + 4 * 872) + BitVec.ofNat 64 (4 * (off + j)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [RCH_G, KG_PC_run_chain_g, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [heq]; exact h1

private theorem live_rfl_sub (off len : Nat) (h : off + len ≤ 44) :
    ∀ j < len, LivePC (RFL_G off + BitVec.ofNat 64 (4 * j)) := by
  intro j hj
  have h1 := livePC_of_range 828 44 (by decide) (by decide +kernel) (off + j) (by omega)
  have heq : RFL_G off + BitVec.ofNat 64 (4 * j) =
      BitVec.ofNat 64 (0x1000 + 4 * 828) + BitVec.ofNat 64 (4 * (off + j)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [RFL_G, KG_PC_run_fold_g, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [heq]; exact h1

shrincs_block rcInitSym_g   := symRun { noAlias := true } ((CODE_run_chainKG_g.drop 0).take 6) (RCH_G 0) 15
shrincs_block rcMidSym_g    := symRun {} ((CODE_run_chainKG_g.drop 6).take 1) (RCH_G 6) 5
shrincs_block rcLpHeadSym_g := symRun {} ((CODE_run_chainKG_g.drop 7).take 3) (RCH_G 7) 10
shrincs_block rcLpTailSym_g := symRun {} ((CODE_run_chainKG_g.drop 10).take 1) (RCH_G 10) 5
shrincs_block rcRetSym_g    := symRun {} ((CODE_run_chainKG_g.drop 11).take 1) (RCH_G 11) 5
shrincs_block rcSetupSym_g  := symRun {} ((CODE_run_chainKG_g.drop 12).take 10) (RCH_G 12) 20
shrincs_block rcPreSym_g    := symRun { noAlias := true } ((CODE_run_chainKG_g.drop 22).take 3) (RCH_G 22) 10
shrincs_block rcPostSym_g   := symRun {} ((CODE_run_chainKG_g.drop 26).take 12) (RCH_G 26) 20

shrincs_block rfChkSym_g        := symRun {} ((CODE_run_foldKG_g.drop 0).take 3) (RFL_G 0) 10
shrincs_block rfBne19Sym_g      := symRun {} ((CODE_run_foldKG_g.drop 3).take 1) (RFL_G 3) 5
shrincs_block rfFbInitSym_g     := symRun {} ((CODE_run_foldKG_g.drop 4).take 4) (RFL_G 4) 10
shrincs_block rfFbHeadSym_g     := symRun { noAlias := true } ((CODE_run_foldKG_g.drop 8).take 5) (RFL_G 8) 12
shrincs_block rfCp4Sym_g        := symRun { noAlias := true } ((CODE_run_foldKG_g.drop 13).take 5) (RFL_G 13) 12
shrincs_block rfFbTailSym_g     := symRun {} ((CODE_run_foldKG_g.drop 18).take 4) (RFL_G 18) 10
shrincs_block rfRunInitSym_g    := symRun {} ((CODE_run_foldKG_g.drop 22).take 4) (RFL_G 22) 10
shrincs_block rfRunPtrSym_g     := symRun {} ((CODE_run_foldKG_g.drop 26).take 8) (RFL_G 26) 15
shrincs_block rfLpHeadSym_g     := symRun {} ((CODE_run_foldKG_g.drop 34).take 5) (RFL_G 34) 12
shrincs_block rfLpTailASym_g    := symRun {} ((CODE_run_foldKG_g.drop 39).take 1) (RFL_G 39) 5
shrincs_block rfLpTailWrapSym_g := symRun {} ((CODE_run_foldKG_g.drop 40).take 3) (RFL_G 40) 10
shrincs_block rfLpTailNoWrSym_g := symRun {} ((CODE_run_foldKG_g.drop 41).take 2) (RFL_G 41) 10
shrincs_block rfRetSym_g        := symRun {} ((CODE_run_foldKG_g.drop 43).take 1) (RFL_G 43) 5

private def kgFoldClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

private def kgFoldScr : List (Nat × Nat) := [(0x1000, 0x1060), (0x3600, 0x38d0)]

private theorem rc_fold_bits (a b c : Nat) (ha : a < 2) (hb : b < 2) (hc : c < 2) :
    (BitVec.ofNat 64 ((b + 2 * c) * 2 ^ 41) ||| (BitVec.ofNat 64 a <<< 40) : Word) =
      BitVec.ofNat 64 (a + 2 * b + 4 * c) <<< 40 := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> decide

private theorem rc_fold_hdr (lf c st : Nat) (x y z : Node) :
    ((BitVec.ofNat 64 ((nodeHiBit y + 2 * nodeHiBit z) * 2 ^ 41) |||
      (BitVec.ofNat 64 (nodeHiBit x) <<< 40)) ||| packHdr0 0 KIND_F_HT 3 lf c st 0 : Word) =
      packHdr0 0 KIND_F_HT 3 lf c st (hiMaskOf [x, y, z]) := by
  have hm : hiMaskOf [x, y, z] = nodeHiBit x + 2 * nodeHiBit y + 4 * nodeHiBit z := by simp [hiMaskOf]; ring
  rw [hm, rc_fold_bits _ _ _ (nodeHiBit_lt2 x) (nodeHiBit_lt2 y) (nodeHiBit_lt2 z), BitVec.or_comm]
  exact packHdr0_or_hiMask KIND_F_HT 3 lf c st _ (by have := nodeHiBit_lt2 x; have := nodeHiBit_lt2 y; have := nodeHiBit_lt2 z; omega)

private theorem wireF_eq_wireFold_zero (lf c st : Nat) (x : Node) :
    wireF 3 0 lf c st x = Fold.wireFold 3 0 lf c st x (0, 0) := by
  unfold wireF Fold.wireFold wireCircuit
  congr 1; funext w
  simp only [mkQuery, packHdr0, hiMaskOf, nodeHiBit, nodeLo0, nodeLo1, nodesPayloadWord,
    BitVec.getElem_zero, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
  by_cases hw0 : w = 0
  · simp [hw0]
  · by_cases hw1 : w = 1
    · simp [hw0, hw1]
    · simp only [hw0, hw1, ↓reduceIte]
      rcases (show (w - 2) / 2 = 0 ∨ (w - 2) / 2 = 1 ∨ (w - 2) / 2 = 2 ∨ 3 ≤ (w - 2) / 2 by omega) with h | h | h | h
      · simp [h]
      · simp [h]
      · simp [h]
      · have h1 : ([x] : List Node)[(w - 2) / 2]? = none := List.getElem?_eq_none (by simp; omega)
        have h3 : ([x, 0, 0] : List Node)[(w - 2) / 2]? = none := List.getElem?_eq_none (by simp; omega)
        rw [h1, h3]

private theorem bv_add_neg1 (n : Nat) :
    BitVec.ofNat 64 (n + 1) + (18446744073709551615#64 : Word) = BitVec.ofNat 64 n := by
  rw [show BitVec.ofNat 64 (n + 1) = BitVec.ofNat 64 n + 1#64 from (bv_ofNat_add n 1).symm,
      BitVec.add_assoc, show (1#64 : Word) + 18446744073709551615#64 = 0#64 from rfl, BitVec.add_zero]

private theorem bv_add_neg8 (a : Nat) :
    BitVec.ofNat 64 (a + 8) + (18446744073709551608#64 : Word) = BitVec.ofNat 64 a := by
  rw [show BitVec.ofNat 64 (a + 8) = BitVec.ofNat 64 a + 8#64 from (bv_ofNat_add a 8).symm,
      BitVec.add_assoc, show (8#64 : Word) + 18446744073709551608#64 = 0#64 from rfl, BitVec.add_zero]

private theorem bv_add_neg72 (a : Nat) :
    BitVec.ofNat 64 (a + 72) + (18446744073709551544#64 : Word) = BitVec.ofNat 64 a := by
  rw [show BitVec.ofNat 64 (a + 72) = BitVec.ofNat 64 a + 72#64 from (bv_ofNat_add a 72).symm,
      BitVec.add_assoc, show (72#64 : Word) + 18446744073709551544#64 = 0#64 from rfl, BitVec.add_zero]

private theorem traceM_false_eq_bind {run : Nat → Nat → Node → OracleComp HashSpec Node} :
    ∀ n st x, (traceM run false n st x >>= fun p => pure (p.1, ([] : List Node))) = traceM run false n st x
  | 0, _, _ => by simp [traceM]
  | n + 1, st, x => by
    conv_lhs => rw [traceM]
    conv_rhs => rw [traceM]
    simp only [bind_assoc, pure_bind, Bool.false_eq_true, ↓reduceIte]

private theorem traceM_false_step (run : Nat → Nat → Node → OracleComp HashSpec Node) (n st : Nat) (x : Node) :
    traceM run false (n + 1) st x =
      (run st 1 x >>= fun y => if n = 0 then pure (y, []) else traceM run false n (st + 1) y) := by
  cases n with
  | zero => simp only [traceM, ↓reduceIte, bind_assoc, pure_bind, Bool.false_eq_true]
  | succ k =>
    conv_lhs => rw [traceM]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Bool.false_eq_true]
    congr 1; funext y; exact traceM_false_eq_bind (k + 1) (st + 1) y

/-- Common `step_hash` subroutine (`RCH_G 22..37`, 16w) shared by `run_chainKG_g` and `run_foldKG_g`. -/
private theorem rc_step_hash_live (lf ch st n : Nat) (x y z : Node) (buf : Nat) (retpc : Word)
    (hbuf8 : buf % 8 = 0) (hbuflo : 0x1000 ≤ buf) (hbufhi : buf + 64 ≤ 0x38d0)
    (hbuf_in : (buf = 0x1000) ∨ (0x3608 ≤ buf ∧ buf + 64 ≤ 0x38d0))
    (hst : st < 127) (hret : retpc &&& 0xfffffffffffffffe#64 = retpc)
    (s : MachineState) (hpc : s.pc = RCH_G 22)
    (h5 : s.getReg .x5 = 0#64) (h6 : s.getReg .x6 = retpc)
    (h7 : s.getReg .x7 = 1#64 <<< 33) (h10 : s.getReg .x10 = BitVec.ofNat 64 buf)
    (h11 : s.getReg .x11 = 64#64) (h12 : s.getReg .x12 = ADDR_HOUT)
    (h13 : s.getReg .x13 = packHdr0 0 KIND_F_HT 3 lf ch st 0) (h14 : s.getReg .x14 = 135#64)
    (h16 : s.getReg .x16 = BitVec.ofNat 64 (n + 1))
    (h31 : s.getReg .x31 = packHdr0 0 KIND_F_HT 3 lf ch st (hiMaskOf [x, y, z]))
    (hnd : NodeRegs s .x28 .x29 .x30 x)
    (hm8 : s.getMem (BitVec.ofNat 64 buf + 8#64) = 0#64)
    (hm32 : s.getMem (BitVec.ofNat 64 buf + 32#64) = nodeLo0 y)
    (hm40 : s.getMem (BitVec.ofNat 64 buf + 40#64) = nodeLo1 y)
    (hm48 : s.getMem (BitVec.ofNat 64 buf + 48#64) = nodeLo0 z)
    (hm56 : s.getMem (BitVec.ofNat 64 buf + 56#64) = nodeLo1 z) :
    LiveSimRun kgGuestImage s (hQuery (Fold.wireFold 3 0 lf ch st x (y, z))) 16 (fun t ans c =>
      t.pc = retpc ∧ RegsPreserved [.x13, .x16, .x28, .x29, .x30, .x31] s t ∧
      t.getReg .x13 = packHdr0 0 KIND_F_HT 3 lf ch (st + 1) 0 ∧
      t.getReg .x16 = BitVec.ofNat 64 n ∧
      NodeRegs t .x28 .x29 .x30 (chainNodeOf ans) ∧
      MemEqOutside [(buf, buf + 32), (0x1040, 0x1060)] s t ∧
      (∀ a, (a = BitVec.ofNat 64 buf + 8#64 ∨ a = BitVec.ofNat 64 buf + 32#64 ∨
             a = BitVec.ofNat 64 buf + 40#64 ∨ a = BitVec.ofNat 64 buf + 48#64 ∨
             a = BitVec.ofNat 64 buf + 56#64) → t.getMem a = s.getMem a) ∧
      c = ⟨16, 18 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  have hMB : 0x4000 ≤ MEMORY_BYTES := by decide
  have sPre := symRun_psteps_sound rcPreSym_g (CodeAt.sub codeAt_g_run_chain 22 3 (by decide))
    (live_take (live_rch_sub 22 3 (by decide))) s hpc (by
      simp only [Result.obligsSafe, rcPreSym_g.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h10]
      refine ⟨?_, ?_, ?_⟩ <;> (apply safeAccessValid_of_nat; (simp only [wadd, wof]; omega); (simp only [wadd, wof]; omega); (left; simp only [wadd, wof, VM_LO]; omega))) (by decide +kernel)
  set t1 := rcPreSym_g.res.toState s with ht1
  have r1 : ∀ r, t1.getReg r = s.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp)
  have p1 : t1.pc = RCH_G 25 := rfl
  have hbuf_mem : ∀ a : Word, a ≠ BitVec.ofNat 64 buf → a ≠ BitVec.ofNat 64 buf + 16#64 → a ≠ BitVec.ofNat 64 buf + 24#64 →
      t1.getMem a = s.getMem a := fun a h0 h16' h24' => by
    rw [ht1, Result.toState, SymState.toState_getMem, memEval_eq_of_ne]
    intro kv hkv; simp only [rcPreSym_g.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, h10, BitVec.add_zero]
    exacts [h24', h16', h0]
  have hq0 : t1.getMem (BitVec.ofNat 64 buf) = packHdr0 0 KIND_F_HT 3 lf ch st (hiMaskOf [x, y, z]) := by
    have := FieldRun.read_reg rcPreSym_g.res.st s (RCH_G 25) .x10 0#64 (v := .reg .x31) rfl
    rw [h10, BitVec.add_zero] at this; exact this.trans h31
  have hq2 : t1.getMem (BitVec.ofNat 64 buf + 16#64) = nodeLo0 x := by
    have := FieldRun.read_reg rcPreSym_g.res.st s (RCH_G 25) .x10 16#64 (v := .reg .x28) rfl
    rw [h10] at this; exact this.trans hnd.1
  have hq3 : t1.getMem (BitVec.ofNat 64 buf + 24#64) = nodeLo1 x := by
    have := FieldRun.read_reg rcPreSym_g.res.st s (RCH_G 25) .x10 24#64 (v := .reg .x29) rfl
    rw [h10] at this; exact this.trans hnd.2.1
  have hne_off : ∀ o : Nat, (o = 8 ∨ o = 32 ∨ o = 40 ∨ o = 48 ∨ o = 56) →
      BitVec.ofNat 64 buf + BitVec.ofNat 64 o ≠ BitVec.ofNat 64 buf ∧
      BitVec.ofNat 64 buf + BitVec.ofNat 64 o ≠ BitVec.ofNat 64 buf + 16#64 ∧
      BitVec.ofNat 64 buf + BitVec.ofNat 64 o ≠ BitVec.ofNat 64 buf + 24#64 := fun o ho => by
    refine ⟨?_, ?_, ?_⟩ <;> (intro e; have := congrArg BitVec.toNat e; simp only [wadd, wof] at this; omega)
  have hf : fetch kgGuestImage t1 = some (.base .ECALL) :=
    (CodeAt.fetch_at codeAt_g_run_chain 25 0x00000073#32 (by decide +kernel) t1 p1).trans decode_ecall
  have hva : hashArgumentsValid t1 = true := hashArgumentsValid_of t1 (BitVec.ofNat 64 buf) ADDR_HOUT 1
    ((r1 _).trans h10) ((r1 _).trans h11) ((r1 _).trans h12)
    le_rfl (by rw [wof]; omega) (by rw [wof]; omega) (by decide) (by decide)
  have hsh : SafeHash t1 :=
    ⟨Or.inl (by rw [r1, h10, r1, h11, wof, show (64#64 : Word).toNat = 64 from rfl]; unfold VM_LO; omega),
     Or.inl (by rw [r1, h12]; decide)⟩
  have hq : hashInput t1 = Fold.wireFold 3 0 lf ch st x (y, z) := by
    unfold Fold.wireFold wireCircuit
    apply hashInput_eq_mkQuery t1 (BitVec.ofNat 64 buf) 1 le_rfl _ ((r1 _).trans h10) ((r1 _).trans h11)
      (by rw [wof]; omega) (by rw [wof]; omega)
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa using hq0
    · exact (hbuf_mem _ (hne_off 8 (by omega)).1 (hne_off 8 (by omega)).2.1 (hne_off 8 (by omega)).2.2).trans hm8
    · exact hq2
    · exact hq3
    · exact (hbuf_mem _ (hne_off 32 (by omega)).1 (hne_off 32 (by omega)).2.1 (hne_off 32 (by omega)).2.2).trans hm32
    · exact (hbuf_mem _ (hne_off 40 (by omega)).1 (hne_off 40 (by omega)).2.1 (hne_off 40 (by omega)).2.2).trans hm40
    · exact (hbuf_mem _ (hne_off 48 (by omega)).1 (hne_off 48 (by omega)).2.1 (hne_off 48 (by omega)).2.2).trans hm48
    · exact (hbuf_mem _ (hne_off 56 (by omega)).1 (hne_off 56 (by omega)).2.1 (hne_off 56 (by omega)).2.2).trans hm56
  clear_value t1
  refine ((LiveSimRun.steps_then sPre (LiveSimRun.of_hash (p1.symm ▸ livePC_at 897 (by decide)) hf
    ((r1 .x5).trans h5) hva hsh hq)).then_steps_var (M := 12) ?_).conseq
    (by simp [rcPreSym_g.res]) (fun _ _ _ h _ => h)
  rintro z1 ans k ⟨k', ⟨rfl, rfl⟩, -, rfl⟩ -
  have hwo := writeHash_getMem_words t1 ans
  have hwn := writeHash_getMem_ne t1 ans
  have e12 : t1.getReg .x12 = ADDR_HOUT := (r1 .x12).trans h12
  rw [e12] at hwo hwn
  have rz : ∀ r, (writeHash t1 ans).getReg r = s.getReg r := fun r => (writeHash_getReg t1 ans r).trans (r1 r)
  have pz : (writeHash t1 ans).pc = RCH_G 26 := by rw [writeHash_pc, p1]; decide
  generalize writeHash t1 ans = z1 at *
  have sPost := symRun_psteps_sound rcPostSym_g (CodeAt.sub codeAt_g_run_chain 26 12 (by decide))
    (live_take (live_rch_sub 26 12 (by decide))) z1 pz (by
      simp only [Result.obligsSafe, rcPostSym_g.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, (rz .x12).trans h12]; decide) (by decide +kernel)
  set t2 := rcPostSym_g.res.toState z1 with ht2
  have m2 : ∀ a, t2.getMem a = z1.getMem a := SymState.memEq_of_nil rfl z1 _
  have r2 : RegsPreserved [.x13, .x16, .x28, .x29, .x30, .x31] z1 t2 := SymState.regsPreserved rfl z1 _
  refine ⟨12, 15, t2, le_rfl, sPost, ?_, fun r hr => (r2 r hr).trans (rz r), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ht2, Result.toState_pc, rcPostSym_g.res, E.eval, BinOp.eval, (rz .x6).trans h6]; exact hret
  · simp only [ht2, Result.toState_getReg, rcPostSym_g.res, RegFile.get, E.eval, BinOp.eval, (rz .x13).trans h13, (rz .x7).trans h7]
    exact packHdr0_add_step _ _ _ _ _ (by omega)
  · simp only [ht2, Result.toState_getReg, rcPostSym_g.res, RegFile.get, E.eval, BinOp.eval, (rz .x16).trans h16]
    exact bv_add_neg1 n
  · have hparts := chainNodeOf_parts ans
    have e12' := (rz .x12).trans h12
    have e14' := (rz .x14).trans h14
    refine ⟨?_, ?_, ?_⟩ <;> simp only [ht2, Result.toState_getReg, rcPostSym_g.res, RegFile.get, E.eval, BinOp.eval,
      e12', e14', BitVec.add_zero, hwo.1, hwo.2.1, hwo.2.2.1, ADDR_HOUT]
    · exact hparts.1.symm
    · exact hparts.2.1.symm
    · exact hparts.2.2.symm
  · intro a ha
    have h1 := ha _ (List.mem_cons_self ..); have h2 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only at h1 h2
    rw [m2 a, hwn a (by rintro rfl; simp [ADDR_HOUT] at h2) (by rintro rfl; simp [ADDR_HOUT] at h2)
        (by rintro rfl; simp [ADDR_HOUT] at h2) (by rintro rfl; simp [ADDR_HOUT] at h2)]
    exact hbuf_mem a (by rintro rfl; rw [wof] at h1; omega)
      (by rintro rfl; simp only [wadd, wof] at h1; omega)
      (by rintro rfl; simp only [wadd, wof] at h1; omega)
  · intro a ha
    have hne_out : a ≠ ADDR_HOUT ∧ a ≠ ADDR_HOUT + 8#64 ∧ a ≠ ADDR_HOUT + 16#64 ∧ a ≠ ADDR_HOUT + 24#64 := by
      rcases ha with rfl | rfl | rfl | rfl | rfl <;>
        (refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro e; have := congrArg BitVec.toNat e; simp only [ADDR_HOUT, wadd, wof] at this; omega))
    rw [m2 a, hwn a hne_out.1 hne_out.2.1 hne_out.2.2.1 hne_out.2.2.2]
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact hbuf_mem _ (hne_off 8 (by omega)).1 (hne_off 8 (by omega)).2.1 (hne_off 8 (by omega)).2.2
    · exact hbuf_mem _ (hne_off 32 (by omega)).1 (hne_off 32 (by omega)).2.1 (hne_off 32 (by omega)).2.2
    · exact hbuf_mem _ (hne_off 40 (by omega)).1 (hne_off 40 (by omega)).2.1 (hne_off 40 (by omega)).2.2
    · exact hbuf_mem _ (hne_off 48 (by omega)).1 (hne_off 48 (by omega)).2.1 (hne_off 48 (by omega)).2.2
    · exact hbuf_mem _ (hne_off 56 (by omega)).1 (hne_off 56 (by omega)).2.1 (hne_off 56 (by omega)).2.2
  · simp only [ExecCost.add, Fold.wireFold, wireCircuit, mkQuery_blocks, rcPreSym_g.res]; rfl

/-- `run_chainKG_g` loop (`RCH_G 7..10`, `n` steps of `htChainM 3 0 lf ch`). -/
private theorem rc_chain_loop_live (lf ch : Nat) :
    ∀ n st (x : Node), 0 < n → st + n ≤ 42 → ∀ s : MachineState, s.pc = RCH_G 7 →
      s.getReg .x5 = 0#64 → s.getReg .x7 = 1#64 <<< 33 →
      s.getReg .x10 = 0x1000#64 → s.getReg .x11 = 64#64 → s.getReg .x12 = ADDR_HOUT →
      s.getReg .x13 = packHdr0 0 KIND_F_HT 3 lf ch st 0 → s.getReg .x14 = 135#64 →
      s.getReg .x16 = BitVec.ofNat 64 n → NodeRegs s .x28 .x29 .x30 x →
      s.getMem 0x1008#64 = 0#64 → s.getMem 0x1020#64 = 0#64 →
      s.getMem 0x1028#64 = 0#64 → s.getMem 0x1030#64 = 0#64 → s.getMem 0x1038#64 = 0#64 →
      LiveSimRun kgGuestImage s (traceM (htChainM 3 0 lf ch) false n st x) (20 * n) (fun t res c =>
        t.pc = RCH_G 11 ∧ RegsPreserved [.x6, .x13, .x16, .x28, .x29, .x30, .x31] s t ∧
        NodeRegs t .x28 .x29 .x30 res.1 ∧ res.2 = [] ∧
        MemEqOutside [(0x1000, 0x1060)] s t ∧
        c = ⟨20 * n, n * (22 + ORACLE_QUERY_RISCV_CYCLES), n, n⟩)
  | 0, _, _, hn, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by omega
  | n + 1, st, x, _, hst, s, hpc, h5, h7, h10, h11, h12, h13, h14, h16, hnd, hm8, hm32, hm40, hm48, hm56 => by
    have sH := symRun_psteps_sound rcLpHeadSym_g (CodeAt.sub codeAt_g_run_chain 7 3 (by decide))
      (live_take (live_rch_sub 7 3 (by decide))) s hpc trivial
    set t1 := rcLpHeadSym_g.res.toState s with ht1
    have r1 : RegsPreserved [.x6, .x31] s t1 := SymState.regsPreserved rfl s _
    have m1 : ∀ a, t1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
    have h31 : t1.getReg .x31 = packHdr0 0 KIND_F_HT 3 lf ch st (hiMaskOf [x, 0, 0]) := by
      have h0 := rc_fold_hdr lf ch st x 0 0
      rw [show nodeHiBit 0 = 0 from rfl, Nat.mul_zero, Nat.add_zero, Nat.zero_mul,
          show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.zero_or] at h0
      simp only [ht1, Result.toState_getReg, rcLpHeadSym_g.res, RegFile.get, E.eval, BinOp.eval, hnd.2.2, h13,
        show (40#64 : Word).toNat % 64 = 40 from rfl]
      exact h0
    have h6_1 : t1.getReg .x6 = RCH_G 10 := rfl
    have p1 : t1.pc = RCH_G 22 := rfl
    clear_value t1
    have hStep := rc_step_hash_live lf ch st n x 0 0 0x1000 (RCH_G 10) (by decide) le_rfl (by decide)
      (Or.inl rfl) (by omega) (by decide) t1 p1
      ((r1 .x5 (by decide)).trans h5) h6_1 ((r1 .x7 (by decide)).trans h7)
      ((r1 .x10 (by decide)).trans h10) ((r1 .x11 (by decide)).trans h11)
      ((r1 .x12 (by decide)).trans h12) ((r1 .x13 (by decide)).trans h13)
      ((r1 .x14 (by decide)).trans h14) ((r1 .x16 (by decide)).trans h16) h31
      ⟨(r1 .x28 (by decide)).trans hnd.1, (r1 .x29 (by decide)).trans hnd.2.1, (r1 .x30 (by decide)).trans hnd.2.2⟩
      ((m1 _).trans hm8) ((m1 _).trans hm32) ((m1 _).trans hm40) ((m1 _).trans hm48) ((m1 _).trans hm56)
    have hStep1 := LiveSimRun.steps_then sH hStep
    rw [← wireF_eq_wireFold_zero lf ch st x] at hStep1
    have htr : traceM (htChainM 3 0 lf ch) false (n + 1) st x =
        (hQuery (wireF 3 0 lf ch st x) >>= fun ans =>
          if n = 0 then pure (chainNodeOf ans, [])
          else traceM (htChainM 3 0 lf ch) false n (st + 1) (chainNodeOf ans)) := by
      rw [traceM_false_step]
      have h1 : htChainM 3 0 lf ch st 1 x = (hQuery (wireF 3 0 lf ch st x) >>= fun ans => pure (chainNodeOf ans)) := by
        simp [htChainM]
      rw [h1, bind_assoc]; simp only [pure_bind]
    rw [htr]
    refine (LiveSimRun.bind_flat hStep1 (m₂ := 1 + 20 * n) ?_).conseq (by simp [rcLpHeadSym_g.res]; omega) (fun _ _ _ h _ => h)
    rintro t2 ans c2 ⟨c2', ⟨p2, r2, h13_2, h16_2, hnd2, m2, hmz2, rfl⟩, -, rfl⟩ -
    have sT := symRun_psteps_sound rcLpTailSym_g (CodeAt.sub codeAt_g_run_chain 10 1 (by decide))
      (live_take (live_rch_sub 10 1 (by decide))) t2 p2 trivial
    set t3 := rcLpTailSym_g.res.toState t2 with ht3
    have r3 : ∀ r, t3.getReg r = t2.getReg r := fun r => SymState.regsPreserved (clob := []) rfl t2 _ r (by simp)
    have m3 : ∀ a, t3.getMem a = t2.getMem a := SymState.memEq_of_nil rfl t2 _
    have r13 : RegsPreserved [.x6, .x13, .x16, .x28, .x29, .x30, .x31] s t3 :=
      (r1.trans r2 (by decide) (by decide)).trans (fun r _ => r3 r) (fun _ h => h) (fun _ h => h)
    have m13 : MemEqOutside [(0x1000, 0x1060)] s t3 := fun a ha => by
      have h0 := ha _ (List.mem_cons_self ..); simp only at h0
      rw [m3 a, m2 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega), m1 a]
    cases n with
    | zero =>
      have p3 : t3.pc = RCH_G 11 := by
        simp only [ht3, Result.toState_pc, rcLpTailSym_g.res, E.eval, CmpOp.eval, h16_2]; decide
      have hPure : LiveSimRun kgGuestImage t3 (pure (chainNodeOf ans, ([] : List Node))) 0 (fun t res c =>
          t.pc = RCH_G 11 ∧ RegsPreserved [.x6, .x13, .x16, .x28, .x29, .x30, .x31] s t ∧
          NodeRegs t .x28 .x29 .x30 res.1 ∧ res.2 = [] ∧ MemEqOutside [(0x1000, 0x1060)] s t ∧
          c = ⟨0, 0, 0, 0⟩) :=
        LiveSimRun.of_pure ⟨p3, r13, ⟨(r3 .x28).trans hnd2.1, (r3 .x29).trans hnd2.2.1, (r3 .x30).trans hnd2.2.2⟩, rfl, m13, rfl⟩
      refine (LiveSimRun.steps_then sT hPure).conseq (by decide) ?_
      rintro _ _ _ ⟨c', ⟨ha, hb, hc, hd, he, rfl⟩, -, rfl⟩ -
      exact ⟨ha, hb, hc, hd, he, by simp only [ExecCost.add, rcLpHeadSym_g.res, rcLpTailSym_g.res]; rfl⟩
    | succ k =>
      have hne0 : (BitVec.ofNat 64 (k + 1) != 0#64) = true := by
        rw [bne_iff_ne]; intro e; have := congrArg BitVec.toNat e; rw [wof] at this; simp at this; omega
      have p3 : t3.pc = RCH_G 7 := by
        simp only [ht3, Result.toState_pc, rcLpTailSym_g.res, E.eval, CmpOp.eval, h16_2, hne0]; decide
      clear_value t3
      have hRec := rc_chain_loop_live lf ch (k + 1) (st + 1) (chainNodeOf ans) (by omega) (by omega) t3 p3
        ((r13 .x5 (by decide)).trans h5) ((r13 .x7 (by decide)).trans h7)
        ((r13 .x10 (by decide)).trans h10) ((r13 .x11 (by decide)).trans h11)
        ((r13 .x12 (by decide)).trans h12) ((r3 .x13).trans h13_2)
        ((r13 .x14 (by decide)).trans h14) ((r3 .x16).trans h16_2)
        ⟨(r3 .x28).trans hnd2.1, (r3 .x29).trans hnd2.2.1, (r3 .x30).trans hnd2.2.2⟩
        ((m3 _).trans ((hmz2 _ (Or.inl rfl)).trans ((m1 _).trans hm8)))
        ((m3 _).trans ((hmz2 _ (Or.inr (Or.inl rfl))).trans ((m1 _).trans hm32)))
        ((m3 _).trans ((hmz2 _ (Or.inr (Or.inr (Or.inl rfl)))).trans ((m1 _).trans hm40)))
        ((m3 _).trans ((hmz2 _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans ((m1 _).trans hm48)))
        ((m3 _).trans ((hmz2 _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).trans ((m1 _).trans hm56)))
      refine (LiveSimRun.steps_then sT hRec).conseq (by simp [rcLpTailSym_g.res]) ?_
      rintro t4 res c4 ⟨c4', ⟨p4, r4, hnd4, he4, m4, rfl⟩, -, rfl⟩ -
      refine ⟨p4, r13.trans r4 (fun _ h => h) (fun _ h => h), hnd4, he4, m13.trans m4, ?_⟩
      simp only [ExecCost.add, rcLpHeadSym_g.res, rcLpTailSym_g.res]; congr 1 <;> ring

/-- Full `run_chainKG_g` (38w @ `0x1da0`): executes `traceM (htChainM 3 0 lf ch) false 42 0 x`. -/
private theorem run_chainKG_live (lf ch : Nat) (x : Node) (retpc : Word)
    (hret : retpc &&& 0xfffffffffffffffe#64 = retpc)
    (s : MachineState) (hpc : s.pc = KG_PC_run_chain_g)
    (h1 : s.getReg .x1 = retpc) (h3 : s.getReg .x3 = 0x1000#64)
    (hnd : NodeRegs s .x10 .x11 .x12 x)
    (h13 : s.getReg .x13 = packHdr0 0 KIND_F_HT 3 lf ch 0 0) :
    LiveSimRun kgGuestImage s (traceM (htChainM 3 0 lf ch) false 42 0 x) 858 (fun t res c =>
      t.pc = retpc ∧ RegsPreserved kgFoldClob s t ∧
      NodeRegs t .x28 .x29 .x30 res.1 ∧ res.2 = [] ∧
      MemEqOutside [(0x1000, 0x1060)] s t ∧
      c = ⟨858, 942 + 42 * ORACLE_QUERY_RISCV_CYCLES, 42, 42⟩) := by
  have s0 := symRun_psteps_sound rcInitSym_g (CodeAt.sub codeAt_g_run_chain 0 6 (by decide))
    (live_take (live_rch_sub 0 6 (by decide))) s (hpc.trans (by decide)) (by
      simp only [Result.obligsSafe, rcInitSym_g.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h3]; decide) (by decide +kernel)
  set t1 := rcInitSym_g.res.toState s with ht1
  have r1 : RegsPreserved [.x31] s t1 := SymState.regsPreserved rfl s _
  have p1 : t1.pc = RCH_G 12 := rfl
  have e31 : t1.getReg .x31 = RCH_G 6 := rfl
  have m1 : MemEqOutside [(0x1000, 0x1060)] s t1 := by
    refine SymState.memEqOutside s _ fun kv hkv a ha => ?_
    have h0 := ha _ (List.mem_cons_self ..); simp only at h0
    simp only [rcInitSym_g.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, h3] <;> rintro rfl <;> revert h0 <;> decide
  have hz8 : t1.getMem 0x1008#64 = 0#64 := by
    have := FieldRun.read_reg rcInitSym_g.res.st s (RCH_G 12) .x3 8#64 (v := .c 0#64) rfl; rwa [h3] at this
  have hz32 : t1.getMem 0x1020#64 = 0#64 := by
    have := FieldRun.read_reg rcInitSym_g.res.st s (RCH_G 12) .x3 32#64 (v := .c 0#64) rfl; rwa [h3] at this
  have hz40 : t1.getMem 0x1028#64 = 0#64 := by
    have := FieldRun.read_reg rcInitSym_g.res.st s (RCH_G 12) .x3 40#64 (v := .c 0#64) rfl; rwa [h3] at this
  have hz48 : t1.getMem 0x1030#64 = 0#64 := by
    have := FieldRun.read_reg rcInitSym_g.res.st s (RCH_G 12) .x3 48#64 (v := .c 0#64) rfl; rwa [h3] at this
  have hz56 : t1.getMem 0x1038#64 = 0#64 := by
    have := FieldRun.read_reg rcInitSym_g.res.st s (RCH_G 12) .x3 56#64 (v := .c 0#64) rfl; rwa [h3] at this
  clear_value t1
  have s1 := symRun_psteps_sound rcSetupSym_g (CodeAt.sub codeAt_g_run_chain 12 10 (by decide))
    (live_take (live_rch_sub 12 10 (by decide))) t1 p1 trivial
  set t2 := rcSetupSym_g.res.toState t1 with ht2
  have r2 : RegsPreserved [.x5, .x7, .x11, .x12, .x14, .x16, .x28, .x29, .x30] t1 t2 := SymState.regsPreserved rfl t1 _
  have m2 : ∀ a, t2.getMem a = t1.getMem a := SymState.memEq_of_nil rfl t1 _
  have p2 : t2.pc = RCH_G 6 := by simp only [ht2, Result.toState_pc, rcSetupSym_g.res, E.eval, BinOp.eval, e31]; decide
  have e28 : t2.getReg .x28 = nodeLo0 x := (r1 .x10 (by decide)).trans hnd.1
  have e29 : t2.getReg .x29 = nodeLo1 x := (r1 .x11 (by decide)).trans hnd.2.1
  have e30 : t2.getReg .x30 = BitVec.ofNat 64 (nodeHiBit x) := (r1 .x12 (by decide)).trans hnd.2.2
  have e5_2 : t2.getReg .x5 = 0#64 := rfl
  have e7_2 : t2.getReg .x7 = 1#64 <<< 33 := by simp only [ht2, Result.toState_getReg, rcSetupSym_g.res, RegFile.get, E.eval, BinOp.eval]; decide
  have e11_2 : t2.getReg .x11 = 64#64 := rfl
  have e12_2 : t2.getReg .x12 = ADDR_HOUT := by simp only [ht2, Result.toState_getReg, rcSetupSym_g.res, RegFile.get, E.eval, BinOp.eval, (r1 .x3 (by decide)).trans h3]; decide
  have e14_2 : t2.getReg .x14 = 135#64 := rfl
  have e16_2 : t2.getReg .x16 = BitVec.ofNat 64 42 := rfl
  clear_value t2
  have s2 := symRun_psteps_sound rcMidSym_g (CodeAt.sub codeAt_g_run_chain 6 1 (by decide))
    (live_take (live_rch_sub 6 1 (by decide))) t2 p2 trivial
  set t3 := rcMidSym_g.res.toState t2 with ht3
  have r3 : RegsPreserved [.x10] t2 t3 := SymState.regsPreserved rfl t2 _
  have m3 : ∀ a, t3.getMem a = t2.getMem a := SymState.memEq_of_nil rfl t2 _
  have p3 : t3.pc = RCH_G 7 := rfl
  have e10_3 : t3.getReg .x10 = 0x1000#64 := (r2 .x3 (by decide)).trans ((r1 .x3 (by decide)).trans h3)
  clear_value t3
  have hLp := rc_chain_loop_live lf ch 42 0 x (by decide) (by decide) t3 p3
    ((r3 .x5 (by decide)).trans e5_2) ((r3 .x7 (by decide)).trans e7_2) e10_3
    ((r3 .x11 (by decide)).trans e11_2) ((r3 .x12 (by decide)).trans e12_2)
    ((r3 .x13 (by decide)).trans ((r2 .x13 (by decide)).trans ((r1 .x13 (by decide)).trans h13)))
    ((r3 .x14 (by decide)).trans e14_2) ((r3 .x16 (by decide)).trans e16_2)
    ⟨(r3 .x28 (by decide)).trans e28, (r3 .x29 (by decide)).trans e29, (r3 .x30 (by decide)).trans e30⟩
    ((m3 _).trans ((m2 _).trans hz8)) ((m3 _).trans ((m2 _).trans hz32))
    ((m3 _).trans ((m2 _).trans hz40)) ((m3 _).trans ((m2 _).trans hz48)) ((m3 _).trans ((m2 _).trans hz56))
  refine ((LiveSimRun.steps_then ((s0.trans s1).trans s2) hLp).then_steps_var (M := 1) ?_).conseq
    (by simp [rcInitSym_g.res, rcSetupSym_g.res, rcMidSym_g.res]) (fun _ _ _ h _ => h)
  rintro t4 res c4 ⟨c4', ⟨p4, r4, hnd4, he4, m4, rfl⟩, -, rfl⟩ -
  have sRet := symRun_psteps_sound rcRetSym_g (CodeAt.sub codeAt_g_run_chain 11 1 (by decide))
    (live_take (live_rch_sub 11 1 (by decide))) t4 p4 trivial
  have rPre : RegsPreserved kgFoldClob s t4 :=
    ((r1.trans (c := kgFoldClob) r2 (by decide) (by decide)).trans (c := kgFoldClob) r3 (fun _ h => h) (by decide)).trans (c := kgFoldClob) r4 (fun _ h => h) (by decide)
  refine ⟨1, 1, rcRetSym_g.res.toState t4, le_rfl, sRet, ?_,
    rPre.trans (SymState.regsPreserved (clob := []) rfl t4 _) (fun _ h => h) (by decide),
    hnd4, he4, fun a ha => (SymState.memEq_of_nil rfl t4 _ a).trans ((m4 a ha).trans ((m3 a).trans ((m2 a).trans (m1 a ha)))), ?_⟩
  · simp only [Result.toState_pc, rcRetSym_g.res, E.eval, BinOp.eval, (rPre .x1 (by decide)).trans h1]; exact hret
  · simp only [ExecCost.add, rcInitSym_g.res, rcSetupSym_g.res, rcMidSym_g.res, rcRetSym_g.res]; congr 1

/-- 19 chain ends stored at `0x1610 + 16*i` (`i < 19`), with `[0x1740] = [0x1748] = 0`, and top bits in `x24`. -/
private def ChainEndsAt (s : MachineState) (es : List Node) : Prop :=
  es.length = 19 ∧
  (∀ i < 19, s.getMem (BitVec.ofNat 64 (0x1610 + 16 * i)) = nodeLo0 (es.getD i 0) ∧
             s.getMem (BitVec.ofNat 64 (0x1618 + 16 * i)) = nodeLo1 (es.getD i 0)) ∧
  s.getMem 0x1740#64 = 0#64 ∧ s.getMem 0x1748#64 = 0#64 ∧
  s.getReg .x24 = BitVec.ofNat 64 (List.range 19 |>.foldl (fun acc i => acc + nodeHiBit (es.getD i 0) * 2 ^ i) 0)

/-- One 72-byte fold buffer entry at `0x3600 + 72 * p`. -/
private def FoldEntryAt (s : MachineState) (es : List Node) (p : Nat) : Prop :=
  let a := 0x3600 + 72 * p
  let y := es.getD (2 * p) 0
  let z := es.getD (2 * p + 1) 0
  s.getMem (BitVec.ofNat 64 a) = BitVec.ofNat 64 ((nodeHiBit y + 2 * nodeHiBit z) * 2 ^ 41) ∧
  s.getMem (BitVec.ofNat 64 (a + 16)) = 0#64 ∧
  s.getMem (BitVec.ofNat 64 (a + 40)) = nodeLo0 y ∧
  s.getMem (BitVec.ofNat 64 (a + 48)) = nodeLo1 y ∧
  s.getMem (BitVec.ofNat 64 (a + 56)) = nodeLo0 z ∧
  s.getMem (BitVec.ofNat 64 (a + 64)) = nodeLo1 z

private def FoldBufAt (s : MachineState) (es : List Node) : Prop :=
  ∀ p < 10, FoldEntryAt s es p

private theorem foldl_hi_lt (es : List Node) :
    ∀ k ≤ 19, (List.range k).foldl (fun acc i => acc + nodeHiBit (es.getD i 0) * 2 ^ i) 0 < 2 ^ k
  | 0, _ => by simp
  | k + 1, hk => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have ih := foldl_hi_lt es k (by omega)
    have hhi := nodeHiBit_lt2 (es.getD k 0)
    rw [Nat.pow_succ]
    rcases (show nodeHiBit (es.getD k 0) = 0 ∨ nodeHiBit (es.getD k 0) = 1 by omega) with h0 | h1
    · rw [h0]; omega
    · rw [h1]; omega

private theorem foldl_hi_bit (es : List Node) :
    ∀ k m, ((List.range k).foldl (fun acc i => acc + nodeHiBit (es.getD i 0) * 2 ^ i) 0 / 2 ^ m) % 2 =
      if m < k then nodeHiBit (es.getD m 0) else 0
  | 0, m => by simp
  | k + 1, m => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set S := (List.range k).foldl (fun acc i => acc + nodeHiBit (es.getD i 0) * 2 ^ i) 0
    have hS_lt : S < 2 ^ k := by
      have hlt : ∀ n, (List.range n).foldl (fun acc i => acc + nodeHiBit (es.getD i 0) * 2 ^ i) 0 < 2 ^ n := by
        intro n; induction n with
        | zero => simp
        | succ n ihn =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.pow_succ]
          have hhi := nodeHiBit_lt2 (es.getD n 0)
          rcases (show nodeHiBit (es.getD n 0) = 0 ∨ nodeHiBit (es.getD n 0) = 1 by omega) with h0 | h1
          · rw [h0]; omega
          · rw [h1]; omega
      exact hlt k
    have hbk := nodeHiBit_lt2 (es.getD k 0)
    by_cases hmk : m = k
    · subst hmk; rw [if_pos (by omega)]
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos m), Nat.div_eq_of_lt hS_lt, Nat.zero_add, Nat.mod_eq_of_lt hbk]
    · by_cases hlt : m < k
      · rw [if_pos (by omega)]
        have hpow : 2 ^ k = 2 ^ (k - m) * 2 ^ m := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
        obtain ⟨d, hd⟩ : ∃ d, k - m = d + 1 := ⟨k - m - 1, by omega⟩
        rw [hpow, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos m), hd, Nat.pow_succ,
            ← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.add_mul_mod_self_left]
        have := foldl_hi_bit es k m; rwa [if_pos hlt] at this
      · rw [if_neg (by omega)]
        have hsum_lt : S + nodeHiBit (es.getD k 0) * 2 ^ k < 2 ^ m := by
          refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide) (by omega : k + 1 ≤ m))
          rw [Nat.pow_succ]
          rcases (show nodeHiBit (es.getD k 0) = 0 ∨ nodeHiBit (es.getD k 0) = 1 by omega) with h0 | h1
          · rw [h0]; omega
          · rw [h1]; omega
        rw [Nat.div_eq_of_lt hsum_lt]

private theorem foldl_hi_div (es : List Node) (hlen : es.length = 19) (p : Nat) (hp : p < 10) :
    ((List.range 19).foldl (fun acc i => acc + nodeHiBit (es.getD i 0) * 2 ^ i) 0 / 2 ^ (2 * p)) % 4 =
      nodeHiBit (es.getD (2 * p) 0) + 2 * nodeHiBit (es.getD (2 * p + 1) 0) := by
  set V := (List.range 19).foldl (fun acc i => acc + nodeHiBit (es.getD i 0) * 2 ^ i) 0
  have hb0 : (V / 2 ^ (2 * p)) % 2 = nodeHiBit (es.getD (2 * p) 0) := by
    have := foldl_hi_bit es 19 (2 * p); rwa [if_pos (by omega)] at this
  have hb1 : (V / 2 ^ (2 * p) / 2) % 2 = nodeHiBit (es.getD (2 * p + 1) 0) := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
    have := foldl_hi_bit es 19 (2 * p + 1)
    by_cases h19 : 2 * p + 1 < 19
    · rwa [if_pos h19] at this
    · rw [if_neg h19] at this
      have hget : es.getD (2 * p + 1) 0 = 0 := by
        simp [List.getD, List.getElem?_eq_none (by omega : es.length ≤ 2 * p + 1)]
      rw [hget]; exact this
  omega

/-- Copy 4 qwords loop (`RFL_G 13..17`, 4 iterations = 20 steps). -/
private theorem rf_cp4_live (src dst : Nat) (hsrc : src % 8 = 0 ∧ 0x1000 ≤ src ∧ src + 32 ≤ 0x1140)
    (hdst : dst % 8 = 0 ∧ 0x3000 ≤ dst ∧ dst + 32 ≤ 0x32c8) :
    ∀ k j, j + k = 4 → 0 < k → ∀ s : MachineState, s.pc = RFL_G 13 →
      s.getReg .x28 = BitVec.ofNat 64 (src + 8 * j) →
      s.getReg .x7 = BitVec.ofNat 64 (dst + 8 * j) →
      s.getReg .x17 = BitVec.ofNat 64 (src + 32) →
      ∃ t, PSteps kgGuestImage LivePC s (5 * k) (5 * k) t ∧ t.pc = RFL_G 18 ∧
        RegsPreserved [.x7, .x28, .x31] s t ∧
        t.getReg .x28 = BitVec.ofNat 64 (src + 32) ∧ t.getReg .x7 = BitVec.ofNat 64 (dst + 32) ∧
        (∀ i, j ≤ i → i < 4 → t.getMem (BitVec.ofNat 64 (dst + 1576 + 8 * i)) = s.getMem (BitVec.ofNat 64 (src + 1552 + 8 * i))) ∧
        MemEqOutside [(dst + 1576 + 8 * j, dst + 1576 + 32)] s t
  | 0, _, _, hk, _, _, _, _, _ => by omega
  | k + 1, j, hj, _, s, hpc, h28, h7, h17 => by
    have hMB : 0x4000 ≤ MEMORY_BYTES := by decide
    have s1 := symRun_psteps_sound rfCp4Sym_g (CodeAt.sub codeAt_g_run_fold 13 5 (by decide))
      (live_take (live_rfl_sub 13 5 (by decide))) s hpc (by
        simp only [Result.obligsSafe, rfCp4Sym_g.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h28, h7]
        refine ⟨?_, ?_⟩ <;> (apply safeAccessValid_of_nat; (simp only [wadd, wof]; omega); (simp only [wadd, wof]; omega); (left; simp only [wadd, wof, VM_LO]; omega))) (by decide +kernel)
    set t1 := rfCp4Sym_g.res.toState s with ht1
    have r1 : RegsPreserved [.x7, .x28, .x31] s t1 := SymState.regsPreserved rfl s _
    have e28 : t1.getReg .x28 = BitVec.ofNat 64 (src + 8 * (j + 1)) := by
      simp only [ht1, Result.toState_getReg, rfCp4Sym_g.res, RegFile.get, E.eval, BinOp.eval, h28]
      apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
    have e7 : t1.getReg .x7 = BitVec.ofNat 64 (dst + 8 * (j + 1)) := by
      simp only [ht1, Result.toState_getReg, rfCp4Sym_g.res, RegFile.get, E.eval, BinOp.eval, h7]
      apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
    have hw1 : t1.getMem (BitVec.ofNat 64 (dst + 1576 + 8 * j)) = s.getMem (BitVec.ofNat 64 (src + 1552 + 8 * j)) := by
      have ha_d : BitVec.ofNat 64 (dst + 8 * j) + 1576#64 = BitVec.ofNat 64 (dst + 1576 + 8 * j) := by
        apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
      have ha_s : BitVec.ofNat 64 (src + 8 * j) + 1552#64 = BitVec.ofNat 64 (src + 1552 + 8 * j) := by
        apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
      rw [← ha_d, ht1, Result.toState, SymState.toState_getMem]
      simp only [rfCp4Sym_g.res, memEval, Addr.eval, E.eval, BinOp.eval, h7, h28, ha_s, ↓reduceIte]
    have hm1 : ∀ a, a ≠ BitVec.ofNat 64 (dst + 1576 + 8 * j) → t1.getMem a = s.getMem a := fun a ha => by
      rw [ht1, Result.toState, SymState.toState_getMem, memEval_eq_of_ne]
      intro kv hkv; simp only [rfCp4Sym_g.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      subst hkv; simp only [Addr.eval, E.eval, h7]
      have ha_d : BitVec.ofNat 64 (dst + 8 * j) + 1576#64 = BitVec.ofNat 64 (dst + 1576 + 8 * j) := by
        apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
      rwa [ha_d]
    cases k with
    | zero =>
      have hj3 : j = 3 := by omega
      have p1 : t1.pc = RFL_G 18 := by
        have hEq : BitVec.ofNat 64 (src + 8 * j) + 8#64 = BitVec.ofNat 64 (src + 32) := by
          apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
        simp only [ht1, Result.toState_pc, rfCp4Sym_g.res, E.eval, BinOp.eval, CmpOp.eval, h28, h17, hEq, bne_self_eq_false]; decide
      refine ⟨t1, s1.of_eq (by simp [rfCp4Sym_g.res]) (by simp [rfCp4Sym_g.res]), p1, r1,
        by rw [e28, show 8 * (j + 1) = 32 by omega], by rw [e7, show 8 * (j + 1) = 32 by omega],
        fun i hi1 hi2 => by obtain rfl : i = j := (by omega); exact hw1,
        fun a ha => hm1 a (by rintro rfl; have h0 := ha _ (List.mem_cons_self ..); simp only [wof] at h0; omega)⟩
    | succ k' =>
      have hne : (BitVec.ofNat 64 (src + 8 * j) + 8#64 != BitVec.ofNat 64 (src + 32)) = true := by
        rw [bne_iff_ne]; intro e; have := congrArg BitVec.toNat e; simp only [wadd, wof] at this; omega
      have p1 : t1.pc = RFL_G 13 := by
        simp only [ht1, Result.toState_pc, rfCp4Sym_g.res, E.eval, BinOp.eval, CmpOp.eval, h28, h17, hne]; decide
      clear_value t1
      obtain ⟨t2, s2, p2, r2, e28', e7', hw2, hm2⟩ := rf_cp4_live src dst hsrc hdst (k' + 1) (j + 1) (by omega) (by omega)
        t1 p1 e28 e7 ((r1 .x17 (by decide)).trans h17)
      refine ⟨t2, (s1.trans s2).of_eq (by simp [rfCp4Sym_g.res]; omega) (by simp [rfCp4Sym_g.res]; omega), p2,
        r1.trans r2 (fun _ h => h) (fun _ h => h), e28', e7', fun i hi1 hi2 => ?_, fun a ha => ?_⟩
      · by_cases hij : i = j
        · subst hij
          exact (hm2 _ (by simp only [List.forall_mem_singleton, wof]; omega)).trans hw1
        · exact (hw2 i (by omega) hi2).trans (hm1 _ (by intro e; have := congrArg BitVec.toNat e; simp only [wof] at this; omega))
      · have h0 := ha _ (List.mem_cons_self ..); simp only at h0
        rw [hm2 a (by simp only [List.forall_mem_singleton]; omega),
            hm1 a (by rintro rfl; rw [wof] at h0; omega)]

/-- Outer fold-buffer build loop (`RFL_G 8..21`, 10 entries at `0x3600 + 72*p`). -/
private theorem rf_fb_loop_live (es : List Node) (hce_len : es.length = 19) :
    ∀ k p, p + k = 10 → 0 < k → ∀ s : MachineState, s.pc = RFL_G 8 →
      s.getReg .x28 = BitVec.ofNat 64 (0x1000 + 32 * p) →
      s.getReg .x7 = BitVec.ofNat 64 (0x3000 + 72 * p) →
      s.getReg .x30 = BitVec.ofNat 64 ((List.range 19).foldl (fun acc i => acc + nodeHiBit (es.getD i 0) * 2 ^ i) 0 / 2 ^ (2 * p)) →
      s.getReg .x29 = BitVec.ofNat 64 k →
      (∀ i < 19, s.getMem (BitVec.ofNat 64 (0x1610 + 16 * i)) = nodeLo0 (es.getD i 0) ∧
                 s.getMem (BitVec.ofNat 64 (0x1618 + 16 * i)) = nodeLo1 (es.getD i 0)) →
      s.getMem 0x1740#64 = 0#64 → s.getMem 0x1748#64 = 0#64 →
      ∃ t, PSteps kgGuestImage LivePC s (29 * k) (29 * k) t ∧ t.pc = RFL_G 22 ∧
        RegsPreserved [.x7, .x17, .x28, .x29, .x30, .x31] s t ∧
        (∀ q, p ≤ q → q < 10 → FoldEntryAt t es q) ∧
        MemEqOutside [(0x3600 + 72 * p, 0x3600 + 720)] s t := by
  intro k
  induction k with
  | zero => intro _ _ hk; omega
  | succ k ih =>
    intro p hp _ s hpc h28 h7 h30 h29 hes hz0 hz1
    have hMB : MEMORY_BYTES = 0x1000000 := rfl
    have hA0 : BitVec.ofNat 64 (0x3000 + 72 * p) + 1536#64 = BitVec.ofNat 64 (0x3600 + 72 * p) := by
      apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
    have hA16 : BitVec.ofNat 64 (0x3000 + 72 * p) + 1552#64 = BitVec.ofNat 64 (0x3600 + 72 * p + 16) := by
      apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
    have sH := symRun_psteps_sound rfFbHeadSym_g (CodeAt.sub codeAt_g_run_fold 8 5 (by decide))
      (live_take (live_rfl_sub 8 5 (by decide))) s hpc (by
        simp only [Result.obligsSafe, rfFbHeadSym_g.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h7, hA0, hA16]
        refine ⟨?_, ?_⟩ <;> (apply safeAccessValid_of_nat; (rw [bv_ofNat_toNat_of_lt (by omega)]; omega); (rw [bv_ofNat_toNat_of_lt (by omega)]; omega); (left; rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega))) (by decide +kernel)
    set t1 := rfFbHeadSym_g.res.toState s with ht1
    have r1 : RegsPreserved [.x17, .x31] s t1 := SymState.regsPreserved rfl s _
    have p1 : t1.pc = RFL_G 13 := rfl
    have e17 : t1.getReg .x17 = BitVec.ofNat 64 (0x1000 + 32 * p + 32) := by
      simp only [ht1, Result.toState_getReg, rfFbHeadSym_g.res, RegFile.get, E.eval, BinOp.eval, h28]
      apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
    have hw_hi : t1.getMem (BitVec.ofNat 64 (0x3600 + 72 * p)) =
        BitVec.ofNat 64 ((nodeHiBit (es.getD (2 * p) 0) + 2 * nodeHiBit (es.getD (2 * p + 1) 0)) * 2 ^ 41) := by
      have hV_lt := foldl_hi_lt es 19 le_rfl
      have hdiv_lt : (List.range 19).foldl (fun acc i => acc + nodeHiBit (es.getD i 0) * 2 ^ i) 0 / 2 ^ (2 * p) < 2 ^ 64 :=
        lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans hV_lt (by decide))
      have hand : (s.getReg .x30 &&& 3#64) <<< (41 : Nat) =
          BitVec.ofNat 64 ((nodeHiBit (es.getD (2 * p) 0) + 2 * nodeHiBit (es.getD (2 * p + 1) 0)) * 2 ^ 41) := by
        rw [h30]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_shiftLeft, BitVec.toNat_and, bv_ofNat_toNat_of_lt hdiv_lt,
            show (3#64 : Word).toNat = 3 from rfl, Nat.and_two_pow_sub_one_eq_mod _ 2,
            foldl_hi_div es hce_len p (by omega), Nat.shiftLeft_eq,
            bv_ofNat_toNat_of_lt (by have := nodeHiBit_lt2 (es.getD (2 * p) 0); have := nodeHiBit_lt2 (es.getD (2 * p + 1) 0); omega)]
        have := nodeHiBit_lt2 (es.getD (2 * p) 0); have := nodeHiBit_lt2 (es.getD (2 * p + 1) 0)
        rw [Nat.mod_eq_of_lt (by omega)]
      have hne : BitVec.ofNat 64 (0x3600 + 72 * p) ≠ BitVec.ofNat 64 (0x3600 + 72 * p + 16) := by
        intro e; have := congrArg BitVec.toNat e; simp only [wof] at this; omega
      rw [ht1, Result.toState, SymState.toState_getMem]
      simp only [rfFbHeadSym_g.res, memEval, Addr.eval, E.eval, BinOp.eval, h7, hA16, hA0, hne, ↓reduceIte]
      exact hand
    have hw_tr : t1.getMem (BitVec.ofNat 64 (0x3600 + 72 * p + 16)) = 0#64 := by
      rw [ht1, Result.toState, SymState.toState_getMem]
      simp only [rfFbHeadSym_g.res, memEval, Addr.eval, E.eval, h7, hA16, ↓reduceIte]
    have hm1 : MemEqOutside [(0x3600 + 72 * p, 0x3600 + 72 * p + 24)] s t1 := by
      refine SymState.memEqOutside s _ fun kv hkv a ha => ?_
      have h0 := ha _ (List.mem_cons_self ..); simp only at h0
      simp only [rfFbHeadSym_g.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl <;> simp only [Addr.eval, E.eval, h7, hA16, hA0] <;> rintro rfl <;> (rw [wof] at h0; omega)
    clear_value t1
    obtain ⟨t2, sC, p2, r2, e28_2, e7_2, hwC, hmC⟩ := rf_cp4_live (0x1000 + 32 * p) (0x3000 + 72 * p)
      (by omega) (by omega) 4 0 rfl (by decide) t1 p1
      ((r1 .x28 (by decide)).trans h28) ((r1 .x7 (by decide)).trans h7) e17
    have sT := symRun_psteps_sound rfFbTailSym_g (CodeAt.sub codeAt_g_run_fold 18 4 (by decide))
      (live_take (live_rfl_sub 18 4 (by decide))) t2 p2 trivial
    set t3 := rfFbTailSym_g.res.toState t2 with ht3
    have r3 : RegsPreserved [.x7, .x29, .x30] t2 t3 := SymState.regsPreserved rfl t2 _
    have m3 : ∀ a, t3.getMem a = t2.getMem a := SymState.memEq_of_nil rfl t2 _
    have r13 : RegsPreserved [.x7, .x17, .x28, .x29, .x30, .x31] s t3 :=
      (r1.trans (c := [.x7, .x17, .x28, .x29, .x30, .x31]) r2 (by decide) (by decide)).trans (c := [.x7, .x17, .x28, .x29, .x30, .x31]) r3 (fun _ h => h) (by decide)
    have hm13 : MemEqOutside [(0x3600 + 72 * p, 0x3600 + 72 * (p + 1))] s t3 := fun a ha => by
      have h0 := ha _ (List.mem_cons_self ..); simp only at h0
      rw [m3 a, hmC a (by simp only [List.forall_mem_singleton]; omega),
          hm1 a (by simp only [List.forall_mem_singleton]; omega)]
    have hEntry : FoldEntryAt t3 es p := by
      have hcp : ∀ i < 4, t3.getMem (BitVec.ofNat 64 (0x3600 + 72 * p + 40 + 8 * i)) =
          s.getMem (BitVec.ofNat 64 (0x1610 + 32 * p + 8 * i)) := fun i hi => by
        rw [m3, show 0x3600 + 72 * p + 40 + 8 * i = 0x3000 + 72 * p + 1576 + 8 * i by omega,
            hwC i (by omega) hi,
            hm1 _ (by simp only [List.forall_mem_singleton]; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
        congr 2; omega
      have h0 := hcp 0 (by decide); have h1 := hcp 1 (by decide); have h2 := hcp 2 (by decide); have h3 := hcp 3 (by decide)
      have hy := hes (2 * p) (by omega)
      have hz_pair : s.getMem (BitVec.ofNat 64 (0x1610 + 32 * p + 16)) = nodeLo0 (es.getD (2 * p + 1) 0) ∧
                     s.getMem (BitVec.ofNat 64 (0x1610 + 32 * p + 24)) = nodeLo1 (es.getD (2 * p + 1) 0) := by
        by_cases h19 : 2 * p + 1 < 19
        · simpa [show 0x1610 + 16 * (2 * p + 1) = 0x1610 + 32 * p + 16 by omega,
                 show 0x1618 + 16 * (2 * p + 1) = 0x1610 + 32 * p + 24 by omega] using hes (2 * p + 1) h19
        · have hp9 : p = 9 := by omega
          subst hp9
          have hget : es.getD 19 0 = 0 := by simp [List.getD, List.getElem?_eq_none (by omega : es.length ≤ 19)]
          rw [hget]; exact ⟨hz0, hz1⟩
      refine ⟨(m3 _).trans ((hmC _ (by simp only [List.forall_mem_singleton, wof]; omega)).trans hw_hi),
              (m3 _).trans ((hmC _ (by simp only [List.forall_mem_singleton, wof]; omega)).trans hw_tr),
              h0.trans (by simpa [show 0x1610 + 16 * (2 * p) = 0x1610 + 32 * p + 8 * 0 by omega] using hy.1),
              h1.trans (by simpa [show 0x1618 + 16 * (2 * p) = 0x1610 + 32 * p + 8 * 1 by omega] using hy.2),
              h2.trans hz_pair.1, h3.trans hz_pair.2⟩
    have e29_2 : t2.getReg .x29 = BitVec.ofNat 64 (k + 1) := (r2 .x29 (by decide)).trans ((r1 .x29 (by decide)).trans h29)
    have e30_2 : t2.getReg .x30 = BitVec.ofNat 64 ((List.range 19).foldl (fun acc i => acc + nodeHiBit (es.getD i 0) * 2 ^ i) 0 / 2 ^ (2 * p)) :=
      (r2 .x30 (by decide)).trans ((r1 .x30 (by decide)).trans h30)
    cases k with
    | zero =>
      have p3 : t3.pc = RFL_G 22 := by
        simp only [ht3, Result.toState_pc, rfFbTailSym_g.res, E.eval, BinOp.eval, CmpOp.eval, e29_2, bv_add_neg1 0]; decide
      clear_value t3
      refine ⟨t3, ((sH.trans sC).trans sT).of_eq (by simp [rfFbHeadSym_g.res, rfFbTailSym_g.res]) (by simp [rfFbHeadSym_g.res, rfFbTailSym_g.res]),
        p3, r13, fun q hq1 hq2 => by obtain rfl : q = p := (by omega); exact hEntry,
        fun a ha => hm13 a (by have h0 := ha _ (List.mem_cons_self ..); simp only [List.forall_mem_singleton] at h0 ⊢; omega)⟩
    | succ k' =>
      have hne : (BitVec.ofNat 64 (k' + 2) + 18446744073709551615#64 != 0#64) = true := by
        rw [bv_add_neg1 (k' + 1), bne_iff_ne]; intro e; have := congrArg BitVec.toNat e; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this
      have p3 : t3.pc = RFL_G 8 := by
        simp only [ht3, Result.toState_pc, rfFbTailSym_g.res, E.eval, BinOp.eval, CmpOp.eval, e29_2, hne]; decide
      have e28_3 : t3.getReg .x28 = BitVec.ofNat 64 (0x1000 + 32 * (p + 1)) := by
        rw [r3 .x28 (by decide), e28_2]; congr 1
      have e7_3 : t3.getReg .x7 = BitVec.ofNat 64 (0x3000 + 72 * (p + 1)) := by
        simp only [ht3, Result.toState_getReg, rfFbTailSym_g.res, RegFile.get, E.eval, BinOp.eval, e7_2]
        rw [show (40#64 : Word) = BitVec.ofNat 64 40 from rfl, bv_ofNat_add]; congr 1
      have e30_3 : t3.getReg .x30 = BitVec.ofNat 64 ((List.range 19).foldl (fun acc i => acc + nodeHiBit (es.getD i 0) * 2 ^ i) 0 / 2 ^ (2 * (p + 1))) := by
        simp only [ht3, Result.toState_getReg, rfFbTailSym_g.res, RegFile.get, E.eval, BinOp.eval, e30_2]
        have hV_lt := foldl_hi_lt es 19 le_rfl
        have hdiv_lt : (List.range 19).foldl (fun acc i => acc + nodeHiBit (es.getD i 0) * 2 ^ i) 0 / 2 ^ (2 * p) < 2 ^ 64 :=
          lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans hV_lt (by decide))
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt hdiv_lt,
            bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans hV_lt (by decide))),
            show (2#64 : Word).toNat % 64 = 2 from rfl, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add]
        congr 2
      have e29_3 : t3.getReg .x29 = BitVec.ofNat 64 (k' + 1) := by
        simp only [ht3, Result.toState_getReg, rfFbTailSym_g.res, RegFile.get, E.eval, BinOp.eval, e29_2]
        exact bv_add_neg1 (k' + 1)
      clear_value t3
      obtain ⟨t4, s4, p4, r4, hEnt4, hm4⟩ := ih (p + 1) (by omega) (by omega)
        t3 p3 e28_3 e7_3 e30_3 e29_3
        (fun i hi => ⟨(hm13 _ (by simp only [List.forall_mem_singleton]; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hes i hi).1,
                      (hm13 _ (by simp only [List.forall_mem_singleton]; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hes i hi).2⟩)
        ((hm13 _ (by simp only [List.forall_mem_singleton, show (0x1740#64 : Word).toNat = 0x1740 from rfl]; omega)).trans hz0)
        ((hm13 _ (by simp only [List.forall_mem_singleton, show (0x1748#64 : Word).toNat = 0x1748 from rfl]; omega)).trans hz1)
      refine ⟨t4, (((sH.trans sC).trans sT).trans s4).of_eq (by simp [rfFbHeadSym_g.res, rfFbTailSym_g.res]; omega)
        (by simp [rfFbHeadSym_g.res, rfFbTailSym_g.res]; omega), p4, r13.trans r4 (fun _ h => h) (fun _ h => h),
        fun q hq1 hq2 => ?_, fun a ha => ?_⟩
      · by_cases hqp : q = p
        · subst hqp
          have hkeep : ∀ off ≤ 64, t4.getMem (BitVec.ofNat 64 (0x3600 + 72 * q + off)) = t3.getMem (BitVec.ofNat 64 (0x3600 + 72 * q + off)) :=
            fun off hoff => hm4 _ (by simp only [List.forall_mem_singleton, wof]; omega)
          exact ⟨(hkeep 0 (by omega)).trans hEntry.1, (hkeep 16 (by omega)).trans hEntry.2.1,
                 (hkeep 40 (by omega)).trans hEntry.2.2.1, (hkeep 48 (by omega)).trans hEntry.2.2.2.1,
                 (hkeep 56 (by omega)).trans hEntry.2.2.2.2.1, (hkeep 64 (by omega)).trans hEntry.2.2.2.2.2⟩
        · exact hEnt4 q (by omega) hq2
      · have h0 := ha _ (List.mem_cons_self ..); simp only at h0
        rw [hm4 a (by simp only [List.forall_mem_singleton]; omega),
            hm13 a (by simp only [List.forall_mem_singleton]; omega)]

private theorem foldIx_step_wrap (ch st : Nat) (hch : 19 ≤ ch ∧ ch < 22) (hst : st < 41) :
    Fold.foldIx 3 ch (st + 1) = if Fold.foldIx 3 ch st = 0 then 9 else Fold.foldIx 3 ch st - 1 := by
  have : ∀ c < 22, 19 ≤ c → ∀ s < 41, Fold.foldIx 3 c (s + 1) = if Fold.foldIx 3 c s = 0 then 9 else Fold.foldIx 3 c s - 1 := by
    decide +kernel
  exact this ch hch.2 hch.1 st hst

private theorem foldIx_init_eq (ch : Nat) (hch : 19 ≤ ch ∧ ch < 22) :
    (3 * ch + 34) % 10 = Fold.foldIx 3 ch 0 := by
  have : ∀ c < 22, 19 ≤ c → (3 * c + 34) % 10 = Fold.foldIx 3 c 0 := by decide +kernel
  exact this ch hch.2 hch.1

private theorem inChain_chainNodeOf_69 (ans : BitVec 256) : InChain (S2769.chainNodeOf ans) := by
  show (S2769.chainNodeOf ans).toNat < S2769.CHAIN_RADIX
  unfold S2769.chainNodeOf S2769.CHAIN_RADIX S2769.HI_A
  rw [BitVec.toNat_ofNat]
  have hlo : (BitVec.extractLsb' 0 121 ans).toNat < 2 ^ 121 := (BitVec.extractLsb' 0 121 ans).isLt
  have hhi : (BitVec.extractLsb' 128 64 ans).toNat % 135 < 135 := Nat.mod_lt _ (by decide)
  have hsum : (BitVec.extractLsb' 0 121 ans).toNat + (BitVec.extractLsb' 128 64 ans).toNat % 135 * 2 ^ 121 < 135 * 2 ^ 121 := by
    have hmul : (BitVec.extractLsb' 128 64 ans).toNat % 135 * 2 ^ 121 ≤ 134 * 2 ^ 121 :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  rw [Nat.mod_eq_of_lt (lt_trans hsum (by decide : 135 * 2 ^ 121 < 2 ^ 129))]
  exact hsum

/-- Absorbing chain loop (`RFL_G 34..42`, `n` steps of `foldChainM 3 0 lf ch es`). -/
private theorem rf_fold_loop_live (lf ch : Nat) (es : List Node) (hch : 19 ≤ ch ∧ ch < 22) :
    ∀ n st (x : Node), 0 < n → st + n ≤ 42 → ∀ s : MachineState, s.pc = RFL_G 34 →
      s.getReg .x5 = 0#64 → s.getReg .x7 = 1#64 <<< 33 →
      s.getReg .x10 = BitVec.ofNat 64 (0x3608 + 72 * Fold.foldIx 3 ch st) →
      s.getReg .x11 = 64#64 → s.getReg .x12 = ADDR_HOUT →
      s.getReg .x13 = packHdr0 0 KIND_F_HT 3 lf ch st 0 → s.getReg .x14 = 135#64 →
      s.getReg .x15 = 720#64 → s.getReg .x16 = BitVec.ofNat 64 n → s.getReg .x17 = 0x3608#64 →
      NodeRegs s .x28 .x29 .x30 x → FoldBufAt s es →
      LiveSimRun kgGuestImage s (traceM (foldChainM 3 0 lf ch es) false n st x) (25 * n) (fun t res c =>
        t.pc = RFL_G 43 ∧ RegsPreserved [.x6, .x10, .x13, .x16, .x28, .x29, .x30, .x31] s t ∧
        NodeRegs t .x28 .x29 .x30 res.1 ∧ InChain res.1 ∧ res.2 = [] ∧ FoldBufAt t es ∧
        MemEqOutside kgFoldScr s t ∧
        Cost c (27 * n) n)
  | 0, _, _, hn, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by omega
  | n + 1, st, x, _, hst, s, hpc, h5, h7, h10, h11, h12, h13, h14, h15, h16, h17, hnd, hfb => by
    set p := Fold.foldIx 3 ch st with hp_def
    have hp_lt : p < 10 := Nat.mod_lt _ (by decide)
    have hMB : MEMORY_BYTES = 0x1000000 := rfl
    have hE := hfb p hp_lt
    have hA_m8 : BitVec.ofNat 64 (0x3608 + 72 * p) + 18446744073709551608#64 = BitVec.ofNat 64 (0x3600 + 72 * p) := by
      rw [show 0x3608 + 72 * p = (0x3600 + 72 * p) + 8 by omega]; exact bv_add_neg8 (0x3600 + 72 * p)
    have sH := symRun_psteps_sound rfLpHeadSym_g (CodeAt.sub codeAt_g_run_fold 34 5 (by decide))
      (live_take (live_rfl_sub 34 5 (by decide))) s hpc (by
        simp only [Result.obligsSafe, rfLpHeadSym_g.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h10, hA_m8]
        apply safeAccessValid_of_nat; (rw [bv_ofNat_toNat_of_lt (by omega)]; omega); (rw [bv_ofNat_toNat_of_lt (by omega)]; omega); (left; rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega)) (by decide +kernel)
    set t1 := rfLpHeadSym_g.res.toState s with ht1
    have r1 : RegsPreserved [.x6, .x31] s t1 := SymState.regsPreserved rfl s _
    have m1 : ∀ a, t1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
    have h31 : t1.getReg .x31 = packHdr0 0 KIND_F_HT 3 lf ch st (hiMaskOf [x, es.getD (2 * p) 0, es.getD (2 * p + 1) 0]) := by
      simp only [ht1, Result.toState_getReg, rfLpHeadSym_g.res, RegFile.get, E.eval, BinOp.eval, h10, hA_m8, hE.1, hnd.2.2, h13]
      exact rc_fold_hdr lf ch st x (es.getD (2 * p) 0) (es.getD (2 * p + 1) 0)
    have h6_1 : t1.getReg .x6 = RFL_G 39 := rfl
    have p1 : t1.pc = RCH_G 22 := rfl
    clear_value t1
    have hO : ∀ o : Nat, BitVec.ofNat 64 (0x3608 + 72 * p) + BitVec.ofNat 64 o = BitVec.ofNat 64 (0x3600 + 72 * p + (o + 8)) := fun o => by
      apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
    have hStep := rc_step_hash_live lf ch st n x (es.getD (2 * p) 0) (es.getD (2 * p + 1) 0) (0x3608 + 72 * p) (RFL_G 39)
      (by omega) (by omega) (by omega) (Or.inr (by omega)) (by omega) (by decide) t1 p1
      ((r1 .x5 (by decide)).trans h5) h6_1 ((r1 .x7 (by decide)).trans h7)
      ((r1 .x10 (by decide)).trans h10) ((r1 .x11 (by decide)).trans h11)
      ((r1 .x12 (by decide)).trans h12) ((r1 .x13 (by decide)).trans h13)
      ((r1 .x14 (by decide)).trans h14) ((r1 .x16 (by decide)).trans h16) h31
      ⟨(r1 .x28 (by decide)).trans hnd.1, (r1 .x29 (by decide)).trans hnd.2.1, (r1 .x30 (by decide)).trans hnd.2.2⟩
      ((m1 _).trans (by simpa [hO 8] using hE.2.1))
      ((m1 _).trans (by simpa [hO 32] using hE.2.2.1))
      ((m1 _).trans (by simpa [hO 40] using hE.2.2.2.1))
      ((m1 _).trans (by simpa [hO 48] using hE.2.2.2.2.1))
      ((m1 _).trans (by simpa [hO 56] using hE.2.2.2.2.2))
    have hStep1 := LiveSimRun.steps_then sH hStep
    have htr : traceM (foldChainM 3 0 lf ch es) false (n + 1) st x =
        (hQuery (Fold.wireFold 3 0 lf ch st x (es.getD (2 * p) 0, es.getD (2 * p + 1) 0)) >>= fun ans =>
          if n = 0 then pure (chainNodeOf ans, [])
          else traceM (foldChainM 3 0 lf ch es) false n (st + 1) (chainNodeOf ans)) := by
      rw [traceM_false_step]
      have h1 : foldChainM 3 0 lf ch es st 1 x =
          (hQuery (Fold.wireFold 3 0 lf ch st x (es.getD (2 * p) 0, es.getD (2 * p + 1) 0)) >>= fun ans => pure (chainNodeOf ans)) := by
        simp [foldChainM, Fold.pairOf, hp_def]
      rw [h1, bind_assoc]; simp only [pure_bind]
    rw [htr]
    refine (LiveSimRun.bind_flat hStep1 (m₂ := 4 + 25 * n) ?_).conseq (by simp [rfLpHeadSym_g.res]; omega) (fun _ _ _ h _ => h)
    rintro t2 ans c2 ⟨c2', ⟨p2, r2, h13_2, h16_2, hnd2, m2, hmz2, rfl⟩, -, rfl⟩ -
    have hfb2 : FoldBufAt t2 es := fun q hq => by
      by_cases hqp : q = p
      · subst q
        have hm0 : t2.getMem (BitVec.ofNat 64 (0x3600 + 72 * p)) = t1.getMem (BitVec.ofNat 64 (0x3600 + 72 * p)) :=
          m2 _ (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
        have h8 := hmz2 _ (Or.inl rfl); rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, hO 8] at h8
        have h32 := hmz2 _ (Or.inr (Or.inl rfl)); rw [show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, hO 32] at h32
        have h40 := hmz2 _ (Or.inr (Or.inr (Or.inl rfl))); rw [show (40#64 : Word) = BitVec.ofNat 64 40 from rfl, hO 40] at h40
        have h48 := hmz2 _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))); rw [show (48#64 : Word) = BitVec.ofNat 64 48 from rfl, hO 48] at h48
        have h56 := hmz2 _ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))); rw [show (56#64 : Word) = BitVec.ofNat 64 56 from rfl, hO 56] at h56
        exact ⟨hm0.trans ((m1 _).trans hE.1), h8.trans ((m1 _).trans hE.2.1), h32.trans ((m1 _).trans hE.2.2.1),
               h40.trans ((m1 _).trans hE.2.2.2.1), h48.trans ((m1 _).trans hE.2.2.2.2.1), h56.trans ((m1 _).trans hE.2.2.2.2.2)⟩
      · have hEq := hfb q hq
        have hdisj : ∀ off ≤ 64, t2.getMem (BitVec.ofNat 64 (0x3600 + 72 * q + off)) = s.getMem (BitVec.ofNat 64 (0x3600 + 72 * q + off)) :=
          fun off hoff => (m2 _ (by
            simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
            rw [bv_ofNat_toNat_of_lt (by omega)]
            rcases (show q < p ∨ p < q by omega) with hlt | hgt <;> constructor <;> omega)).trans (m1 _)
        exact ⟨(hdisj 0 (by omega)).trans hEq.1, (hdisj 16 (by omega)).trans hEq.2.1,
               (hdisj 40 (by omega)).trans hEq.2.2.1, (hdisj 48 (by omega)).trans hEq.2.2.2.1,
               (hdisj 56 (by omega)).trans hEq.2.2.2.2.1, (hdisj 64 (by omega)).trans hEq.2.2.2.2.2⟩
    have e10_2 : t2.getReg .x10 = BitVec.ofNat 64 (0x3608 + 72 * p) := (r2 .x10 (by decide)).trans ((r1 .x10 (by decide)).trans h10)
    have e15_2 : t2.getReg .x15 = 720#64 := (r2 .x15 (by decide)).trans ((r1 .x15 (by decide)).trans h15)
    have e17_2 : t2.getReg .x17 = 0x3608#64 := (r2 .x17 (by decide)).trans ((r1 .x17 (by decide)).trans h17)
    have sTA := symRun_psteps_sound rfLpTailASym_g (CodeAt.sub codeAt_g_run_fold 39 1 (by decide))
      (live_take (live_rfl_sub 39 1 (by decide))) t2 p2 trivial
    set t2a := rfLpTailASym_g.res.toState t2 with ht2a
    have r2a : ∀ r, t2a.getReg r = t2.getReg r := fun r => SymState.regsPreserved (clob := []) rfl t2 _ r (by simp)
    have m2a : ∀ a, t2a.getMem a = t2.getMem a := SymState.memEq_of_nil rfl t2 _
    obtain ⟨t3, k3, hk3, sTB, p3, r3, m3, e10_3⟩ :
        ∃ t3 k3, k3 ≤ 3 ∧ PSteps kgGuestImage LivePC t2a k3 k3 t3 ∧
          t3.pc = (if n = 0 then RFL_G 43 else RFL_G 34) ∧
          RegsPreserved [.x10] t2a t3 ∧ (∀ a, t3.getMem a = t2a.getMem a) ∧
          t3.getReg .x10 = BitVec.ofNat 64 (0x3608 + 72 * (if p = 0 then 9 else p - 1)) := by
      by_cases hp0 : p = 0
      · have p2a : t2a.pc = RFL_G 40 := by
          simp only [ht2a, Result.toState_pc, rfLpTailASym_g.res, E.eval, CmpOp.eval, e10_2, e17_2, hp0]; decide
        have sW := symRun_psteps_sound rfLpTailWrapSym_g (CodeAt.sub codeAt_g_run_fold 40 3 (by decide))
          (live_take (live_rfl_sub 40 3 (by decide))) t2a p2a trivial
        refine ⟨rfLpTailWrapSym_g.res.toState t2a, 3, le_rfl, sW, ?_, SymState.regsPreserved rfl t2a _, SymState.memEq_of_nil rfl t2a _, ?_⟩
        · simp only [Result.toState_pc, rfLpTailWrapSym_g.res, E.eval, CmpOp.eval, r2a .x16, h16_2]
          cases n with
          | zero => decide
          | succ k =>
            have hne0 : (BitVec.ofNat 64 (k + 1) != 0#64) = true := by
              rw [bne_iff_ne]; intro e; have := congrArg BitVec.toNat e; rw [wof] at this; simp at this; omega
            simp only [hne0, Nat.succ_ne_zero, ↓reduceIte]; decide
        · simp only [Result.toState_getReg, rfLpTailWrapSym_g.res, RegFile.get, E.eval, BinOp.eval, r2a .x10, r2a .x15, e10_2, e15_2, hp0]; decide
      · have hne_p : (BitVec.ofNat 64 (0x3608 + 72 * p) != 0x3608#64) = true := by
          rw [bne_iff_ne]; intro e; have := congrArg BitVec.toNat e; simp only [wof] at this; omega
        have p2a : t2a.pc = RFL_G 41 := by
          simp only [ht2a, Result.toState_pc, rfLpTailASym_g.res, E.eval, CmpOp.eval, e10_2, e17_2, hne_p]; decide
        have sNW := symRun_psteps_sound rfLpTailNoWrSym_g (CodeAt.sub codeAt_g_run_fold 41 2 (by decide))
          (live_take (live_rfl_sub 41 2 (by decide))) t2a p2a trivial
        refine ⟨rfLpTailNoWrSym_g.res.toState t2a, 2, by decide, sNW, ?_, SymState.regsPreserved rfl t2a _, SymState.memEq_of_nil rfl t2a _, ?_⟩
        · simp only [Result.toState_pc, rfLpTailNoWrSym_g.res, E.eval, CmpOp.eval, r2a .x16, h16_2]
          cases n with
          | zero => decide
          | succ k =>
            have hne0 : (BitVec.ofNat 64 (k + 1) != 0#64) = true := by
              rw [bne_iff_ne]; intro e; have := congrArg BitVec.toNat e; rw [wof] at this; simp at this; omega
            simp only [hne0, Nat.succ_ne_zero, ↓reduceIte]; decide
        · simp only [Result.toState_getReg, rfLpTailNoWrSym_g.res, RegFile.get, E.eval, BinOp.eval, r2a .x10, e10_2, if_neg hp0]
          rw [show 0x3608 + 72 * p = (0x3608 + 72 * (p - 1)) + 72 by omega]; exact bv_add_neg72 (0x3608 + 72 * (p - 1))
    have r13 : RegsPreserved [.x6, .x10, .x13, .x16, .x28, .x29, .x30, .x31] s t3 :=
      ((r1.trans r2 (by decide) (by decide)).trans (fun r _ => r2a r) (fun _ h => h) (fun _ h => h)).trans r3 (fun _ h => h) (by decide)
    have m13 : MemEqOutside kgFoldScr s t3 := fun a ha => by
      have h0 := ha _ (List.mem_cons_self ..); have h1 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      simp only at h0 h1
      rw [m3 a, m2a a, m2 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega), m1 a]
    have hfb3 : FoldBufAt t3 es := fun q hq => by
      have hEq := hfb2 q hq
      exact ⟨(m3 _).trans ((m2a _).trans hEq.1), (m3 _).trans ((m2a _).trans hEq.2.1),
             (m3 _).trans ((m2a _).trans hEq.2.2.1), (m3 _).trans ((m2a _).trans hEq.2.2.2.1),
             (m3 _).trans ((m2a _).trans hEq.2.2.2.2.1), (m3 _).trans ((m2a _).trans hEq.2.2.2.2.2)⟩
    cases n with
    | zero =>
      simp only [↓reduceIte] at p3
      have hPure : LiveSimRun kgGuestImage t3 (pure (chainNodeOf ans, ([] : List Node))) 0 (fun t res c =>
          t.pc = RFL_G 43 ∧ RegsPreserved [.x6, .x10, .x13, .x16, .x28, .x29, .x30, .x31] s t ∧
          NodeRegs t .x28 .x29 .x30 res.1 ∧ InChain res.1 ∧ res.2 = [] ∧ FoldBufAt t es ∧
          MemEqOutside kgFoldScr s t ∧ c = ⟨0, 0, 0, 0⟩) :=
        LiveSimRun.of_pure ⟨p3, r13, ⟨(r3 .x28 (by decide)).trans ((r2a .x28).trans hnd2.1),
          (r3 .x29 (by decide)).trans ((r2a .x29).trans hnd2.2.1),
          (r3 .x30 (by decide)).trans ((r2a .x30).trans hnd2.2.2)⟩, inChain_chainNodeOf_69 ans, rfl, hfb3, m13, rfl⟩
      refine (LiveSimRun.steps_then (sTA.trans sTB) hPure).conseq (by simp [rfLpTailASym_g.res]; omega) ?_
      rintro _ _ _ ⟨c', ⟨ha, hb, hc, hin, hd, he, hf, rfl⟩, -, rfl⟩ -
      exact ⟨ha, hb, hc, hin, hd, he, hf, by simp only [Cost, ExecCost.add, ORACLE_QUERY_RISCV_CYCLES, rfLpHeadSym_g.res, rfLpTailASym_g.res]; omega⟩
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte] at p3
      have e10_next : t3.getReg .x10 = BitVec.ofNat 64 (0x3608 + 72 * Fold.foldIx 3 ch (st + 1)) := by
        rw [e10_3, foldIx_step_wrap ch st hch (by omega)]
      have hRec := rf_fold_loop_live lf ch es hch (k + 1) (st + 1) (chainNodeOf ans) (by omega) (by omega) t3 p3
        ((r13 .x5 (by decide)).trans h5) ((r13 .x7 (by decide)).trans h7) e10_next
        ((r13 .x11 (by decide)).trans h11) ((r13 .x12 (by decide)).trans h12)
        ((r3 .x13 (by decide)).trans ((r2a .x13).trans h13_2)) ((r13 .x14 (by decide)).trans h14)
        ((r13 .x15 (by decide)).trans h15) ((r3 .x16 (by decide)).trans ((r2a .x16).trans h16_2))
        ((r13 .x17 (by decide)).trans h17)
        ⟨(r3 .x28 (by decide)).trans ((r2a .x28).trans hnd2.1),
         (r3 .x29 (by decide)).trans ((r2a .x29).trans hnd2.2.1),
         (r3 .x30 (by decide)).trans ((r2a .x30).trans hnd2.2.2)⟩ hfb3
      refine (LiveSimRun.steps_then (sTA.trans sTB) hRec).conseq (by simp [rfLpTailASym_g.res]; omega) ?_
      rintro t4 res c4 ⟨c4', ⟨p4, r4, hnd4, hin4, he4, hfb4, m4, hc4⟩, -, rfl⟩ -
      refine ⟨p4, r13.trans r4 (fun _ h => h) (fun _ h => h), hnd4, hin4, he4, hfb4, m13.trans m4, ?_⟩
      simp only [Cost, ExecCost.add, ORACLE_QUERY_RISCV_CYCLES, rfLpHeadSym_g.res, rfLpTailASym_g.res] at hc4 ⊢
      constructor <;> omega

/-- Full `run_foldKG_g` (44w @ `0x1cf0`): handles BOTH `ch < 19` (`htChainM`) and `19 ≤ ch < 22` (`foldChainM`). -/
private theorem run_foldKG_live (lf ch : Nat) (x : Node) (es : List Node) (retpc : Word)
    (hlf : lf < 412) (hch : ch < 22) (hret : retpc &&& 0xfffffffffffffffe#64 = retpc)
    (s : MachineState) (hpc : s.pc = KG_PC_run_fold_g)
    (h1 : s.getReg .x1 = retpc) (h3 : s.getReg .x3 = 0x1000#64)
    (hnd : NodeRegs s .x10 .x11 .x12 x)
    (h13 : s.getReg .x13 = packHdr0 0 KIND_F_HT 3 lf ch 0 0)
    (h19 : ch = 19 → ChainEndsAt s es)
    (hgt : 19 < ch → FoldBufAt s es) :
    LiveSimRun kgGuestImage s
      (if ch < 19 then traceM (htChainM 3 0 lf ch) false 42 0 x
       else traceM (foldChainM 3 0 lf ch es) false 42 0 x) 1400 (fun t res c =>
      t.pc = retpc ∧ RegsPreserved kgFoldClob s t ∧
      NodeRegs t .x28 .x29 .x30 res.1 ∧ res.2 = [] ∧
      (19 ≤ ch → FoldBufAt t es ∧ InChain res.1) ∧
      MemEqOutside kgFoldScr s t ∧ Cost c 1500 42) := by
  have hCh_srli : packHdr0 0 KIND_F_HT 3 lf ch 0 0 >>> (28 : Nat) = BitVec.ofNat 64 ch := by
    unfold packHdr0 KIND_F_HT
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, wof, Nat.shiftRight_eq_div_pow]
    omega
  have sChk := symRun_psteps_sound rfChkSym_g (CodeAt.sub codeAt_g_run_fold 0 3 (by decide))
    (live_take (live_rfl_sub 0 3 (by decide))) s (hpc.trans (by decide)) trivial
  set t1 := rfChkSym_g.res.toState s with ht1
  have r1 : RegsPreserved [.x5, .x7] s t1 := SymState.regsPreserved rfl s _
  have m1 : ∀ a, t1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have e5_1 : t1.getReg .x5 = BitVec.ofNat 64 ch := by
    simp only [ht1, Result.toState_getReg, rfChkSym_g.res, RegFile.get, E.eval, BinOp.eval, h13,
      show (28#64 : Word).toNat % 64 = 28 from rfl]
    exact hCh_srli
  have e7_1 : t1.getReg .x7 = 19#64 := rfl
  have hult : (BitVec.ofNat 64 ch).ult 19#64 = decide (ch < 19) := by
    rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega)]; rfl
  by_cases hlt19 : ch < 19
  · rw [if_pos hlt19]
    have p1 : t1.pc = KG_PC_run_chain_g := by
      simp only [ht1, Result.toState_pc, rfChkSym_g.res, E.eval, BinOp.eval, CmpOp.eval, h13,
        show (28#64 : Word).toNat % 64 = 28 from rfl, hCh_srli, hult, decide_eq_true hlt19]; decide
    clear_value t1
    have hCh := run_chainKG_live lf ch x retpc hret t1 p1
      ((r1 .x1 (by decide)).trans h1) ((r1 .x3 (by decide)).trans h3)
      ⟨(r1 .x10 (by decide)).trans hnd.1, (r1 .x11 (by decide)).trans hnd.2.1, (r1 .x12 (by decide)).trans hnd.2.2⟩
      ((r1 .x13 (by decide)).trans h13)
    refine (LiveSimRun.steps_then sChk hCh).conseq (by simp [rfChkSym_g.res]) ?_
    rintro t2 res c2 ⟨c2', ⟨p2, r2, hnd2, he2, m2, rfl⟩, -, rfl⟩ -
    refine ⟨p2, r1.trans r2 (by decide) (fun _ h => h), hnd2, he2, fun hge => by omega, ?_, ?_⟩
    · intro a ha
      have h0 := ha _ (List.mem_cons_self ..); simp only at h0
      exact (m2 a (by simp only [List.forall_mem_singleton]; exact h0)).trans (m1 a)
    · simp only [Cost, ExecCost.add, ORACLE_QUERY_RISCV_CYCLES, rfChkSym_g.res]; constructor <;> omega
  · rw [if_neg hlt19]
    have p1 : t1.pc = RFL_G 3 := by
      simp only [ht1, Result.toState_pc, rfChkSym_g.res, E.eval, BinOp.eval, CmpOp.eval, h13,
        show (28#64 : Word).toNat % 64 = 28 from rfl, hCh_srli, hult, decide_eq_false hlt19]; decide
    clear_value t1
    have sBne := symRun_psteps_sound rfBne19Sym_g (CodeAt.sub codeAt_g_run_fold 3 1 (by decide))
      (live_take (live_rfl_sub 3 1 (by decide))) t1 p1 trivial
    set t2 := rfBne19Sym_g.res.toState t1 with ht2
    have r2 : ∀ r, t2.getReg r = t1.getReg r := fun r => SymState.regsPreserved (clob := []) rfl t1 _ r (by simp)
    have m2 : ∀ a, t2.getMem a = t1.getMem a := SymState.memEq_of_nil rfl t1 _
    obtain ⟨t3, kfb, hkfb, sFb, p3, r3, m3, hfb3⟩ :
        ∃ t3 kfb, kfb ≤ 294 ∧ PSteps kgGuestImage LivePC t2 kfb kfb t3 ∧ t3.pc = RFL_G 22 ∧
        RegsPreserved [.x7, .x17, .x28, .x29, .x30, .x31] t2 t3 ∧
        MemEqOutside [(0x3600, 0x38d0)] t2 t3 ∧ FoldBufAt t3 es := by
      by_cases hc19 : ch = 19
      · obtain ⟨hlen, hes, hz0, hz1, hx24⟩ := h19 hc19
        have p2 : t2.pc = RFL_G 4 := by
          simp only [ht2, Result.toState_pc, rfBne19Sym_g.res, E.eval, CmpOp.eval, e5_1, hc19, e7_1]; decide
        clear_value t2
        have sFi := symRun_psteps_sound rfFbInitSym_g (CodeAt.sub codeAt_g_run_fold 4 4 (by decide))
          (live_take (live_rfl_sub 4 4 (by decide))) t2 p2 trivial
        set t2i := rfFbInitSym_g.res.toState t2 with ht2i
        have r2i : RegsPreserved [.x7, .x28, .x29, .x30] t2 t2i := SymState.regsPreserved rfl t2 _
        have m2i : ∀ a, t2i.getMem a = t2.getMem a := SymState.memEq_of_nil rfl t2 _
        have e30_i : t2i.getReg .x30 = BitVec.ofNat 64 ((List.range 19).foldl (fun acc i => acc + nodeHiBit (es.getD i 0) * 2 ^ i) 0 / 2 ^ (2 * 0)) := by
          simp only [ht2i, Result.toState_getReg, rfFbInitSym_g.res, RegFile.get, E.eval, BinOp.eval,
            r2 .x24, r1 .x24 (by decide), hx24, Nat.mul_zero, Nat.pow_zero, Nat.div_one, BitVec.add_zero]
        have p2i : t2i.pc = RFL_G 8 := rfl
        have e28_i : t2i.getReg .x28 = 0x1000#64 := rfl
        have e7_i : t2i.getReg .x7 = 0x3000#64 := rfl
        have e29_i : t2i.getReg .x29 = 10#64 := rfl
        clear_value t2i
        obtain ⟨t3, sFl, p3, r3, hEnt3, m3⟩ := rf_fb_loop_live es hlen 10 0 rfl (by decide) t2i p2i
          e28_i e7_i e30_i e29_i
          (fun i hi => ⟨(m2i _).trans ((m2 _).trans ((m1 _).trans (hes i hi).1)),
                        (m2i _).trans ((m2 _).trans ((m1 _).trans (hes i hi).2))⟩)
          ((m2i _).trans ((m2 _).trans ((m1 _).trans hz0)))
          ((m2i _).trans ((m2 _).trans ((m1 _).trans hz1)))
        refine ⟨t3, 4 + 290, le_rfl, (sFi.trans sFl).of_eq (by simp [rfFbInitSym_g.res]) (by simp [rfFbInitSym_g.res]),
          p3, r2i.trans r3 (by decide) (fun _ h => h),
          fun a ha => (m3 a ha).trans (m2i a), fun p hp => hEnt3 p (Nat.zero_le p) hp⟩
      · have hne19 : (BitVec.ofNat 64 ch != 19#64) = true := by
          rw [bne_iff_ne]; intro e; have := congrArg BitVec.toNat e; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
        have p2 : t2.pc = RFL_G 22 := by
          simp only [ht2, Result.toState_pc, rfBne19Sym_g.res, E.eval, CmpOp.eval, e5_1, e7_1, hne19]; decide
        have hfb2 : FoldBufAt t2 es := fun p hp => by
          have hE := hgt (by omega) p hp
          exact ⟨(m2 _).trans ((m1 _).trans hE.1), (m2 _).trans ((m1 _).trans hE.2.1),
                 (m2 _).trans ((m1 _).trans hE.2.2.1), (m2 _).trans ((m1 _).trans hE.2.2.2.1),
                 (m2 _).trans ((m1 _).trans hE.2.2.2.2.1), (m2 _).trans ((m1 _).trans hE.2.2.2.2.2)⟩
        exact ⟨t2, 0, by omega, PSteps.refl t2, p2, fun _ _ => rfl, fun _ _ => rfl, hfb2⟩
    have r13 : RegsPreserved [.x5, .x7, .x17, .x28, .x29, .x30, .x31] s t3 :=
      (r1.trans (fun r _ => r2 r) (fun _ h => h) (fun _ h => h)).trans r3 (by decide) (by decide)
    have sRi := symRun_psteps_sound rfRunInitSym_g (CodeAt.sub codeAt_g_run_fold 22 4 (by decide))
      (live_take (live_rfl_sub 22 4 (by decide))) t3 p3 trivial
    set t4 := rfRunInitSym_g.res.toState t3 with ht4
    have r4 : RegsPreserved [.x17, .x31] t3 t4 := SymState.regsPreserved rfl t3 _
    have m4 : ∀ a, t4.getMem a = t3.getMem a := SymState.memEq_of_nil rfl t3 _
    have p4 : t4.pc = RCH_G 12 := rfl
    have e31_4 : t4.getReg .x31 = RFL_G 26 := rfl
    have e17_4 : t4.getReg .x17 = BitVec.ofNat 64 (3 * ch + 34) := by
      have e5_3 : t3.getReg .x5 = BitVec.ofNat 64 ch := (r3 .x5 (by decide)).trans ((r2 .x5).trans e5_1)
      simp only [ht4, Result.toState_getReg, rfRunInitSym_g.res, RegFile.get, E.eval, BinOp.eval, e5_3,
        show (1#64 : Word).toNat % 64 = 1 from rfl]
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, wof]; omega
    clear_value t4
    have sSu := symRun_psteps_sound rcSetupSym_g (CodeAt.sub codeAt_g_run_chain 12 10 (by decide))
      (live_take (live_rch_sub 12 10 (by decide))) t4 p4 trivial
    set t5 := rcSetupSym_g.res.toState t4 with ht5
    have r5 : RegsPreserved [.x5, .x7, .x11, .x12, .x14, .x16, .x28, .x29, .x30] t4 t5 := SymState.regsPreserved rfl t4 _
    have m5 : ∀ a, t5.getMem a = t4.getMem a := SymState.memEq_of_nil rfl t4 _
    have p5 : t5.pc = RFL_G 26 := by simp only [ht5, Result.toState_pc, rcSetupSym_g.res, E.eval, BinOp.eval, e31_4]; decide
    have e28_5 : t5.getReg .x28 = nodeLo0 x := (r4 .x10 (by decide)).trans ((r13 .x10 (by decide)).trans hnd.1)
    have e29_5 : t5.getReg .x29 = nodeLo1 x := (r4 .x11 (by decide)).trans ((r13 .x11 (by decide)).trans hnd.2.1)
    have e30_5 : t5.getReg .x30 = BitVec.ofNat 64 (nodeHiBit x) := (r4 .x12 (by decide)).trans ((r13 .x12 (by decide)).trans hnd.2.2)
    have e5_5 : t5.getReg .x5 = 0#64 := rfl
    have e7_5 : t5.getReg .x7 = 1#64 <<< 33 := by simp only [ht5, Result.toState_getReg, rcSetupSym_g.res, RegFile.get, E.eval, BinOp.eval]; decide
    have e11_5 : t5.getReg .x11 = 64#64 := rfl
    have e12_5 : t5.getReg .x12 = ADDR_HOUT := by
      simp only [ht5, Result.toState_getReg, rcSetupSym_g.res, RegFile.get, E.eval, BinOp.eval,
        (r4 .x3 (by decide)).trans ((r13 .x3 (by decide)).trans h3)]; decide
    have e14_5 : t5.getReg .x14 = 135#64 := rfl
    have e16_5 : t5.getReg .x16 = BitVec.ofNat 64 42 := rfl
    have e17_5 : t5.getReg .x17 = BitVec.ofNat 64 (3 * ch + 34) := (r5 .x17 (by decide)).trans e17_4
    clear_value t5
    have sPtr := symRun_psteps_sound rfRunPtrSym_g (CodeAt.sub codeAt_g_run_fold 26 8 (by decide))
      (live_take (live_rfl_sub 26 8 (by decide))) t5 p5 trivial
    set t6 := rfRunPtrSym_g.res.toState t5 with ht6
    have r6 : RegsPreserved [.x10, .x15, .x17, .x31] t5 t6 := SymState.regsPreserved rfl t5 _
    have m6 : ∀ a, t6.getMem a = t5.getMem a := SymState.memEq_of_nil rfl t5 _
    have p6 : t6.pc = RFL_G 34 := rfl
    have e10_6 : t6.getReg .x10 = BitVec.ofNat 64 (0x3608 + 72 * Fold.foldIx 3 ch 0) := by
      rw [← foldIx_init_eq ch (by omega)]
      simp only [ht6, Result.toState_getReg, rfRunPtrSym_g.res, RegFile.get, E.eval, BinOp.eval, e17_5,
        rv64_remu_ofNat (3 * ch + 34) 10 (by omega) (by decide) (by decide)]
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_mul, wof]
      have := Nat.mod_lt (3 * ch + 34) (by decide : 0 < 10); omega
    have e15_6 : t6.getReg .x15 = 720#64 := rfl
    have e17_6 : t6.getReg .x17 = 0x3608#64 := rfl
    have hfb6 : FoldBufAt t6 es := fun q hq => by
      have hE := hfb3 q hq
      exact ⟨(m6 _).trans ((m5 _).trans ((m4 _).trans hE.1)), (m6 _).trans ((m5 _).trans ((m4 _).trans hE.2.1)),
             (m6 _).trans ((m5 _).trans ((m4 _).trans hE.2.2.1)), (m6 _).trans ((m5 _).trans ((m4 _).trans hE.2.2.2.1)),
             (m6 _).trans ((m5 _).trans ((m4 _).trans hE.2.2.2.2.1)), (m6 _).trans ((m5 _).trans ((m4 _).trans hE.2.2.2.2.2))⟩
    have r16 : RegsPreserved kgFoldClob s t6 :=
      ((r13.trans (c := kgFoldClob) r4 (by decide) (by decide)).trans (c := kgFoldClob) r5 (fun _ h => h) (by decide)).trans (c := kgFoldClob) r6 (fun _ h => h) (by decide)
    clear_value t6
    have hLp := rf_fold_loop_live lf ch es (by omega) 42 0 x (by decide) (by decide) t6 p6
      ((r6 .x5 (by decide)).trans e5_5) ((r6 .x7 (by decide)).trans e7_5) e10_6
      ((r6 .x11 (by decide)).trans e11_5) ((r6 .x12 (by decide)).trans e12_5)
      ((r6 .x13 (by decide)).trans ((r5 .x13 (by decide)).trans ((r4 .x13 (by decide)).trans ((r13 .x13 (by decide)).trans h13))))
      ((r6 .x14 (by decide)).trans e14_5) e15_6 ((r6 .x16 (by decide)).trans e16_5) e17_6
      ⟨(r6 .x28 (by decide)).trans e28_5, (r6 .x29 (by decide)).trans e29_5, (r6 .x30 (by decide)).trans e30_5⟩ hfb6
    have sPre := ((((sChk.trans sBne).trans sFb).trans sRi).trans sSu).trans sPtr
    refine ((LiveSimRun.steps_then sPre hLp).then_steps_var (M := 1) ?_).conseq
      (by simp [rfChkSym_g.res, rfBne19Sym_g.res, rfRunInitSym_g.res, rcSetupSym_g.res, rfRunPtrSym_g.res]; omega)
      (fun _ _ _ h _ => h)
    rintro t7 res c7 ⟨c7', ⟨p7, r7, hnd7, hin7, he7, hfb7, m7, hc7⟩, -, rfl⟩ -
    have sRet := symRun_psteps_sound rfRetSym_g (CodeAt.sub codeAt_g_run_fold 43 1 (by decide))
      (live_take (live_rfl_sub 43 1 (by decide))) t7 p7 trivial
    have rPre : RegsPreserved kgFoldClob s t7 := r16.trans r7 (fun _ h => h) (by decide)
    have mRet : ∀ a, (rfRetSym_g.res.toState t7).getMem a = t7.getMem a := SymState.memEq_of_nil rfl t7 _
    refine ⟨1, 1, rfRetSym_g.res.toState t7, le_rfl, sRet, ?_,
      rPre.trans (SymState.regsPreserved (clob := []) rfl t7 _) (fun _ h => h) (by decide),
      hnd7, he7, fun _ => ⟨fun q hq => by
        have hE := hfb7 q hq
        exact ⟨(mRet _).trans hE.1, (mRet _).trans hE.2.1, (mRet _).trans hE.2.2.1,
               (mRet _).trans hE.2.2.2.1, (mRet _).trans hE.2.2.2.2.1, (mRet _).trans hE.2.2.2.2.2⟩, hin7⟩,
      fun a ha => by
        have h0 := ha _ (List.mem_cons_self ..); have h1' := ha _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        simp only at h0 h1'
        rw [mRet a, m7 a ha, m6 a, m5 a, m4 a, m3 a (by simp only [List.forall_mem_singleton]; exact h1'), m2 a, m1 a], ?_⟩
    · simp only [Result.toState_pc, rfRetSym_g.res, E.eval, BinOp.eval, (rPre .x1 (by decide)).trans h1]; exact hret
    · simp only [Cost, ExecCost.add, ORACLE_QUERY_RISCV_CYCLES, rfChkSym_g.res, rfBne19Sym_g.res,
        rfRunInitSym_g.res, rcSetupSym_g.res, rfRunPtrSym_g.res, rfRetSym_g.res] at hc7 ⊢
      omega

/-! ## Section 3d: `KG_ht_tree_g` (43w @ `0x1c44`, specialized `l=3`, `DBL=false`) -/

private abbrev HT_G (k : Nat) : Word := KG_PC_ht_tree_g + BitVec.ofNat 64 (4 * k)

private theorem live_ht_sub (off len : Nat) (h : off + len ≤ 43) :
    ∀ j < len, LivePC (HT_G off + BitVec.ofNat 64 (4 * j)) := by
  intro j hj
  have h1 := livePC_of_range 785 43 (by decide) (by decide +kernel) (off + j) (by omega)
  have heq : HT_G off + BitVec.ofNat 64 (4 * j) =
      BitVec.ofNat 64 (0x1000 + 4 * 785) + BitVec.ofNat 64 (4 * (off + j)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [HT_G, KG_PC_ht_tree_g, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [heq]; exact h1

shrincs_block htInitSym_g       := symRun {} ((CODE_KG_ht_tree_g.drop 0).take 4) (HT_G 0) 10
shrincs_block htModSym_g        := symRun {} ((CODE_KG_ht_tree_g.drop 4).take 3) (HT_G 4) 10
shrincs_block htDivSym_g        := symRun {} ((CODE_KG_ht_tree_g.drop 7).take 2) (HT_G 7) 10
shrincs_block htXEvalSym_g      := symRun {} ((CODE_KG_ht_tree_g.drop 9).take 1) (HT_G 9) 5
shrincs_block htLfInitSym_g     := symRun {} ((CODE_KG_ht_tree_g.drop 10).take 5) (HT_G 10) 10
shrincs_block htChCallPolySym_g := symRun {} ((CODE_KG_ht_tree_g.drop 15).take 4) (HT_G 15) 10
shrincs_block htChCallFoldSym_g := symRun {} ((CODE_KG_ht_tree_g.drop 19).take 3) (HT_G 19) 10
shrincs_block htChChkSym_g      := symRun {} ((CODE_KG_ht_tree_g.drop 22).take 2) (HT_G 22) 10
shrincs_block htChSaveLowSym_g  := symRun { noAlias := true } ((CODE_KG_ht_tree_g.drop 24).take 7) (HT_G 24) 15
shrincs_block htChSaveHiSym_g   := symRun { noAlias := true } ((CODE_KG_ht_tree_g.drop 31).take 4) (HT_G 31) 10
shrincs_block htChNextSym_g     := symRun {} ((CODE_KG_ht_tree_g.drop 35).take 3) (HT_G 35) 10
shrincs_block htLfNextSym_g     := symRun {} ((CODE_KG_ht_tree_g.drop 38).take 3) (HT_G 38) 10
shrincs_block htDoneSym_g       := symRun {} ((CODE_KG_ht_tree_g.drop 41).take 2) (HT_G 41) 10

def kgHtScr : List (Nat × Nat) :=
  [(0x1000, 0x1750), (0x3600, 0x38d0), (0x4000, 0x4528), (0x70000, 0x80000), (0xfffd70, 0xfffd80)]

private def kgLfScr (lf : Nat) : List (Nat × Nat) :=
  [(0x1000, 0x1740), (0x3600, 0x38d0), (0x70000 + 96 * lf, 0x70000 + 96 * (lf + 1)), (0xfffd70, 0xfffd80)]

private def kgChScr (lf ch : Nat) : List (Nat × Nat) :=
  [(0x1000, 0x1740), (0x3600, 0x38d0),
   (0x70000 + 96 * lf + 32 * (ch - 19), 0x70000 + 96 * lf + 32 * (ch - 19 + 1)),
   (0xfffd70, 0xfffd80)]

private theorem hi_or_bit (acc b ch : Nat) (hacc : acc < 2 ^ ch) (hb : b < 2) (hch : ch < 19) :
    (BitVec.ofNat 64 acc ||| (BitVec.ofNat 64 b <<< ch) : Word) = BitVec.ofNat 64 (acc + b * 2 ^ ch) := by
  apply BitVec.eq_of_toNat_eq
  have hpow : 2 ^ (ch + 1) ≤ 2 ^ 19 := Nat.pow_le_pow_right (by decide) (by omega)
  have hsum : acc + b * 2 ^ ch < 2 ^ 64 := by
    rw [Nat.pow_succ] at hpow
    rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;> omega
  have hb_sh : b * 2 ^ ch < 2 ^ 64 := by omega
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega),
      bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt hsum,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt hb_sh]
  have h1 := (Nat.shiftLeft_add_eq_or_of_lt (a := b) hacc).symm
  simpa [Nat.shiftLeft_eq, Nat.or_comm, Nat.add_comm] using h1

private theorem packHdr0_lf_or (lf ch : Nat) (hlf : lf < 412) (hch : ch < 22) :
    ((BitVec.ofNat 64 ch <<< (28 : Nat)) ||| ((3#64 <<< (12 : Nat)) ||| (BitVec.ofNat 64 lf <<< (16 : Nat))) : Word) =
      packHdr0 0 KIND_F_HT 3 lf ch 0 0 := by
  unfold packHdr0 KIND_F_HT
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, wof, Nat.shiftLeft_eq]
  have h1 : (12288 ||| lf * 2 ^ 16) = 12288 + lf * 2 ^ 16 := by
    rw [Nat.or_comm]
    simpa [Nat.shiftLeft_eq, Nat.add_comm] using (Nat.shiftLeft_add_eq_or_of_lt (a := lf) (by omega : 12288 < 2 ^ 16)).symm
  have h2 : (ch * 2 ^ 28 ||| (12288 + lf * 2 ^ 16)) = ch * 2 ^ 28 + (12288 + lf * 2 ^ 16) := by
    simpa [Nat.shiftLeft_eq] using (Nat.shiftLeft_add_eq_or_of_lt (a := ch) (by omega : 12288 + lf * 2 ^ 16 < 2 ^ 28)).symm
  rw [Nat.mod_eq_of_lt (by omega : 3 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 3 * 2 ^ 12 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : lf < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : lf * 2 ^ 16 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : ch < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : ch * 2 ^ 28 < 2 ^ 64),
      show 3 * 2 ^ 12 = 12288 from rfl, h1, h2]
  omega

private theorem seqM_shift {α : Type} (f : Nat → OracleComp HashSpec α) :
    ∀ n a, seqM f n a = seqM (fun k => f (a + k)) n 0
  | 0, _ => rfl
  | n + 1, a => by
    rw [seqM, seqM, Nat.add_zero]
    congr 1; funext x; congr 1
    rw [seqM_shift f n (a + 1), seqM_shift (fun k => f (a + k)) n 1]
    congr 1; funext k; congr 1; omega

private theorem foldl_hi_snoc (es : List Node) (x : Node) :
    ∀ k ≤ es.length,
      (List.range k).foldl (fun acc i => acc + nodeHiBit ((es ++ [x]).getD i 0) * 2 ^ i) 0 =
      (List.range k).foldl (fun acc i => acc + nodeHiBit (es.getD i 0) * 2 ^ i) 0
  | 0, _ => rfl
  | k + 1, hk => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_append, List.foldl_cons, List.foldl_nil,
        foldl_hi_snoc es x k (by omega)]
    have hgi : (es ++ [x]).getD k 0 = es.getD k 0 := by simp [List.getD, List.getElem?_append_left (by omega : k < es.length)]
    rw [hgi]

private theorem seqM_live {α : Type} {f : Nat → OracleComp HashSpec α} {I : Nat → List α → MachineState → Prop}
    {n m K B : Nat} (hstep : ∀ i (xs : List α) s, i < n → xs.length = i → I i xs s →
      LiveSimRun kgGuestImage s (f i) m (fun t a c => I (i + 1) (xs ++ [a]) t ∧ Cost c K B)) :
    ∀ k i xs s, i + k = n → xs.length = i → I i xs s →
      LiveSimRun kgGuestImage s (seqM f k i) (k * m) (fun t ys c => I n (xs ++ ys) t ∧ ys.length = k ∧ Cost c (k * K) (k * B))
  | 0, i, xs, s, hik, _, hI => by
    obtain rfl : i = n := by omega
    simp only [seqM, Nat.zero_mul]
    exact LiveSimRun.of_pure ⟨by simpa using hI, rfl, by simp [Cost]⟩
  | k + 1, i, xs, s, hik, hlen, hI => by
    have hseq : seqM f (k + 1) i = (f i >>= fun a => (a :: ·) <$> seqM f k (i + 1)) := by
      rw [seqM]; simp only [map_eq_bind_pure_comp]; rfl
    rw [hseq]
    refine (LiveSimRun.bind_flat (hstep i xs s (by omega) hlen hI) (m₂ := k * m) ?_).conseq (by rw [Nat.succ_mul]; omega) (fun _ _ _ h _ => h)
    rintro t1 a c1 ⟨hI1, hc1⟩ -
    have hRec := seqM_live hstep k (i + 1) (xs ++ [a]) t1 (by omega) (by simp [hlen]) hI1
    refine (hRec.map (a :: ·)).conseq le_rfl ?_
    rintro t2 ys c2 ⟨zs, ⟨hI2, hzl, hc2⟩, rfl⟩ -
    refine ⟨by simpa [List.append_assoc] using hI2, by simp [hzl], ?_⟩
    simp only [Cost, ExecCost.add, ORACLE_QUERY_RISCV_CYCLES] at hc1 hc2 ⊢
    constructor <;> (have := hc1.1; have := hc1.2; have := hc2.1; have := hc2.2; nlinarith)

/-- Prefix of 19 chain ends stored at `0x1610 + 16*i` (`i < k`) and accumulated in `x24`. -/
private def ChainPreAt (s : MachineState) (k : Nat) (es : List Node) : Prop :=
  es.length = k ∧
  (∀ i < k, s.getMem (BitVec.ofNat 64 (0x1610 + 16 * i)) = nodeLo0 (es.getD i 0) ∧
            s.getMem (BitVec.ofNat 64 (0x1618 + 16 * i)) = nodeLo1 (es.getD i 0)) ∧
  s.getMem 0x1740#64 = 0#64 ∧ s.getMem 0x1748#64 = 0#64 ∧
  s.getReg .x24 = BitVec.ofNat 64 ((List.range k).foldl (fun acc i => acc + nodeHiBit (es.getD i 0) * 2 ^ i) 0)

/-- Common single chain step at `HT_G 15..37`: calls `poly_at`, calls `run_foldKG`, saves result, increments `x27`. -/
private theorem kg_ht_ch_step_live (lf ch : Nat) (co : List Nat) (es : List Node)
    (hlf : lf < 412) (hch : ch < 22) (hco_len : 1 ≤ co.length ∧ co.length ≤ 25)
    (s : MachineState) (hpc : s.pc = HT_G 15)
    (h2 : s.getReg .x2 = 0xfffd80#64) (h3 : s.getReg .x3 = 0x1000#64)
    (h21 : s.getReg .x21 = (3#64 <<< (12 : Nat)) ||| (BitVec.ofNat 64 lf <<< (16 : Nat)))
    (h22 : s.getReg .x22 = BitVec.ofNat 64 (0x70000 + 96 * lf + 32 * (if ch < 19 then 0 else ch - 19)))
    (h23 : s.getReg .x23 = BitVec.ofNat 64 lf)
    (h25 : s.getReg .x25 = KG_COEF_A_G)
    (h26 : s.getReg .x26 = BitVec.ofNat 64 (L_MAX * (lf % 12) + ch + 1))
    (h27 : s.getReg .x27 = BitVec.ofNat 64 ch)
    (hC : CoefAt s KG_COEF_A_G co)
    (hLow : ch < 19 → ChainPreAt s ch es)
    (h19 : ch = 19 → ChainEndsAt s es)
    (hgt : 19 < ch → FoldBufAt s es) :
    LiveSimRun kgGuestImage s
      (if ch < 19 then traceM (htChainM 3 0 lf ch) false 42 0 (startOf co lf ch)
       else traceM (foldChainM 3 0 lf ch es) false 42 0 (startOf co lf ch)) 4500 (fun t res c =>
      t.pc = (if ch + 1 < 22 then HT_G 15 else HT_G 38) ∧
      t.getReg .x2 = 0xfffd80#64 ∧ t.getReg .x3 = 0x1000#64 ∧
      t.getReg .x21 = (3#64 <<< (12 : Nat)) ||| (BitVec.ofNat 64 lf <<< (16 : Nat)) ∧
      t.getReg .x22 = BitVec.ofNat 64 (0x70000 + 96 * lf + 32 * (if ch < 19 then 0 else ch + 1 - 19)) ∧
      t.getReg .x23 = BitVec.ofNat 64 lf ∧ t.getReg .x25 = KG_COEF_A_G ∧
      t.getReg .x26 = BitVec.ofNat 64 (L_MAX * (lf % 12) + (ch + 1) + 1) ∧
      t.getReg .x27 = BitVec.ofNat 64 (ch + 1) ∧
      CoefAt t KG_COEF_A_G co ∧ res.2 = [] ∧
      (ch < 19 → ChainPreAt t (ch + 1) (es ++ [res.1])) ∧
      (19 ≤ ch → FoldBufAt t es ∧ NodeAt t (BitVec.ofNat 64 (0x70000 + 96 * lf + 32 * (ch - 19))) res.1 ∧ InChain res.1) ∧
      MemEqOutside (kgChScr lf ch) s t ∧ Cost c 5500 42) := by
  have hMB : MEMORY_BYTES = 0x1000000 := rfl
  have sCP := symRun_psteps_sound htChCallPolySym_g (CodeAt.sub codeAt_g_ht_tree 15 4 (by decide))
    (live_take (live_ht_sub 15 4 (by decide))) s hpc trivial
  set t1 := htChCallPolySym_g.res.toState s with ht1
  have r1 : RegsPreserved [.x1, .x10, .x11, .x26] s t1 := SymState.regsPreserved rfl s _
  have m1 : ∀ a, t1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have p1 : t1.pc = KG_PC_poly_at_g := rfl
  have e1_1 : t1.getReg .x1 = HT_G 19 := rfl
  have e10_1 : t1.getReg .x10 = BitVec.ofNat 64 (L_MAX * (lf % 12) + ch + 1) := by
    simp only [ht1, Result.toState_getReg, htChCallPolySym_g.res, RegFile.get, E.eval, BinOp.eval, h26, BitVec.add_zero]
  have e11_1 : t1.getReg .x11 = KG_COEF_A_G := by
    simp only [ht1, Result.toState_getReg, htChCallPolySym_g.res, RegFile.get, E.eval, BinOp.eval, h25, BitVec.add_zero]
  have e26_1 : t1.getReg .x26 = BitVec.ofNat 64 (L_MAX * (lf % 12) + (ch + 1) + 1) := by
    simp only [ht1, Result.toState_getReg, htChCallPolySym_g.res, RegFile.get, E.eval, BinOp.eval, h26]
    apply BitVec.eq_of_toNat_eq; simp only [wadd, wof, L_MAX]; omega
  clear_value t1
  obtain ⟨t2, kpa, cpa, hkpa, hcpa, sPA, hnd2, p2, r2, m2⟩ :=
    kg_polyAt_live t1 p1 (L_MAX * (lf % 12) + ch + 1) co (by unfold L_MAX; omega)
      ⟨hC.pos, hC.len, hC.lt, fun j hj => by obtain ⟨a, b, c⟩ := hC.mem j hj; exact ⟨(m1 _).trans a, (m1 _).trans b, (m1 _).trans c⟩, (m1 _).trans hC.last⟩
      (by unfold StackMS; rw [r1 .x2 (by decide), h2]; decide)
      (by rw [r1 .x2 (by decide), h2]; decide) e10_1 e11_1
  have p2' : t2.pc = HT_G 19 := p2.trans (by rw [e1_1]; decide)
  have r12 : RegsPreserved ([.x1, .x26, .x8, .x9] ++ callerClob) s t2 := r1.trans r2 (by decide) (by decide)
  have sCF := symRun_psteps_sound htChCallFoldSym_g (CodeAt.sub codeAt_g_ht_tree 19 3 (by decide))
    (live_take (live_ht_sub 19 3 (by decide))) t2 p2' trivial
  set t3 := htChCallFoldSym_g.res.toState t2 with ht3
  have r3 : RegsPreserved [.x1, .x13] t2 t3 := SymState.regsPreserved rfl t2 _
  have m3 : ∀ a, t3.getMem a = t2.getMem a := SymState.memEq_of_nil rfl t2 _
  have p3 : t3.pc = KG_PC_run_fold_g := rfl
  have e1_3 : t3.getReg .x1 = HT_G 22 := rfl
  have e13_3 : t3.getReg .x13 = packHdr0 0 KIND_F_HT 3 lf ch 0 0 := by
    have e27_2 : t2.getReg .x27 = BitVec.ofNat 64 ch := (r12 .x27 (by decide)).trans h27
    have e21_2 : t2.getReg .x21 = (3#64 <<< (12 : Nat)) ||| (BitVec.ofNat 64 lf <<< (16 : Nat)) := (r12 .x21 (by decide)).trans h21
    simp only [ht3, Result.toState_getReg, htChCallFoldSym_g.res, RegFile.get, E.eval, BinOp.eval, e27_2, e21_2,
      show (28#64 : Word).toNat % 64 = 28 from rfl]
    exact packHdr0_lf_or lf ch hlf hch
  have h13_mem : ∀ a : Word, a.toNat < 0xfffd70 → t3.getMem a = s.getMem a := fun a ha => by
    rw [m3 a, m2 a (by simp only [List.forall_mem_singleton, stk, r1 .x2 (by decide), h2]; simp; omega), m1 a]
  have r13 : RegsPreserved ([.x1, .x13, .x26, .x8, .x9] ++ callerClob) s t3 := r12.trans r3 (by decide) (by decide)
  clear_value t3
  have hFold := run_foldKG_live lf ch (startOf co lf ch) es (HT_G 22) hlf hch (by decide) t3 p3 e1_3
    ((r13 .x3 (by decide)).trans h3)
    ⟨(r3 .x10 (by decide)).trans hnd2.1, (r3 .x11 (by decide)).trans hnd2.2.1, (r3 .x12 (by decide)).trans hnd2.2.2⟩
    e13_3
    (fun hc19 => by
      obtain ⟨hl, hm, hz0, hz1, hx24⟩ := h19 hc19
      exact ⟨hl, fun i hi => ⟨(h13_mem _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hm i hi).1,
                              (h13_mem _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hm i hi).2⟩,
        (h13_mem _ (by decide)).trans hz0, (h13_mem _ (by decide)).trans hz1, (r13 .x24 (by decide)).trans hx24⟩)
    (fun hgt' => fun q hq => by
      have hE := hgt hgt' q hq
      exact ⟨(h13_mem _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans hE.1,
             (h13_mem _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans hE.2.1,
             (h13_mem _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans hE.2.2.1,
             (h13_mem _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans hE.2.2.2.1,
             (h13_mem _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans hE.2.2.2.2.1,
             (h13_mem _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans hE.2.2.2.2.2⟩)
  refine ((LiveSimRun.steps_then ((sCP.trans sPA).trans sCF) hFold).then_steps_var (M := 12) ?_).conseq
    (by simp [htChCallPolySym_g.res, htChCallFoldSym_g.res]; omega) (fun _ _ _ h _ => h)
  rintro t4 res c4 ⟨c4', ⟨p4, r4, hnd4, he4, hfb4, m4, hc4⟩, -, rfl⟩ -
  have r14 : RegsPreserved ([.x1, .x26, .x8, .x9] ++ callerClob ++ kgFoldClob) s t4 := r13.trans r4 (by decide) (by decide)
  have hmem14 : ∀ a : Word, (a.toNat < 0x1000 ∨ 0x1060 ≤ a.toNat) → (a.toNat < 0x3600 ∨ 0x38d0 ≤ a.toNat) →
      (a.toNat < 0xfffd70 ∨ 0xfffd80 ≤ a.toNat) → t4.getMem a = s.getMem a := fun a h1' h2' h3' => by
    rw [m4 a (by simp only [kgFoldScr, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨h1', h2'⟩),
        m3 a, m2 a (by simp only [List.forall_mem_singleton, stk, r1 .x2 (by decide), h2]; simp; exact h3'), m1 a]
  have e27_4 : t4.getReg .x27 = BitVec.ofNat 64 ch := (r14 .x27 (by decide)).trans h27
  have e22_4 : t4.getReg .x22 = BitVec.ofNat 64 (0x70000 + 96 * lf + 32 * (if ch < 19 then 0 else ch - 19)) := (r14 .x22 (by decide)).trans h22
  have e3_4 : t4.getReg .x3 = 0x1000#64 := (r14 .x3 (by decide)).trans h3
  have e26_4 : t4.getReg .x26 = BitVec.ofNat 64 (L_MAX * (lf % 12) + (ch + 1) + 1) :=
    (r4 .x26 (by decide)).trans ((r3 .x26 (by decide)).trans ((r2 .x26 (by decide)).trans e26_1))
  have sChk := symRun_psteps_sound htChChkSym_g (CodeAt.sub codeAt_g_ht_tree 22 2 (by decide))
    (live_take (live_ht_sub 22 2 (by decide))) t4 p4 trivial
  set t5 := htChChkSym_g.res.toState t4 with ht5
  have r5 : RegsPreserved [.x5] t4 t5 := SymState.regsPreserved rfl t4 _
  have m5 : ∀ a, t5.getMem a = t4.getMem a := SymState.memEq_of_nil rfl t4 _
  have hult19 : (BitVec.ofNat 64 ch).ult 19#64 = decide (ch < 19) := by rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega)]; rfl
  obtain ⟨t6, ks, hks, sSave, p6, r6, e22_6, hChPre6, hHi6, m6⟩ :
      ∃ t6 ks, ks ≤ 7 ∧ PSteps kgGuestImage LivePC t5 ks ks t6 ∧ t6.pc = HT_G 35 ∧
        RegsPreserved [.x5, .x6, .x22, .x24] t5 t6 ∧
        t6.getReg .x22 = BitVec.ofNat 64 (0x70000 + 96 * lf + 32 * (if ch < 19 then 0 else ch + 1 - 19)) ∧
        (ch < 19 → ChainPreAt t6 (ch + 1) (es ++ [res.1])) ∧
        (19 ≤ ch → FoldBufAt t6 es ∧ NodeAt t6 (BitVec.ofNat 64 (0x70000 + 96 * lf + 32 * (ch - 19))) res.1) ∧
        MemEqOutside [(0x1610, 0x1740), (0x70000 + 96 * lf + 32 * (ch - 19), 0x70000 + 96 * lf + 32 * (ch - 19 + 1))] t5 t6 := by
    by_cases hlt19 : ch < 19
    · have p5 : t5.pc = HT_G 24 := by
        simp only [ht5, Result.toState_pc, htChChkSym_g.res, E.eval, CmpOp.eval, e27_4, hult19, decide_eq_true hlt19]; decide
      have e3_5 : t5.getReg .x3 = 0x1000#64 := (r5 .x3 (by decide)).trans e3_4
      have e27_5 : t5.getReg .x27 = BitVec.ofNat 64 ch := (r5 .x27 (by decide)).trans e27_4
      have hA0 : 0x1000#64 + (BitVec.ofNat 64 ch <<< (4 : Nat)) + 1552#64 = BitVec.ofNat 64 (0x1610 + 16 * ch) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, wof]; omega
      have hA8 : 0x1000#64 + (BitVec.ofNat 64 ch <<< (4 : Nat)) + 1560#64 = BitVec.ofNat 64 (0x1618 + 16 * ch) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, wof]; omega
      clear_value t5
      have sSL := symRun_psteps_sound htChSaveLowSym_g (CodeAt.sub codeAt_g_ht_tree 24 7 (by decide))
        (live_take (live_ht_sub 24 7 (by decide))) t5 p5 (by
          simp only [Result.obligsSafe, htChSaveLowSym_g.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval,
            e3_5, e27_5, show (4#64 : Word).toNat % 64 = 4 from rfl, hA0, hA8]
          refine ⟨?_, ?_⟩ <;> (apply safeAccessValid_of_nat; (rw [wof]; omega); (rw [wof]; omega); (left; rw [wof]; unfold VM_LO; omega))) (by decide +kernel)
      set t6 := htChSaveLowSym_g.res.toState t5 with ht6
      have m6 : MemEqOutside [(0x1610, 0x1740), (0x70000 + 96 * lf + 32 * (ch - 19), 0x70000 + 96 * lf + 32 * (ch - 19 + 1))] t5 t6 := by
        refine SymState.memEqOutside t5 _ fun kv hkv a ha => ?_
        have h0 := ha _ (List.mem_cons_self ..); simp only at h0
        simp only [htChSaveLowSym_g.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl <;> simp only [Addr.eval, E.eval, BinOp.eval, e3_5, e27_5, show (4#64 : Word).toNat % 64 = 4 from rfl, hA0, hA8] <;>
          rintro rfl <;> (rw [wof] at h0; omega)
      have m6_ne : ∀ a, a ≠ BitVec.ofNat 64 (0x1610 + 16 * ch) → a ≠ BitVec.ofNat 64 (0x1618 + 16 * ch) → t6.getMem a = t5.getMem a := fun a hne0 hne8 => by
        rw [ht6, Result.toState, SymState.toState_getMem, memEval_eq_of_ne]
        intro kv hkv; simp only [htChSaveLowSym_g.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl <;> simp only [Addr.eval, E.eval, BinOp.eval, e3_5, e27_5, show (4#64 : Word).toNat % 64 = 4 from rfl, hA0, hA8]
        exacts [hne8, hne0]
      refine ⟨t6, 7, le_rfl, sSL, rfl, SymState.regsPreserved (clob := [.x5, .x6, .x22, .x24]) rfl t5 _,
        by simp only [if_pos hlt19]; exact (SymState.regsPreserved (clob := [.x5, .x6, .x24]) rfl t5 _ .x22 (by decide)).trans ((r5 .x22 (by decide)).trans (by simpa [if_pos hlt19] using e22_4)),
        fun _ => ?_, fun hge => by omega, m6⟩
      obtain ⟨hlen, hm, hz0, hz1, hx24⟩ := hLow hlt19
      refine ⟨by simp [hlen], fun i hi => ?_, (m6 _ (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; simp; omega)).trans ((m5 _).trans ((hmem14 _ (by decide) (by decide) (by decide)).trans hz0)),
        (m6 _ (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; simp; omega)).trans ((m5 _).trans ((hmem14 _ (by decide) (by decide) (by decide)).trans hz1)), ?_⟩
      · by_cases hic : i = ch
        · subst hic
          have hget : (es ++ [res.1]).getD i 0 = res.1 := by simp [List.getD, List.getElem?_append_right (le_of_eq hlen), hlen]
          rw [hget]
          have hne08 : BitVec.ofNat 64 (0x1610 + 16 * i) ≠ BitVec.ofNat 64 (0x1618 + 16 * i) := by
            intro e; have := congrArg BitVec.toNat e; simp only [wof] at this; omega
          constructor
          · rw [ht6, Result.toState, SymState.toState_getMem]
            simp only [htChSaveLowSym_g.res, memEval, Addr.eval, E.eval, BinOp.eval, e3_5, e27_5, show (4#64 : Word).toNat % 64 = 4 from rfl, hA0, hA8, hne08, ↓reduceIte]
            exact (r5 .x28 (by decide)).trans hnd4.1
          · rw [ht6, Result.toState, SymState.toState_getMem]
            simp only [htChSaveLowSym_g.res, memEval, Addr.eval, E.eval, BinOp.eval, e3_5, e27_5, show (4#64 : Word).toNat % 64 = 4 from rfl, hA8, ↓reduceIte]
            exact (r5 .x29 (by decide)).trans hnd4.2.1
        · have hil : i < ch := by omega
          have hget : (es ++ [res.1]).getD i 0 = es.getD i 0 := by simp [List.getD, List.getElem?_append_left (by omega : i < es.length)]
          rw [hget]
          have hneA : ∀ off1 off2 : Nat, off1 ≤ 8 → off2 ≤ 8 → BitVec.ofNat 64 (0x1610 + off1 + 16 * i) ≠ BitVec.ofNat 64 (0x1610 + off2 + 16 * ch) :=
            fun o1 o2 ho1 ho2 e => by have := congrArg BitVec.toNat e; simp only [wof] at this; omega
          exact ⟨(m6_ne _ (hneA 0 0 (by omega) (by omega)) (hneA 0 8 (by omega) (by omega))).trans ((m5 _).trans ((hmem14 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hm i hil).1)),
                 (m6_ne _ (hneA 8 0 (by omega) (by omega)) (hneA 8 8 (by omega) (by omega))).trans ((m5 _).trans ((hmem14 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hm i hil).2))⟩
      · have e24_5 : t5.getReg .x24 = BitVec.ofNat 64 ((List.range ch).foldl (fun acc i => acc + nodeHiBit (es.getD i 0) * 2 ^ i) 0) :=
          (r5 .x24 (by decide)).trans ((r14 .x24 (by decide)).trans hx24)
        have e30_5 : t5.getReg .x30 = BitVec.ofNat 64 (nodeHiBit res.1) := (r5 .x30 (by decide)).trans hnd4.2.2
        have hfold_eq : (List.range (ch + 1)).foldl (fun acc i => acc + nodeHiBit ((es ++ [res.1]).getD i 0) * 2 ^ i) 0 =
            (List.range ch).foldl (fun acc i => acc + nodeHiBit (es.getD i 0) * 2 ^ i) 0 + nodeHiBit res.1 * 2 ^ ch := by
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          have hget : (es ++ [res.1]).getD ch 0 = res.1 := by simp [List.getD, List.getElem?_append_right (le_of_eq hlen), hlen]
          rw [hget, foldl_hi_snoc es res.1 ch (le_of_eq hlen.symm)]
        rw [hfold_eq]
        simp only [ht6, Result.toState_getReg, htChSaveLowSym_g.res, RegFile.get, E.eval, BinOp.eval, e24_5, e30_5, e27_5,
          bv_ofNat_toNat_of_lt (by omega : ch < 2 ^ 64), Nat.mod_eq_of_lt (by omega : ch < 64)]
        exact hi_or_bit _ _ ch (foldl_hi_lt es ch (by omega)) (nodeHiBit_lt2 res.1) hlt19
    · have p5 : t5.pc = HT_G 31 := by
        simp only [ht5, Result.toState_pc, htChChkSym_g.res, E.eval, CmpOp.eval, e27_4, hult19, decide_eq_false hlt19]; decide
      have e22_5 : t5.getReg .x22 = BitVec.ofNat 64 (0x70000 + 96 * lf + 32 * (ch - 19)) := by
        rw [r5 .x22 (by decide), e22_4, if_neg hlt19]
      clear_value t5
      have hA_off : ∀ o : Nat, o ≤ 16 → o % 8 = 0 →
          safeAccessValid (BitVec.ofNat 64 (0x70000 + 96 * lf + 32 * (ch - 19)) + BitVec.ofNat 64 o) 8 = true := fun o ho h8 => by
        rw [bv_ofNat_add]
        exact safeAccessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega), hMB]; omega)
          (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
          (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega))
      have sSH := symRun_psteps_sound htChSaveHiSym_g (CodeAt.sub codeAt_g_ht_tree 31 4 (by decide))
        (live_take (live_ht_sub 31 4 (by decide))) t5 p5 (by
          simp only [Result.obligsSafe, htChSaveHiSym_g.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, e22_5]
          exact ⟨hA_off 16 (by omega) rfl, hA_off 8 (by omega) rfl, hA_off 0 (by omega) rfl⟩) (by decide +kernel)
      set t6 := htChSaveHiSym_g.res.toState t5 with ht6
      have m6 : MemEqOutside [(0x1610, 0x1740), (0x70000 + 96 * lf + 32 * (ch - 19), 0x70000 + 96 * lf + 32 * (ch - 19 + 1))] t5 t6 := by
        refine SymState.memEqOutside t5 _ fun kv hkv a ha => ?_
        have h1' := ha _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)); simp only at h1'
        simp only [htChSaveHiSym_g.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, e22_5] <;> rintro rfl <;> (rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)] at h1'; simp at h1'; omega)
      refine ⟨t6, 4, by decide, sSH, rfl, SymState.regsPreserved (clob := [.x5, .x6, .x22, .x24]) rfl t5 _, ?_, fun h => absurd h hlt19, fun hge => ?_, m6⟩
      · simp only [if_neg hlt19, ht6, Result.toState_getReg, htChSaveHiSym_g.res, RegFile.get, E.eval, BinOp.eval, e22_5]
        apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
      · refine ⟨fun q hq => by
          have hE := (hfb4 hge).1 q hq
          have hk : ∀ off ≤ 64, t6.getMem (BitVec.ofNat 64 (0x3600 + 72 * q + off)) = t4.getMem (BitVec.ofNat 64 (0x3600 + 72 * q + off)) :=
            fun off hoff => (m6 _ (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (m5 _)
          exact ⟨(hk 0 (by omega)).trans hE.1, (hk 16 (by omega)).trans hE.2.1, (hk 40 (by omega)).trans hE.2.2.1,
                 (hk 48 (by omega)).trans hE.2.2.2.1, (hk 56 (by omega)).trans hE.2.2.2.2.1, (hk 64 (by omega)).trans hE.2.2.2.2.2⟩, ?_⟩
        rw [← e22_5]
        have a0 := FieldRun.read_reg htChSaveHiSym_g.res.st t5 (HT_G 35) .x22 0#64 (v := .reg .x28) rfl
        rw [BitVec.add_zero] at a0
        exact ⟨a0.trans ((r5 .x28 (by decide)).trans hnd4.1),
          (FieldRun.read_reg htChSaveHiSym_g.res.st t5 (HT_G 35) .x22 8#64 (v := .reg .x29) rfl).trans ((r5 .x29 (by decide)).trans hnd4.2.1),
          (FieldRun.read_reg htChSaveHiSym_g.res.st t5 (HT_G 35) .x22 16#64 (v := .reg .x30) rfl).trans ((r5 .x30 (by decide)).trans hnd4.2.2)⟩
  have sNx := symRun_psteps_sound htChNextSym_g (CodeAt.sub codeAt_g_ht_tree 35 3 (by decide))
    (live_take (live_ht_sub 35 3 (by decide))) t6 p6 trivial
  set t7 := htChNextSym_g.res.toState t6 with ht7
  have r7 : RegsPreserved [.x5, .x27] t6 t7 := SymState.regsPreserved rfl t6 _
  have m7 : ∀ a, t7.getMem a = t6.getMem a := SymState.memEq_of_nil rfl t6 _
  have e27_6 : t6.getReg .x27 = BitVec.ofNat 64 ch := (r6 .x27 (by decide)).trans ((r5 .x27 (by decide)).trans e27_4)
  have e27_7 : t7.getReg .x27 = BitVec.ofNat 64 (ch + 1) := by
    simp only [ht7, Result.toState_getReg, htChNextSym_g.res, RegFile.get, E.eval, BinOp.eval, e27_6]
    apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
  have hmem17 : MemEqOutside (kgChScr lf ch) s t7 := fun a ha => by
    simp only [kgChScr, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [m7 a, m6 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega),
        m5 a, hmem14 a (by omega) ha.2.1 ha.2.2.2]
  have hCoef7 : CoefAt t7 KG_COEF_A_G co := by
    have hk : ∀ off ≤ 800, t7.getMem (KG_COEF_A_G + BitVec.ofNat 64 off) = s.getMem (KG_COEF_A_G + BitVec.ofNat 64 off) := fun off hoff =>
      hmem17 _ (by simp only [kgChScr, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
        show KG_COEF_A_G = BitVec.ofNat 64 0x4200 from rfl, wadd, wof]; omega)
    exact ⟨hC.pos, hC.len, hC.lt, fun j hj => by
      obtain ⟨a0, a1, a2⟩ := hC.mem j hj
      rw [BitVec.add_assoc, bv_ofNat_add] at a1 a2
      exact ⟨(hk _ (by omega)).trans a0, by rw [BitVec.add_assoc, bv_ofNat_add]; exact (hk _ (by omega)).trans a1,
             by rw [BitVec.add_assoc, bv_ofNat_add]; exact (hk _ (by omega)).trans a2⟩, (hk 800 le_rfl).trans hC.last⟩
  refine ⟨2 + ks + 3, 2 + ks + 3, t7, by omega, ((sChk.trans sSave).trans sNx).of_eq (by simp [htChChkSym_g.res, htChNextSym_g.res])
    (by simp [htChChkSym_g.res, htChNextSym_g.res]), ?_,
    (r7 .x2 (by decide)).trans ((r6 .x2 (by decide)).trans ((r5 .x2 (by decide)).trans ((r14 .x2 (by decide)).trans h2))),
    (r7 .x3 (by decide)).trans ((r6 .x3 (by decide)).trans ((r5 .x3 (by decide)).trans e3_4)),
    (r7 .x21 (by decide)).trans ((r6 .x21 (by decide)).trans ((r5 .x21 (by decide)).trans ((r14 .x21 (by decide)).trans h21))),
    (r7 .x22 (by decide)).trans e22_6,
    (r7 .x23 (by decide)).trans ((r6 .x23 (by decide)).trans ((r5 .x23 (by decide)).trans ((r14 .x23 (by decide)).trans h23))),
    (r7 .x25 (by decide)).trans ((r6 .x25 (by decide)).trans ((r5 .x25 (by decide)).trans ((r14 .x25 (by decide)).trans h25))),
    (r7 .x26 (by decide)).trans ((r6 .x26 (by decide)).trans ((r5 .x26 (by decide)).trans e26_4)),
    e27_7, hCoef7, he4, fun hlt => ?_, fun hge => ?_, hmem17, ?_⟩
  · simp only [ht7, Result.toState_pc, htChNextSym_g.res, E.eval, BinOp.eval, CmpOp.eval, e27_6]
    have hadd1 : BitVec.ofNat 64 ch + 1#64 = BitVec.ofNat 64 (ch + 1) := by
      apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
    rw [hadd1, bv_ult_eq, bv_ofNat_toNat_of_lt (by omega)]
    by_cases hlt22 : ch + 1 < 22
    · rw [if_pos hlt22, if_pos (by simp; omega)]; decide
    · rw [if_neg hlt22, if_neg (by simp; omega)]; decide
  · obtain ⟨hl, hm, hz0, hz1, hx24⟩ := hChPre6 hlt
    exact ⟨hl, fun i hi => ⟨(m7 _).trans (hm i hi).1, (m7 _).trans (hm i hi).2⟩, (m7 _).trans hz0, (m7 _).trans hz1, (r7 .x24 (by decide)).trans hx24⟩
  · obtain ⟨hfb6, hnd6⟩ := hHi6 hge
    exact ⟨fun q hq => by
      have hE := hfb6 q hq
      exact ⟨(m7 _).trans hE.1, (m7 _).trans hE.2.1, (m7 _).trans hE.2.2.1, (m7 _).trans hE.2.2.2.1, (m7 _).trans hE.2.2.2.2.1, (m7 _).trans hE.2.2.2.2.2⟩,
      ⟨(m7 _).trans hnd6.1, (m7 _).trans hnd6.2.1, (m7 _).trans hnd6.2.2⟩, (hfb4 hge).2⟩
  · simp only [Cost, ExecCost.add, ORACLE_QUERY_RISCV_CYCLES, htChCallPolySym_g.res, htChCallFoldSym_g.res,
      htChChkSym_g.res, htChNextSym_g.res] at hc4 ⊢
    omega

private theorem memEqOutside_ch_to_lf {lf ch : Nat} (hch : ch < 22) {s t : MachineState}
    (h : MemEqOutside (kgChScr lf ch) s t) : MemEqOutside (kgLfScr lf) s t := fun a ha => by
  simp only [kgLfScr, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
  exact h a (by simp only [kgChScr, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)

/-- Full leaf `htLeafM 3 0 lf co false` at `HT_G 10..40`. -/
private theorem kg_ht_leaf_live (lf : Nat) (co : List Nat) (hlf : lf < 412) (hco_len : 1 ≤ co.length ∧ co.length ≤ 25)
    (s : MachineState) (hpc : s.pc = HT_G 10)
    (h2 : s.getReg .x2 = 0xfffd80#64) (h3 : s.getReg .x3 = 0x1000#64)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 (0x70000 + 96 * lf))
    (h23 : s.getReg .x23 = BitVec.ofNat 64 lf) (h25 : s.getReg .x25 = KG_COEF_A_G)
    (h26 : s.getReg .x26 = BitVec.ofNat 64 (L_MAX * (lf % 12) + 1))
    (hC : CoefAt s KG_COEF_A_G co) (hz0 : s.getMem 0x1740#64 = 0#64) (hz1 : s.getMem 0x1748#64 = 0#64) :
    LiveSimRun kgGuestImage s (htLeafM 3 0 lf co false) 99100 (fun t out c =>
      t.pc = (if lf + 1 < 412 then HT_G 4 else HT_G 41) ∧
      t.getReg .x2 = 0xfffd80#64 ∧ t.getReg .x3 = 0x1000#64 ∧
      t.getReg .x22 = BitVec.ofNat 64 (0x70000 + 96 * (lf + 1)) ∧
      t.getReg .x23 = BitVec.ofNat 64 (lf + 1) ∧ t.getReg .x25 = KG_COEF_A_G ∧
      t.getReg .x26 = BitVec.ofNat 64 (L_MAX * (lf % 12 + 1) + 1) ∧
      CoefAt t KG_COEF_A_G co ∧ out.1.length = 3 ∧ out.2 = [] ∧
      (∀ x ∈ out.1, InChain x) ∧
      (∀ j < 3, NodeAt t (BitVec.ofNat 64 (0x70000 + 96 * lf + 32 * j)) (out.1.getD j 0)) ∧
      t.getMem 0x1740#64 = 0#64 ∧ t.getMem 0x1748#64 = 0#64 ∧
      MemEqOutside (kgLfScr lf) s t ∧ Cost c 121100 924) := by
  have sLi := symRun_psteps_sound htLfInitSym_g (CodeAt.sub codeAt_g_ht_tree 10 5 (by decide))
    (live_take (live_ht_sub 10 5 (by decide))) s hpc trivial
  set t0 := htLfInitSym_g.res.toState s with ht0
  have r0 : RegsPreserved [.x5, .x21, .x24, .x27] s t0 := SymState.regsPreserved rfl s _
  have m0 : ∀ a, t0.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have p0 : t0.pc = HT_G 15 := rfl
  have e21_0 : t0.getReg .x21 = (3#64 <<< (12 : Nat)) ||| (BitVec.ofNat 64 lf <<< (16 : Nat)) := by
    simp only [ht0, Result.toState_getReg, htLfInitSym_g.res, RegFile.get, E.eval, BinOp.eval, h23]; rfl
  have e24_0 : t0.getReg .x24 = 0#64 := rfl
  have e27_0 : t0.getReg .x27 = 0#64 := rfl
  have hC0 : CoefAt t0 KG_COEF_A_G co := ⟨hC.pos, hC.len, hC.lt, fun j hj => by
    obtain ⟨a0, a1, a2⟩ := hC.mem j hj; exact ⟨(m0 _).trans a0, (m0 _).trans a1, (m0 _).trans a2⟩, (m0 _).trans hC.last⟩
  clear_value t0
  have hP1 := seqM_live (f := fun c => traceM (htChainM 3 0 lf c) false 42 0 (startOf co lf c))
    (I := fun k xs u => u.pc = HT_G 15 ∧ u.getReg .x2 = 0xfffd80#64 ∧ u.getReg .x3 = 0x1000#64 ∧
      u.getReg .x21 = (3#64 <<< (12 : Nat)) ||| (BitVec.ofNat 64 lf <<< (16 : Nat)) ∧
      u.getReg .x22 = BitVec.ofNat 64 (0x70000 + 96 * lf) ∧ u.getReg .x23 = BitVec.ofNat 64 lf ∧
      u.getReg .x25 = KG_COEF_A_G ∧ u.getReg .x26 = BitVec.ofNat 64 (L_MAX * (lf % 12) + k + 1) ∧
      u.getReg .x27 = BitVec.ofNat 64 k ∧ CoefAt u KG_COEF_A_G co ∧
      ChainPreAt u k (xs.map Prod.fst) ∧ MemEqOutside (kgLfScr lf) t0 u)
    (n := 19) (m := 4500) (K := 5500) (B := 42)
    (fun i xs u hi hlen hI => by
      obtain ⟨pu, u2, u3, u21, u22, u23, u25, u26, u27, uC, uPre, uMem⟩ := hI
      have hSt := kg_ht_ch_step_live lf i co (xs.map Prod.fst) hlf (by omega) hco_len u pu u2 u3 u21
        (by simpa [if_pos hi] using u22) u23 u25 u26 u27 uC (fun _ => uPre) (fun h => by omega) (fun h => by omega)
      rw [if_pos hi] at hSt
      refine hSt.conseq le_rfl ?_
      rintro v res c ⟨pv, v2, v3, v21, v22, v23, v25, v26, v27, vC, -, vPre, -, vMem, vc⟩ -
      rw [if_pos (by omega)] at pv; simp only [if_pos hi, Nat.mul_zero, Nat.add_zero] at v22
      exact ⟨⟨pv, v2, v3, v21, v22, v23, v25, v26, v27, vC, by simpa [List.map_append] using vPre hi,
        uMem.trans (memEqOutside_ch_to_lf (by omega) vMem)⟩, vc⟩)
    19 0 [] t0 rfl rfl ⟨p0, (r0 .x2 (by decide)).trans h2, (r0 .x3 (by decide)).trans h3, e21_0,
      (r0 .x22 (by decide)).trans h22, (r0 .x23 (by decide)).trans h23, (r0 .x25 (by decide)).trans h25,
      (r0 .x26 (by decide)).trans (by simpa using h26), e27_0, hC0,
      ⟨rfl, fun _ h => by omega, (m0 _).trans hz0, (m0 _).trans hz1, e24_0⟩, fun _ _ => rfl⟩
  unfold htLeafM
  rw [show foldA 3 = 19 by decide, show htW 3 - 1 = 42 by decide]
  refine LiveSimRun.steps_run sLi (LiveSimRun.bind_flat hP1 (m₂ := 13510) ?_) (by simp [htLfInitSym_g.res])
  rintro t1 cs c1 ⟨⟨p1, t1_2, t1_3, t1_21, t1_22, t1_23, t1_25, t1_26, t1_27, t1_C, t1_Pre, t1_Mem⟩, hcs_len, hc1⟩ -
  simp only [List.nil_append] at t1_Pre
  set es := cs.map Prod.fst
  have hP2 := seqM_live (f := fun k => traceM (foldChainM 3 0 lf (19 + k) es) false 42 0 (startOf co lf (19 + k)))
    (I := fun k ys u => u.pc = (if k < 3 then HT_G 15 else HT_G 38) ∧
      u.getReg .x2 = 0xfffd80#64 ∧ u.getReg .x3 = 0x1000#64 ∧
      u.getReg .x21 = (3#64 <<< (12 : Nat)) ||| (BitVec.ofNat 64 lf <<< (16 : Nat)) ∧
      u.getReg .x22 = BitVec.ofNat 64 (0x70000 + 96 * lf + 32 * k) ∧
      u.getReg .x23 = BitVec.ofNat 64 lf ∧ u.getReg .x25 = KG_COEF_A_G ∧
      u.getReg .x26 = BitVec.ofNat 64 (L_MAX * (lf % 12) + (19 + k) + 1) ∧
      u.getReg .x27 = BitVec.ofNat 64 (19 + k) ∧ CoefAt u KG_COEF_A_G co ∧
      (k = 0 → ChainEndsAt u es) ∧ (0 < k → FoldBufAt u es) ∧
      (∀ j < k, NodeAt u (BitVec.ofNat 64 (0x70000 + 96 * lf + 32 * j)) ((ys.map Prod.fst).getD j 0)) ∧
      (∀ x ∈ ys.map Prod.fst, InChain x) ∧
      u.getMem 0x1740#64 = 0#64 ∧ u.getMem 0x1748#64 = 0#64 ∧
      MemEqOutside (kgLfScr lf) t1 u)
    (n := 3) (m := 4500) (K := 5500) (B := 42)
    (fun i ys u hi hlen hI => by
      obtain ⟨pu, u2, u3, u21, u22, u23, u25, u26, u27, uC, uCe, uFb, uNd, uIn, uz0, uz1, uMem⟩ := hI
      rw [if_pos hi] at pu
      have hSt := kg_ht_ch_step_live lf (19 + i) co es hlf (by omega) hco_len u pu u2 u3 u21
        (by simpa [show ¬ 19 + i < 19 by omega] using u22) u23 u25 u26 u27 uC
        (fun h => by omega) (fun h => uCe (by omega)) (fun h => uFb (by omega))
      rw [if_neg (by omega)] at hSt
      refine hSt.conseq le_rfl ?_
      rintro v res c ⟨pv, v2, v3, v21, v22, v23, v25, v26, v27, vC, -, -, vHi, vMem, vc⟩ -
      obtain ⟨vFb, vNd, hInRes⟩ := vHi (by omega)
      have h1740 : v.getMem 0x1740#64 = 0#64 := (vMem _ (by simp only [kgChScr, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; simp; omega)).trans uz0
      have h1748 : v.getMem 0x1748#64 = 0#64 := (vMem _ (by simp only [kgChScr, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; simp; omega)).trans uz1
      refine ⟨⟨by simpa [show 19 + i + 1 < 22 ↔ i + 1 < 3 by omega] using pv, v2, v3, v21,
        by simpa [show ¬ 19 + i < 19 by omega, show 19 + i + 1 - 19 = i + 1 by omega] using v22, v23, v25,
        by simpa [show 19 + (i + 1) = 19 + i + 1 by omega] using v26,
        by simpa [show 19 + (i + 1) = 19 + i + 1 by omega] using v27, vC,
        fun h => by omega, fun _ => vFb, fun j hj => ?_, ?_, h1740, h1748,
        uMem.trans (memEqOutside_ch_to_lf (by omega) vMem)⟩, vc⟩
      · by_cases hji : j = i
        · subst hji
          have hget : ((ys ++ [res]).map Prod.fst).getD j 0 = res.1 := by
            rw [List.map_append, List.getD, List.getElem?_append_right (by rw [List.length_map, hlen])]
            simp [hlen]
          rw [hget]; simpa [show 19 + j - 19 = j by omega] using vNd
        · have hltj : j < i := by omega
          have hget : ((ys ++ [res]).map Prod.fst).getD j 0 = (ys.map Prod.fst).getD j 0 := by
            rw [List.map_append, List.getD, List.getD, List.getElem?_append_left (by simp [hlen]; omega)]
          rw [hget]
          obtain ⟨a0, a1, a2⟩ := uNd j hltj
          have hkeep : ∀ o : Nat, o ≤ 16 → v.getMem (BitVec.ofNat 64 (0x70000 + 96 * lf + 32 * j) + BitVec.ofNat 64 o) =
              u.getMem (BitVec.ofNat 64 (0x70000 + 96 * lf + 32 * j) + BitVec.ofNat 64 o) := fun o ho =>
            vMem _ (by simp only [kgChScr, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
                       rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
          have hk0 := hkeep 0 (by omega); simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hk0
          exact ⟨hk0.trans a0, (hkeep 8 (by omega)).trans a1, (hkeep 16 (by omega)).trans a2⟩
      · intro x hx; simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact uIn x hx
        · exact hInRes)
    3 0 [] t1 rfl rfl ⟨by simpa using p1, t1_2, t1_3, t1_21, by simpa using t1_22, t1_23, t1_25, t1_26, t1_27, t1_C,
      fun _ => t1_Pre, fun h => by omega, fun _ h => by omega, fun _ h => by simp at h, t1_Pre.2.2.1, t1_Pre.2.2.2.1, fun _ _ => rfl⟩
  have hP2_shift : seqM (fun c => traceM (foldChainM 3 0 lf c es) false 42 0 (startOf co lf c)) 3 19 =
      seqM (fun k => traceM (foldChainM 3 0 lf (19 + k) es) false 42 0 (startOf co lf (19 + k))) 3 0 :=
    seqM_shift (fun c => traceM (foldChainM 3 0 lf c es) false 42 0 (startOf co lf c)) 3 19
  rw [hP2_shift]
  have hMapEq : (do let ts ← seqM (fun k => traceM (foldChainM 3 0 lf (19 + k) es) false 42 0 (startOf co lf (19 + k))) 3 0
                    pure (ts.map Prod.fst, if false = true then (cs ++ ts).map Prod.snd else [])) =
      (fun ts => (ts.map Prod.fst, [])) <$> seqM (fun k => traceM (foldChainM 3 0 lf (19 + k) es) false 42 0 (startOf co lf (19 + k))) 3 0 := by
    simp only [Bool.false_eq_true, ↓reduceIte, map_eq_bind_pure_comp]; rfl
  rw [hMapEq]
  refine ((hP2.map (fun ts => (ts.map Prod.fst, []))).then_steps_var (M := 3) ?_).conseq (by omega) (fun _ _ _ h _ => h)
  rintro t2 out c2 ⟨ts, ⟨⟨p2, t2_2, t2_3, _, t2_22, t2_23, t2_25, t2_26, _, t2_C, _, _, t2_Nd, t2_In, t2_z0, t2_z1, t2_Mem⟩, hts_len, hc2⟩, rfl⟩ -
  simp only [List.nil_append, lt_self_iff_false, ↓reduceIte] at p2 t2_Nd t2_In
  have sLfNx := symRun_psteps_sound htLfNextSym_g (CodeAt.sub codeAt_g_ht_tree 38 3 (by decide))
    (live_take (live_ht_sub 38 3 (by decide))) t2 p2 trivial
  set t3 := htLfNextSym_g.res.toState t2 with ht3
  have r3 : RegsPreserved [.x5, .x23] t2 t3 := SymState.regsPreserved rfl t2 _
  have m3 : ∀ a, t3.getMem a = t2.getMem a := SymState.memEq_of_nil rfl t2 _
  refine ⟨3, 3, t3, le_rfl, sLfNx, ?_,
    (r3 .x2 (by decide)).trans t2_2, (r3 .x3 (by decide)).trans t2_3,
    (r3 .x22 (by decide)).trans (by simpa [show 0x70000 + 96 * lf + 32 * 3 = 0x70000 + 96 * (lf + 1) by omega] using t2_22),
    by simp only [ht3, Result.toState_getReg, htLfNextSym_g.res, RegFile.get, E.eval, BinOp.eval, t2_23]; apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega,
    (r3 .x25 (by decide)).trans t2_25,
    (r3 .x26 (by decide)).trans (by simpa [L_MAX, show 22 * (lf % 12) + (19 + 3) + 1 = 22 * (lf % 12 + 1) + 1 by omega] using t2_26),
    ⟨t2_C.pos, t2_C.len, t2_C.lt, fun j hj => by obtain ⟨a, b, c⟩ := t2_C.mem j hj; exact ⟨(m3 _).trans a, (m3 _).trans b, (m3 _).trans c⟩, (m3 _).trans t2_C.last⟩,
    by simp [hts_len], rfl, t2_In, fun j hj => by obtain ⟨a, b, c⟩ := t2_Nd j hj; exact ⟨(m3 _).trans a, (m3 _).trans b, (m3 _).trans c⟩,
    (m3 _).trans t2_z0, (m3 _).trans t2_z1, fun a ha => (m3 a).trans ((t2_Mem a ha).trans ((t1_Mem a ha).trans (m0 a))), ?_⟩
  · simp only [ht3, Result.toState_pc, htLfNextSym_g.res, E.eval, BinOp.eval, CmpOp.eval, t2_23]
    have hadd1 : BitVec.ofNat 64 lf + 1#64 = BitVec.ofNat 64 (lf + 1) := by
      apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
    rw [hadd1, bv_ult_eq, bv_ofNat_toNat_of_lt (by omega)]
    by_cases h412 : lf + 1 < 412
    · rw [if_pos h412, if_pos (by simp; omega)]; decide
    · rw [if_neg h412, if_neg (by simp; omega)]; decide
  · simp only [Cost, ExecCost.add, ORACLE_QUERY_RISCV_CYCLES, htLfInitSym_g.res, htLfNextSym_g.res] at hc1 hc2 ⊢
    omega

/-- One group of leaves (`g < 35`, `grpLeaves 3 g` leaves starting at `12 * g`) at `HT_G 4`. -/
private theorem kg_ht_group_live (seed : BitVec 128) (g : Nat) (hg : g < 35)
    (s : MachineState) (hpc : s.pc = HT_G 4)
    (h2 : s.getReg .x2 = 0xfffd80#64) (h3 : s.getReg .x3 = 0x1000#64)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 (0x70000 + 96 * (12 * g)))
    (h23 : s.getReg .x23 = BitVec.ofNat 64 (12 * g)) (h25 : s.getReg .x25 = KG_COEF_A_G)
    (hseed : SkSeedInMem s seed) (hz0 : s.getMem 0x1740#64 = 0#64) (hz1 : s.getMem 0x1748#64 = 0#64) :
    LiveSimRun kgGuestImage s
      (do let co ← coefsM seed 3 0 g; seqM (fun j => htLeafM 3 0 (12 * g + j) co false) (grpLeaves 3 g) 0)
      (143600 + grpLeaves 3 g * 99150) (fun t lvs c =>
      t.pc = (if g + 1 < 35 then HT_G 4 else HT_G 41) ∧
      t.getReg .x2 = 0xfffd80#64 ∧ t.getReg .x3 = 0x1000#64 ∧
      t.getReg .x22 = BitVec.ofNat 64 (0x70000 + 96 * (12 * g + grpLeaves 3 g)) ∧
      t.getReg .x23 = BitVec.ofNat 64 (12 * g + grpLeaves 3 g) ∧ t.getReg .x25 = KG_COEF_A_G ∧
      lvs.length = grpLeaves 3 g ∧
      (∀ j < grpLeaves 3 g, (lvs.getD j ([], [])).1.length = 3 ∧
        (∀ x ∈ (lvs.getD j ([], [])).1, InChain x) ∧
        (∀ k < 3, NodeAt t (BitVec.ofNat 64 (0x70000 + 96 * (12 * g + j) + 32 * k)) ((lvs.getD j ([], [])).1.getD k 0))) ∧
      t.getMem 0x1740#64 = 0#64 ∧ t.getMem 0x1748#64 = 0#64 ∧
      MemEqOutside [(0x1000, 0x1740), (0x3600, 0x38d0), (0x4000, 0x4528),
                    (0x70000 + 96 * (12 * g), 0x70000 + 96 * (12 * g + grpLeaves 3 g)), (0xfffd70, 0xfffd80)] s t ∧
      Cost c (206100 + grpLeaves 3 g * 121150) (grpCalls 3 g + grpLeaves 3 g * 924)) := by
  have hgl_eq : grpLeaves 3 g = if g = 34 then 4 else 12 := by
    unfold grpLeaves; have : htN 3 = 412 := rfl; rw [this]; split_ifs <;> omega
  have hgl_bd : 1 ≤ grpLeaves 3 g ∧ grpLeaves 3 g ≤ 12 := by split_ifs at hgl_eq <;> omega
  have h12_end : 12 * g + grpLeaves 3 g ≤ 412 := by split_ifs at hgl_eq <;> omega
  have sMod := symRun_psteps_sound htModSym_g (CodeAt.sub codeAt_g_ht_tree 4 3 (by decide))
    (live_take (live_ht_sub 4 3 (by decide))) s hpc trivial
  set t1 := htModSym_g.res.toState s with ht1
  have r1 : RegsPreserved [.x5, .x6] s t1 := SymState.regsPreserved rfl s _
  have m1 : ∀ a, t1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have p1 : t1.pc = HT_G 7 := by
    simp only [ht1, Result.toState_pc, htModSym_g.res, E.eval, BinOp.eval, CmpOp.eval, h23,
      rv64_remu_ofNat (12 * g) 12 (by omega) (by decide) (by decide), show 12 * g % 12 = 0 by omega]; decide
  have e6_1 : t1.getReg .x6 = 12#64 := rfl
  clear_value t1
  have sDiv := symRun_psteps_sound htDivSym_g (CodeAt.sub codeAt_g_ht_tree 7 2 (by decide))
    (live_take (live_ht_sub 7 2 (by decide))) t1 p1 trivial
  set t2 := htDivSym_g.res.toState t1 with ht2
  have r2 : RegsPreserved [.x1, .x12] t1 t2 := SymState.regsPreserved rfl t1 _
  have m2 : ∀ a, t2.getMem a = t1.getMem a := SymState.memEq_of_nil rfl t1 _
  have p2 : t2.pc = KG_PC_coefs_g := rfl
  have e1_2 : t2.getReg .x1 = HT_G 9 := rfl
  have e12_2 : t2.getReg .x12 = BitVec.ofNat 64 g := by
    simp only [ht2, Result.toState_getReg, htDivSym_g.res, RegFile.get, E.eval, BinOp.eval,
      (r1 .x23 (by decide)).trans h23, e6_1, rv64_divu_ofNat (12 * g) 12 (by omega) (by decide) (by decide),
      show 12 * g / 12 = g by omega]
  have r12 : RegsPreserved [.x1, .x5, .x6, .x12] s t2 := r1.trans r2 (by decide) (by decide)
  have m12 : ∀ a, t2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  clear_value t2
  have hCf := kg_coefs_live t2 p2 seed g hg
    (by unfold StackMS; rw [r12 .x2 (by decide), h2]; decide) (by rw [r12 .x2 (by decide), h2]; decide)
    ((r12 .x3 (by decide)).trans h3)
    ⟨(m12 _).trans hseed.1, (m12 _).trans hseed.2⟩ e12_2 ((r12 .x25 (by decide)).trans h25)
  refine LiveSimRun.steps_run (sMod.trans sDiv) (LiveSimRun.bind_flat hCf (m₂ := 1 + grpLeaves 3 g * 99150) ?_)
    (by simp [htModSym_g.res, htDivSym_g.res]; omega)
  rintro t3 co c3 ⟨⟨p3, r3, m3⟩, hC3, hco_len, hc3⟩ -
  have p3' : t3.pc = HT_G 9 := p3.trans (by rw [e1_2]; decide)
  have sX := symRun_psteps_sound htXEvalSym_g (CodeAt.sub codeAt_g_ht_tree 9 1 (by decide))
    (live_take (live_ht_sub 9 1 (by decide))) t3 p3' trivial
  set t4 := htXEvalSym_g.res.toState t3 with ht4
  have r4 : RegsPreserved [.x26] t3 t4 := SymState.regsPreserved rfl t3 _
  have m4 : ∀ a, t4.getMem a = t3.getMem a := SymState.memEq_of_nil rfl t3 _
  have r14 : RegsPreserved ([.x1, .x26] ++ kgCfClob_g) s t4 := (r12.trans r3 (by decide) (by decide)).trans r4 (fun _ h => h) (by decide)
  have m14 : MemEqOutside [(0x1000, 0x1040), (0x4000, 0x4528), (0xfffd70, 0xfffd80)] s t4 := fun a ha => by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [m4 a, m3 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, stk, r12 .x2 (by decide), h2]; simp; omega), m12 a]
  have hco_bd : 1 ≤ co.length ∧ co.length ≤ 25 := by rw [hco_len]; unfold grpCoefs; rw [hgl_eq]; split_ifs <;> omega
  have p4 : t4.pc = HT_G 10 := rfl
  have e26_4 : t4.getReg .x26 = 1#64 := rfl
  have hC4 : CoefAt t4 KG_COEF_A_G co := ⟨hC3.pos, hC3.len, hC3.lt, fun j hj => by
    obtain ⟨a, b, c⟩ := hC3.mem j hj; exact ⟨(m4 _).trans a, (m4 _).trans b, (m4 _).trans c⟩, (m4 _).trans hC3.last⟩
  clear_value t4
  have hSeq := seqM_live (f := fun j => htLeafM 3 0 (12 * g + j) co false)
    (I := fun k ys u => u.pc = (if k = 0 then HT_G 10 else if 12 * g + k < 412 then HT_G 4 else HT_G 41) ∧
      u.getReg .x2 = 0xfffd80#64 ∧ u.getReg .x3 = 0x1000#64 ∧
      u.getReg .x22 = BitVec.ofNat 64 (0x70000 + 96 * (12 * g + k)) ∧
      u.getReg .x23 = BitVec.ofNat 64 (12 * g + k) ∧ u.getReg .x25 = KG_COEF_A_G ∧
      u.getReg .x26 = BitVec.ofNat 64 (L_MAX * k + 1) ∧ CoefAt u KG_COEF_A_G co ∧
      (∀ j < k, (ys.getD j ([], [])).1.length = 3 ∧
        (∀ x ∈ (ys.getD j ([], [])).1, InChain x) ∧
        (∀ m < 3, NodeAt u (BitVec.ofNat 64 (0x70000 + 96 * (12 * g + j) + 32 * m)) ((ys.getD j ([], [])).1.getD m 0))) ∧
      u.getMem 0x1740#64 = 0#64 ∧ u.getMem 0x1748#64 = 0#64 ∧
      MemEqOutside [(0x1000, 0x1740), (0x3600, 0x38d0), (0x70000 + 96 * (12 * g), 0x70000 + 96 * (12 * g + k)), (0xfffd70, 0xfffd80)] t4 u)
    (n := grpLeaves 3 g) (m := 99150) (K := 121150) (B := 924)
    (fun j ys u hj hlen hI => by
      obtain ⟨pu, u2, u3, u22, u23, u25, u26, uC, uYs, uz0, uz1, uMem⟩ := hI
      have hlf_lt : 12 * g + j < 412 := by omega
      have hmod_j : (12 * g + j) % 12 = j := by omega
      obtain ⟨u', kpre, cpre, hkpre, hcpre, sPre, pu', u2', u3', u22', u23', u25', u26', uC', uz0', uz1', uMem'⟩ :
          ∃ u' kpre cpre, kpre ≤ 3 ∧ cpre ≤ 6 ∧ PSteps kgGuestImage LivePC u kpre cpre u' ∧ u'.pc = HT_G 10 ∧
          u'.getReg .x2 = 0xfffd80#64 ∧ u'.getReg .x3 = 0x1000#64 ∧
          u'.getReg .x22 = BitVec.ofNat 64 (0x70000 + 96 * (12 * g + j)) ∧
          u'.getReg .x23 = BitVec.ofNat 64 (12 * g + j) ∧ u'.getReg .x25 = KG_COEF_A_G ∧
          u'.getReg .x26 = BitVec.ofNat 64 (L_MAX * ((12 * g + j) % 12) + 1) ∧ CoefAt u' KG_COEF_A_G co ∧
          u'.getMem 0x1740#64 = 0#64 ∧ u'.getMem 0x1748#64 = 0#64 ∧ (∀ a, u'.getMem a = u.getMem a) := by
        cases j with
        | zero =>
          simp only [↓reduceIte] at pu
          exact ⟨u, 0, 0, by omega, by omega, PSteps.refl u, pu, u2, u3, u22, u23, u25, by simpa [hmod_j] using u26, uC, uz0, uz1, fun _ => rfl⟩
        | succ j' =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, hlf_lt] at pu
          have sM := symRun_psteps_sound htModSym_g (CodeAt.sub codeAt_g_ht_tree 4 3 (by decide))
            (live_take (live_ht_sub 4 3 (by decide))) u pu trivial
          set u' := htModSym_g.res.toState u with hu'
          have rM : RegsPreserved [.x5, .x6] u u' := SymState.regsPreserved rfl u _
          have mM : ∀ a, u'.getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
          have hne0 : (BitVec.ofNat 64 ((12 * g + (j' + 1)) % 12) != 0#64) = true := by
            rw [bne_iff_ne]; intro e; have := congrArg BitVec.toNat e; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
          have pu' : u'.pc = HT_G 10 := by
            simp only [hu', Result.toState_pc, htModSym_g.res, E.eval, BinOp.eval, CmpOp.eval, u23,
              rv64_remu_ofNat (12 * g + (j' + 1)) 12 (by omega) (by decide) (by decide), hne0]; decide
          exact ⟨u', 3, 6, le_rfl, le_rfl, sM.of_eq rfl (by simp [htModSym_g.res]), pu',
            (rM .x2 (by decide)).trans u2, (rM .x3 (by decide)).trans u3, (rM .x22 (by decide)).trans u22,
            (rM .x23 (by decide)).trans u23, (rM .x25 (by decide)).trans u25,
            (rM .x26 (by decide)).trans (by simpa [hmod_j] using u26),
            ⟨uC.pos, uC.len, uC.lt, fun k hk => by obtain ⟨a, b, c⟩ := uC.mem k hk; exact ⟨(mM _).trans a, (mM _).trans b, (mM _).trans c⟩, (mM _).trans uC.last⟩,
            (mM _).trans uz0, (mM _).trans uz1, mM⟩
      have hLf := kg_ht_leaf_live (12 * g + j) co hlf_lt hco_bd u' pu' u2' u3' u22' u23' u25' u26' uC' uz0' uz1'
      refine (LiveSimRun.steps_then sPre hLf).conseq (by omega) ?_
      rintro v out c ⟨c', ⟨pv, v2, v3, v22, v23, v25, v26, vC, hlen_out, -, hIn_out, hNd_out, vz0, vz1, vMem, vc⟩, -, rfl⟩ -
      refine ⟨⟨by simpa [show j + 1 ≠ 0 by omega, show 12 * g + j + 1 = 12 * g + (j + 1) by omega] using pv,
        v2, v3, by simpa [show 12 * g + j + 1 = 12 * g + (j + 1) by omega] using v22,
        by simpa [show 12 * g + j + 1 = 12 * g + (j + 1) by omega] using v23, v25,
        by simpa [hmod_j] using v26, vC, fun i hi => ?_, vz0, vz1, fun a ha => ?_⟩, ?_⟩
      · by_cases hij : i = j
        · subst hij
          have hget : (ys ++ [out]).getD i ([], []) = out := by simp [List.getD, List.getElem?_append_right (le_of_eq hlen), hlen]
          rw [hget]; exact ⟨hlen_out, hIn_out, hNd_out⟩
        · have hlti : i < j := by omega
          have hget : (ys ++ [out]).getD i ([], []) = ys.getD i ([], []) := by simp [List.getD, List.getElem?_append_left (by omega : i < ys.length)]
          rw [hget]
          obtain ⟨h1, h2, h3⟩ := uYs i hlti
          refine ⟨h1, h2, fun m hm => ?_⟩
          obtain ⟨a0, a1, a2⟩ := h3 m hm
          have hk : ∀ o : Nat, o ≤ 16 → v.getMem (BitVec.ofNat 64 (0x70000 + 96 * (12 * g + i) + 32 * m) + BitVec.ofNat 64 o) =
              u.getMem (BitVec.ofNat 64 (0x70000 + 96 * (12 * g + i) + 32 * m) + BitVec.ofNat 64 o) := fun o ho =>
            (vMem _ (by simp only [kgLfScr, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
                        rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)).trans (uMem' _)
          have hk0 := hk 0 (by omega); simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hk0
          exact ⟨hk0.trans a0, (hk 8 (by omega)).trans a1, (hk 16 (by omega)).trans a2⟩
      · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
        rw [vMem a (by simp only [kgLfScr, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega),
            uMem' a, uMem a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)]
      · simp only [Cost, ExecCost.add, ORACLE_QUERY_RISCV_CYCLES] at vc ⊢; omega)
    (grpLeaves 3 g) 0 [] t4 (by omega) rfl ⟨by simp [p4], (r14 .x2 (by decide)).trans h2, (r14 .x3 (by decide)).trans h3,
      by simpa using (r14 .x22 (by decide)).trans h22, by simpa using (r14 .x23 (by decide)).trans h23,
      (r14 .x25 (by decide)).trans h25, by simpa using e26_4, hC4, fun _ h => by omega,
      (m14 _ (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; decide)).trans hz0,
      (m14 _ (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; decide)).trans hz1,
      fun _ _ => rfl⟩
  refine (LiveSimRun.steps_then sX hSeq).conseq (by simp [htXEvalSym_g.res]) ?_
  rintro t5 lvs c5 ⟨c5', ⟨⟨p5, t5_2, t5_3, t5_22, t5_23, t5_25, _, _, t5_Ys, t5_z0, t5_z1, t5_Mem⟩, hlvs_len, hc5⟩, -, rfl⟩ -
  simp only [List.nil_append, show grpLeaves 3 g ≠ 0 by omega, ↓reduceIte] at p5 t5_Ys
  have hcond : (12 * g + grpLeaves 3 g < 412) ↔ (g + 1 < 35) := by split_ifs at hgl_eq <;> omega
  refine ⟨by simpa [hcond] using p5, t5_2, t5_3, t5_22, t5_23, t5_25, hlvs_len, t5_Ys, t5_z0, t5_z1, fun a ha => ?_, ?_⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [t5_Mem a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega),
        m14 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)]
  · simp only [Cost, ExecCost.add, ORACLE_QUERY_RISCV_CYCLES, htModSym_g.res, htDivSym_g.res, htXEvalSym_g.res] at hc3 hc5 ⊢
    omega

/-- Full `KG_ht_tree_g` (`0x1c44` -> `KG_PC_ms_enter_g`): computes `htLeavesM seed 3 0 none`, writes `EndsAt t 3 lv.1`, sets `ra = 0x1008`, and jumps to `ms_enter`. -/
theorem kg_htTree_live (seed : BitVec 128) (s : MachineState) (hpc : s.pc = KG_PC_ht_tree_g)
    (h2 : s.getReg .x2 = 0xfffd80#64) (h3 : s.getReg .x3 = 0x1000#64)
    (hseed : SkSeedInMem s seed) (hz0 : s.getMem 0x1740#64 = 0#64) (hz1 : s.getMem 0x1748#64 = 0#64) :
    LiveSimRun kgGuestImage s (htLeavesM seed 3 0 none) 47000000 (fun t lv c =>
      t.pc = KG_PC_ms_enter_g ∧ t.getReg .x1 = 0x1008#64 ∧
      t.getReg .x2 = 0xfffd80#64 ∧ t.getReg .x3 = 0x1000#64 ∧
      EndsAt t 3 lv.1 ∧ MemEqOutside kgHtScr s t ∧
      Cost c 58200000 (trBl 3)) := by
  have sIn := symRun_psteps_sound htInitSym_g (CodeAt.sub codeAt_g_ht_tree 0 4 (by decide))
    (live_take (live_ht_sub 0 4 (by decide))) s (hpc.trans (by decide)) trivial
  set t0 := htInitSym_g.res.toState s with ht0
  have r0 : RegsPreserved [.x22, .x23, .x25] s t0 := SymState.regsPreserved rfl s _
  have m0 : ∀ a, t0.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have p0 : t0.pc = HT_G 4 := rfl
  have e22_0 : t0.getReg .x22 = 0x70000#64 := rfl
  have e23_0 : t0.getReg .x23 = 0#64 := rfl
  have e25_0 : t0.getReg .x25 = KG_COEF_A_G := rfl
  clear_value t0
  have hSeq := seqM_live (f := fun g => do let co ← coefsM seed 3 0 g; seqM (fun j => htLeafM 3 0 (12 * g + j) co (none == some (12 * g + j))) (grpLeaves 3 g) 0)
    (I := fun k gs u => u.pc = (if k < 35 then HT_G 4 else HT_G 41) ∧
      u.getReg .x2 = 0xfffd80#64 ∧ u.getReg .x3 = 0x1000#64 ∧
      u.getReg .x22 = BitVec.ofNat 64 (0x70000 + 96 * (if k < 35 then 12 * k else 412)) ∧
      u.getReg .x23 = BitVec.ofNat 64 (if k < 35 then 12 * k else 412) ∧ u.getReg .x25 = KG_COEF_A_G ∧
      gs.flatten.length = (if k < 35 then 12 * k else 412) ∧
      (∀ lf < (if k < 35 then 12 * k else 412), (gs.flatten.getD lf ([], [])).1.length = 3 ∧
        (∀ x ∈ (gs.flatten.getD lf ([], [])).1, InChain x) ∧
        (∀ m < 3, NodeAt u (BitVec.ofNat 64 (0x70000 + 96 * lf + 32 * m)) ((gs.flatten.getD lf ([], [])).1.getD m 0))) ∧
      u.getMem 0x1740#64 = 0#64 ∧ u.getMem 0x1748#64 = 0#64 ∧
      MemEqOutside [(0x1000, 0x1740), (0x3600, 0x38d0), (0x4000, 0x4528),
                    (0x70000, 0x70000 + 96 * (if k < 35 then 12 * k else 412)), (0xfffd70, 0xfffd80)] t0 u)
    (n := 35) (m := 1333400) (K := 1659900) (B := 11101)
    (fun g gs u hg hlen hI => by
      obtain ⟨pu, u2, u3, u22, u23, u25, hfl_len, hLf, uz0, uz1, uMem⟩ := hI
      rw [if_pos hg] at pu u22 u23 hfl_len hLf uMem
      have hseed_u : SkSeedInMem u seed := ⟨(uMem _ (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, show (16#64 : Word).toNat = 16 from rfl]; omega)).trans ((m0 _).trans hseed.1),
        (uMem _ (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, show (24#64 : Word).toNat = 24 from rfl]; omega)).trans ((m0 _).trans hseed.2)⟩
      have hG := kg_ht_group_live seed g hg u pu u2 u3 u22 u23 u25 hseed_u uz0 uz1
      have hgl_eq : grpLeaves 3 g = if g = 34 then 4 else 12 := by unfold grpLeaves; have : htN 3 = 412 := rfl; rw [this]; split_ifs <;> omega
      have hgc_eq : grpCalls 3 g = if g = 34 then 5 else 13 := by unfold grpCalls; rw [hgl_eq]; split_ifs <;> omega
      have hnext : 12 * g + grpLeaves 3 g = if g + 1 < 35 then 12 * (g + 1) else 412 := by split_ifs at hgl_eq ⊢ <;> omega
      refine hG.conseq (by split_ifs at hgl_eq <;> omega) ?_
      rintro v lvs c ⟨pv, v2, v3, v22, v23, v25, hlvs_len, vLvs, vz0, vz1, vMem, vc⟩ -
      refine ⟨⟨pv, v2, v3, by rwa [← hnext], by rwa [← hnext], v25,
        by simp [List.flatten_append, hfl_len, hlvs_len, hnext], fun lf hlf => ?_, vz0, vz1, fun a ha => ?_⟩, ?_⟩
      · rw [← hnext] at hlf
        by_cases hlt : lf < 12 * g
        · have hget : (gs ++ [lvs]).flatten.getD lf ([], []) = gs.flatten.getD lf ([], []) := by
            simp [List.flatten_append, List.getD, List.getElem?_append_left (by omega : lf < gs.flatten.length)]
          rw [hget]
          obtain ⟨h1, h2, h3⟩ := hLf lf hlt
          refine ⟨h1, h2, fun m hm => ?_⟩
          obtain ⟨a0, a1, a2⟩ := h3 m hm
          have hk : ∀ o : Nat, o ≤ 16 → v.getMem (BitVec.ofNat 64 (0x70000 + 96 * lf + 32 * m) + BitVec.ofNat 64 o) =
              u.getMem (BitVec.ofNat 64 (0x70000 + 96 * lf + 32 * m) + BitVec.ofNat 64 o) := fun o ho =>
            vMem _ (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
                       rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                       omega)
          have hk0 := hk 0 (by omega); simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hk0
          exact ⟨hk0.trans a0, (hk 8 (by omega)).trans a1, (hk 16 (by omega)).trans a2⟩
        · have hget : (gs ++ [lvs]).flatten.getD lf ([], []) = lvs.getD (lf - 12 * g) ([], []) := by
            simp [List.flatten_append, List.getD, List.getElem?_append_right (by omega : gs.flatten.length ≤ lf), hfl_len]
          rw [hget]
          simpa [show 12 * g + (lf - 12 * g) = lf by omega] using vLvs (lf - 12 * g) (by omega)
      · rw [← hnext] at ha
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
        rw [vMem a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega),
            uMem a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)]
      · simp only [Cost] at vc ⊢; split_ifs at hgl_eq hgc_eq <;> omega)
    35 0 [] t0 rfl rfl ⟨by simp [p0], (r0 .x2 (by decide)).trans h2, (r0 .x3 (by decide)).trans h3,
      by simp [e22_0], by simp [e23_0], e25_0, by simp, fun _ h => by simp at h, (m0 _).trans hz0, (m0 _).trans hz1, fun _ _ => rfl⟩
  unfold htLeavesM
  rw [show nGrps 3 = 35 by decide]
  have hMapEq : (do let gs ← seqM (fun g => do let co ← coefsM seed 3 0 g; seqM (fun j => htLeafM 3 0 (12 * g + j) co (none == some (12 * g + j))) (grpLeaves 3 g) 0) 35 0
                    pure (gs.flatten.map Prod.fst, gs.flatten.flatMap Prod.snd)) =
      (fun gs => (gs.flatten.map Prod.fst, gs.flatten.flatMap Prod.snd)) <$>
        seqM (fun g => do let co ← coefsM seed 3 0 g; seqM (fun j => htLeafM 3 0 (12 * g + j) co (none == some (12 * g + j))) (grpLeaves 3 g) 0) 35 0 := by
    rw [map_eq_bind_pure_comp]; rfl
  rw [hMapEq]
  refine ((LiveSimRun.steps_then sIn (hSeq.map (fun gs => (gs.flatten.map Prod.fst, gs.flatten.flatMap Prod.snd)))).then_steps_var (M := 2) ?_).conseq
    (by simp [htInitSym_g.res]) (fun _ _ _ h _ => h)
  rintro t1 lv c1 ⟨c1', ⟨gs, ⟨⟨p1, t1_2, t1_3, _, _, _, hfl_len, t1_Lf, _, _, t1_Mem⟩, _, hc1⟩, rfl⟩, -, rfl⟩ -
  simp only [List.nil_append, lt_self_iff_false, ↓reduceIte] at p1 hfl_len t1_Lf t1_Mem
  have sDn := symRun_psteps_sound htDoneSym_g (CodeAt.sub codeAt_g_ht_tree 41 2 (by decide))
    (live_take (live_ht_sub 41 2 (by decide))) t1 p1 trivial
  set t2 := htDoneSym_g.res.toState t1 with ht2
  have r2 : RegsPreserved [.x1] t1 t2 := SymState.regsPreserved rfl t1 _
  have m2 : ∀ a, t2.getMem a = t1.getMem a := SymState.memEq_of_nil rfl t1 _
  have htrBl : 35 * 11101 ≤ trBl 3 := by decide
  refine ⟨2, 2, t2, le_rfl, sDn, rfl, by simp only [ht2, Result.toState_getReg, htDoneSym_g.res, RegFile.get, E.eval, BinOp.eval, t1_3]; decide,
    (r2 .x2 (by decide)).trans t1_2, (r2 .x3 (by decide)).trans t1_3, ?_, ?_, ?_⟩
  · refine ⟨by rw [List.length_map, hfl_len]; rfl, fun lf hlf => ?_, fun lf hlf x hx => ?_, fun lf hlf j hj => ?_⟩
    · have hget : (gs.flatten.map Prod.fst).getD lf [] = (gs.flatten.getD lf ([], [])).1 := by
        rw [List.getD_eq_getElem _ _ (by rw [List.length_map, hfl_len]; exact hlf), List.getElem_map,
            ← List.getD_eq_getElem _ _ (by rw [hfl_len]; exact hlf)]
      rw [hget]; exact (t1_Lf lf hlf).1
    · have hget : (gs.flatten.map Prod.fst).getD lf [] = (gs.flatten.getD lf ([], [])).1 := by
        rw [List.getD_eq_getElem _ _ (by rw [List.length_map, hfl_len]; exact hlf), List.getElem_map,
            ← List.getD_eq_getElem _ _ (by rw [hfl_len]; exact hlf)]
      rw [hget] at hx; exact (t1_Lf lf hlf).2.1 x hx
    · have hget : (gs.flatten.map Prod.fst).getD lf [] = (gs.flatten.getD lf ([], [])).1 := by
        rw [List.getD_eq_getElem _ _ (by rw [List.length_map, hfl_len]; exact hlf), List.getElem_map,
            ← List.getD_eq_getElem _ _ (by rw [hfl_len]; exact hlf)]
      rw [hget]
      obtain ⟨a0, a1, a2⟩ := (t1_Lf lf hlf).2.2 j hj
      exact ⟨(m2 _).trans a0, (m2 _).trans a1, (m2 _).trans a2⟩
  · intro a ha
    simp only [kgHtScr, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [m2 a, t1_Mem a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega), m0 a]
  · simp only [Cost, ExecCost.add, ORACLE_QUERY_RISCV_CYCLES, htInitSym_g.res, htDoneSym_g.res] at hc1 ⊢
    omega

/-! ## Section 3e: `kg_ms_enter_live` & `ms_search_sim` -/

section Sec3e
open ShrincsGolfCandidate.S2769.Machine.Sr ShrincsGolfCandidate.S2769.Machine.Sr.Wk
open ShrincsGolfCandidate.S2769.Machine.Sr.Top ShrincsGolfCandidate.S2769.Machine.Sr.TopE

private theorem live_ms_enter :
    ∀ j < 12, LivePC (KG_PC_ms_enter_g + BitVec.ofNat 64 (4 * j)) := by
  intro j hj
  have h1 := livePC_of_range 685 12 (by decide) (by decide +kernel) j hj
  have heq : KG_PC_ms_enter_g + BitVec.ofNat 64 (4 * j) =
      BitVec.ofNat 64 (0x1000 + 4 * 685) + BitVec.ofNat 64 (4 * j) := rfl
  rw [heq]; exact h1

private theorem live_ms_search_40 :
    ∀ j < 2, LivePC (Sr.ad KG_PC_ms_search 40 + BitVec.ofNat 64 (4 * j)) := by
  intro j hj
  have h1 := livePC_of_range 94 2 (by decide) (by decide +kernel) j hj
  have heq : Sr.ad KG_PC_ms_search 40 + BitVec.ofNat 64 (4 * j) =
      BitVec.ofNat 64 (0x1000 + 4 * 94) + BitVec.ofNat 64 (4 * j) := by
    have ha : Sr.ad KG_PC_ms_search 40 = BitVec.ofNat 64 (0x1000 + 4 * 94) := by decide
    rw [ha]
  rw [heq]; exact h1

shrincs_block msEnterSym_g := symRun { noAlias := true } CODE_kg_ms_enter_g KG_PC_ms_enter_g 20
shrincs_block msStart40Sym_g := symRun {} ((CODE_ms_search.drop 40).take 2) (Sr.ad KG_PC_ms_search 40) 5

/-- Execute `CODE_kg_ms_enter_g` (12w @ `0x1ab4`) followed by `CODE_ms_search[40..41]` (2w @ `0x1178`),
landing at `ad KG_PC_ms_search 48` with `Env T t`, `x8 = 1`, `x9 = 0xfffd80`, `x24 = Tab.sa 1`,
saved `[0xfffcf0] = 0x1008` and `[0xfffd58] = 0xfffd80`. -/
theorem kg_ms_enter_live (nds : List (List Node)) (s : MachineState)
    (hpc : s.pc = KG_PC_ms_enter_g) (h1 : s.getReg .x1 = 0x1008#64) (h2 : s.getReg .x2 = 0xfffd80#64)
    (htab : MsTabAt s 0xfffd80#64 3) (hends : EndsAt s 3 nds)
    (hz : ∀ a, 0x110000 ≤ a → a < 0xdd3000 → a % 8 = 0 → s.getMem (BitVec.ofNat 64 a) = 0#64) :
    let T := msT 3 0xfffcf0 0xfffd80 0x50000 0#64 (htInputs nds)
    ∃ t, PSteps kgGuestImage LivePC s 14 14 t ∧ t.pc = Sr.ad KG_PC_ms_search 48 ∧
      TabOK T ∧ Env T t ∧ t.getReg .x8 = 1#64 ∧ t.getReg .x9 = 0xfffd80#64 ∧
      t.getReg .x24 = BitVec.ofNat 64 (Tab.sa 1) ∧
      gm t (T.F + 0) = 0x1008#64 ∧ gm t (T.F + 104) = 0xfffd80#64 ∧
      Zr t 0x110000 0x130000 ∧ Zr t srTabLo (clearHi T) ∧
      MemEqOutside [(0xfffcf0, 0xfffd60)] s t := by
  intro T
  have hT : TabOK T := by
    apply msT_ok (by decide : 3 < 7) (by decide) (by decide)
    · exact ⟨rfl, by decide⟩
    · decide
  have ha144 : (0xfffd80#64 : Word) + 18446744073709551472#64 = 0xfffcf0#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  have ha40 : (0xfffd80#64 : Word) + 18446744073709551576#64 = 0xfffd58#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  have ha0 : (0xfffcf0#64 : Word) + 144#64 = 0xfffd80#64 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  have sE := symRun_psteps_sound msEnterSym_g codeAt_g_ms_enter
    (live_take live_ms_enter) s hpc (by
      simp only [Result.obligsSafe, msEnterSym_g.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, h2, ha144, ha40]
      decide +kernel) (by decide +kernel)
  set t1 := msEnterSym_g.res.toState s with ht1
  have p1 : t1.pc = Sr.ad KG_PC_ms_search 40 := by
    simp only [ht1, Result.toState_pc, msEnterSym_g.res, E.eval]; decide +kernel
  have s40 := symRun_psteps_sound msStart40Sym_g (CodeAt.sub srAt_guest.search 40 2 (by decide))
    (live_take live_ms_search_40) t1 p1 trivial (by decide +kernel)
  set t2 := msStart40Sym_g.res.toState t1 with ht2
  have m2 : ∀ a, t2.getMem a = t1.getMem a := SymState.memEq_of_nil rfl t1 _
  have m1 : MemEqOutside [(0xfffcf0, 0xfffd60)] s t1 := by
    refine SymState.memEqOutside s _ fun kv hkv a ha => ?_
    have h0 := ha _ (List.mem_cons_self ..); simp only at h0
    simp only [msEnterSym_g.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> (simp only [Addr.eval, E.eval, BinOp.eval, h2, ha144, ha40]; rintro rfl; simp only [BitVec.toNat_ofNat] at h0; omega)
  have m12 : MemEqOutside [(0xfffcf0, 0xfffd60)] s t2 := fun a ha => (m2 a).trans (m1 a ha)
  have hsp1 : t1.getReg .x2 = 0xfffcf0#64 := by
    simp only [ht1, Result.toState_getReg, msEnterSym_g.res, RegFile.get, E.eval, BinOp.eval, h2, ha144]
  have h9_1 : t1.getReg .x9 = 0xfffd80#64 := by
    simp only [ht1, Result.toState_getReg, msEnterSym_g.res, RegFile.get, E.eval, BinOp.eval, h2, ha144, ha0]
  have h22_1 : t1.getReg .x22 = 0x110000#64 := rfl
  have r2 : RegsPreserved [.x24] t1 t2 := SymState.regsPreserved rfl t1 _
  have hgm0 : gm t2 (T.F + 0) = 0x1008#64 := by
    change t2.getMem 0xfffcf0#64 = 0x1008#64
    rw [m2, ht1, Result.toState, SymState.toState_getMem]
    simp only [msEnterSym_g.res, memEval, Addr.eval, E.eval, h1, h2, ha144, ha40]
    rw [if_neg (by intro e; exact absurd (congrArg BitVec.toNat e) (by simp)), if_pos trivial]
  have hgm104 : gm t2 (T.F + 104) = 0xfffd80#64 := by
    change t2.getMem 0xfffd58#64 = 0xfffd80#64
    rw [m2, ht1, Result.toState, SymState.toState_getMem]
    simp only [msEnterSym_g.res, memEval, Addr.eval, E.eval, h2, ha144, ha40]
    rw [if_pos trivial]
  have e8_1 : t1.getReg .x8 = 1#64 := rfl
  have e18_1 : t1.getReg .x18 = 0#64 := rfl
  have e19_1 : t1.getReg .x19 = 0x50000#64 := rfl
  have e20_1 : t1.getReg .x20 = 412#64 := rfl
  have e21_1 : t1.getReg .x21 = 5#64 := rfl
  have e23_1 : t1.getReg .x23 = 0#64 := rfl
  have p2 : t2.pc = Sr.ad KG_PC_ms_search 48 := by
    simp only [ht2, Result.toState_pc, msStart40Sym_g.res, E.eval]; decide
  have e24_2 : t2.getReg .x24 = BitVec.ofNat 64 (Tab.sa 1) := by
    simp only [ht2, Result.toState_getReg, msStart40Sym_g.res, RegFile.get, E.eval, BinOp.eval, h22_1]; decide
  have s12 : PSteps kgGuestImage LivePC s 14 14 t2 := (sE.trans s40).of_eq (by decide) (by decide)
  clear_value t2 t1
  have htab2 : MsTabAt t2 0xfffd80#64 3 := fun k hk => by
    have hk' : k < 80 := hk
    exact (m12 _ (by simp only [List.forall_mem_singleton, wadd, wof, show (0xfffd80#64 : Word).toNat = 0xfffd80 from rfl]; omega)).trans (htab k hk)
  have hends2 : EndsAt t2 3 nds :=
    ⟨hends.len, hends.size, hends.lt, fun lf hlf j hj => by
      obtain ⟨a0, a1, a2⟩ := hends.mem lf hlf j hj
      have hlf' : lf < 412 := hlf
      have hk : ∀ o : Nat, o ≤ 16 → t2.getMem (BitVec.ofNat 64 (0x70000 + 96 * lf + 32 * j) + BitVec.ofNat 64 o) =
          s.getMem (BitVec.ofNat 64 (0x70000 + 96 * lf + 32 * j) + BitVec.ofNat 64 o) := fun o ho =>
        m12 _ (by
          simp only [List.forall_mem_singleton]
          rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          omega)
      have hk0 := hk 0 (by omega); simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hk0
      exact ⟨hk0.trans a0, (hk 8 (by omega)).trans a1, (hk 16 (by omega)).trans a2⟩⟩
  refine ⟨t2, s12, p2,
    hT, ⟨(r2 .x2 (by decide)).trans hsp1, (r2 .x18 (by decide)).trans e18_1,
      (r2 .x19 (by decide)).trans e19_1, (r2 .x20 (by decide)).trans e20_1,
      (r2 .x21 (by decide)).trans e21_1, (r2 .x22 (by decide)).trans h22_1,
      (r2 .x23 (by decide)).trans e23_1,
      msT_w (by decide : 3 < 7) htab2,
      fun _ lf hlf j hj => hends2.mem lf hlf j hj⟩,
    (r2 .x8 (by decide)).trans e8_1, (r2 .x9 (by decide)).trans h9_1, e24_2,
    hgm0, hgm104,
    fun a h1' h2' h8 => (m12 _ (by simp only [List.forall_mem_singleton, wof]; omega)).trans (hz a (by omega) (by omega) h8),
    fun a h1' h2' h8 => by
      have h1'' : 0x5b8000 ≤ a := h1'
      have h2'' : a < 0xdd3000 := h2'
      exact (m12 _ (by simp only [List.forall_mem_singleton, wof]; omega)).trans (hz a (by omega) (by omega) h8),
    m12⟩

/-- Full `ms_search` simulation on `kgGuestImage`, starting at `KG_PC_ms_enter_g` and returning to `0x1008`. -/
private theorem ms_search_sim (nds : List (List Node)) (s : MachineState)
    (hpc : s.pc = KG_PC_ms_enter_g) (h1 : s.getReg .x1 = 0x1008#64) (h2 : s.getReg .x2 = 0xfffd80#64)
    (htab : MsTabAt s 0xfffd80#64 3) (hends : EndsAt s 3 nds)
    (hz : ∀ a, 0x110000 ≤ a → a < 0xdd3000 → a % 8 = 0 → s.getMem (BitVec.ofNat 64 a) = 0#64) :
    SimRun kgGuestImage s (searchP (htCtx 3 0 nds) (htShape 3) (htHeight 3)) (msCyc 3 + (htShape 3).hard) (fun u r cst =>
      u.pc = 0x1008#64 ∧ Cost cst (msCyc 3) (htShape 3).hard ∧
      match r with
      | none => u.getReg .x10 = 0#64
      | some p => u.getReg .x10 = 1#64 ∧ PairAt u ADDR_L3_HEAP (htShape 3) p) := by
  set T := msT 3 0xfffcf0 0xfffd80 0x50000 0#64 (htInputs nds)
  obtain ⟨s1, h1_st, h1_pc, hT, E1, a8, a9, a24, hgm0, hgm104, z1, z2, _⟩ :=
    kg_ms_enter_live nds s hpc h1 h2 htab hends hz
  have hL : Lim T := msT_lim (by decide : 3 < 7)
  have small : T.tip0 ≤ 512 := by change tip0 3 ≤ 512; decide
  have h4 : 4 ≤ T.tip0 := by change 4 ≤ tip0 3; decide
  have hb : T.F + 144 ≤ T.tb := by change 0xfffcf0 + 144 ≤ 0xfffd80; decide
  have f : Fits T (htCtx 3 0 nds) (htShape 3) 1 (htHeight 3) 0 := ht_fits (by decide : 3 < 4) hends.size
  have hbound : ∀ i, T.Nd i → T.lb i + 8 * 2 ^ T.bt i ≤ clearHi T := fun i hi => by
    have u := (msT_layout (by decide : 3 < 7)).lb i hi
    have hcl : clearHi T = srTabHi := rfl
    rw [hcl]; exact u.2.2.2
  have hZ : LazyTop kgGuestImage KG_PC_ms_search 260 280 := lazyTop srAt_guest
  have hB : BatchTop kgGuestImage KG_PC_ms_search 260 (wT 260) :=
    batch_of_hash srAt_guest (fun {_} => Z.hjoin_spec srAt_guest) (fun {_} => Z.htip_spec srAt_guest) (by decide)
  have plain : Signer.Plain (htCtx 3 0 nds) := fun _ _ _ => rfl
  rcases hsh : htShape 3 with r | ⟨β, n, tl, tr⟩
  · exfalso; rw [hsh] at f; have ht0 : T.tip0 = 412 := rfl; have := f.1; omega
  · rw [hsh] at f
    have la1 : LazyAt T s1 (.join β n tl tr) 1 0 (PSt.init (.join β n tl tr)) :=
      lazy_init hT hbound z1 z2 f le_rfl
    have w1 : ∀ (t : Tr) i, 260 * t.hardAt ≤ wT 260 T t i := fun t i =>
      (Nat.mul_le_mul_right _ (by decide : 260 ≤ 263)).trans ((hard_le t i).trans (Nat.le_add_right _ _))
    have hc : WalkAt kgGuestImage KG_PC_ms_search T 0 := srAt_guest.walk T
    have hAmt : Amt kgGuestImage s (searchP (htCtx 3 0 nds) (.join β n tl tr) (htHeight 3))
        (topC 0 T 280 (wT 260) (.join β n tl tr)) fun u y _ m =>
        u.pc = 0x1008#64 ∧ m ≤ tl.hardAt + tr.hardAt ∧
        match y with
        | none => u.getReg .x10 = 0#64
        | some p => u.getReg .x10 = 1#64 ∧ VTAt u ADDR_L3_HEAP p.1 2 ∧ VTAt u ADDR_L3_HEAP p.2 3 := by
      have tc : topC 0 T 280 (wT 260) (.join β n tl tr) =
          1377186 + (280 + (wT 260 T tl 2 + wT 260 T tr 3) + twC T (2 * T.tip0 - 2) 2 +
            2 * 0 * T.tip0 + (74 + 2 * 0) * T.tip0 + (43 * tl.cap + 72)) := by
        simp only [topC, frC]; omega
      rw [tc]
      refine Amt.steps (k1 := 1377186) h1_st.toSteps (by decide) (by decide) ?_
      rw [searchP, ← bind_pure (bind _ _), bind_assoc]
      have wf := fill_wf (b := β) (next_wf (htCtx 3 0 nds) plain tl (htHeight 3 - 1) 0)
        (next_wf (htCtx 3 0 nds) plain tr (htHeight 3 - 1) 1) (tl.cap + tr.cap)
        ⟨PSt.init tl, PSt.init tr, 0, []⟩ ⟨PSt.init tl, PSt.init tr, 0, []⟩
        ⟨wf_init tl, wf_init tr, le_rfl, le_rfl, by simp⟩
      refine Amt.bind (Sr.Top.Amt.inv (Sr.Top.Amt.inv (hZ T (htCtx 3 0 nds) β n tl tr (htHeight 3) s1 plain hT E1 f h1_pc a8 a9 a24 la1) wf)
        (top_pd (htCtx 3 0 nds) β n (tl.cap + tr.cap) tl tr (htHeight 3 - 1) 0 1))
        (by have := w1 tl 2; have := w1 tr 3; rw [mul_add]; omega) ?_
      rintro u ⟨_ok, h⟩ κ m hκ ⟨⟨⟨E2, _, o2, c2, la2, e1, e2, ev1, ev2, hm, hκ', hp⟩, hw⟩, hpd⟩
      dsimp only at la2 e1 e2 ev1 ev2 hm hp hw hpd ⊢
      have hTF : T.F = 0xfffcf0 := rfl
      have hTM : MEMORY_BYTES = 0x1000000 := rfl
      have hThp : T.hp = 0x50000 := rfl
      have t1 := tot_hard ev1
      have t2 := tot_hard ev2
      have k1 : 260 * tot h.l ≤ wT 260 T tl 2 := (Nat.mul_le_mul_left _ t1).trans (w1 tl 2)
      have k2 : 260 * tot h.r ≤ wT 260 T tr 3 := (Nat.mul_le_mul_left _ t2).trans (w1 tr 3)
      have mz : MarkZ u := fun i hi => by
        have q : gm u (aMK + 8 * i) = gm s1 (aMK + 8 * i) :=
          c2 _ (by simp only [aMK]; omega) (by unfold Scr; simp only [aMK]; omega) fun j j1 j2 _ ho => by
            have := own_rng hT small j1 j2 ho; simp only [aMK] at this
            rcases ho with ho | ⟨nd, ho⟩
            · unfold Tab.sa at ho; omega
            · have e1' := (hT.eb j nd).2; have e2' := (hT.lb j nd).2; have e3' := (hT.ub j nd).2; omega
        exact q.trans (z1 _ (by simp only [aMK]; omega) (by simp only [aMK]; omega) (by simp only [aMK]; omega))
      have hgm0_u : gm u (T.F + 0) = 0x1008#64 :=
        (out_at o2 (by omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega)).trans hgm0
      have hgm104_u : gm u (T.F + 104) = 0xfffd80#64 :=
        (out_at o2 (by omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega)).trans hgm104
      have l6 := la2.2.2.2.2.2.1
      have l7 := la2.2.2.2.2.2.2
      rw [← e1, min_self] at l6
      rw [← e2, min_self] at l7
      have F := fillS plain hc hB small hT hL h4 hb f (h := h) E2 la2
        ⟨l6, l7, ev1, ev2, hpd.2.1, hpd.2.2, hw.l, hw.r, mz⟩ k1 k2 t1 t2 e1 e2 hgm104_u (by rfl) hp
      refine Amt.bind F (by rw [hm, mul_add] at hκ'; unfold moveC; omega) ?_
      rintro v y κ3 m3 hκ3 ⟨fin, x1, x2⟩
      have hgm0_v : gm v (T.F + 0) = 0x1008#64 :=
        (out_at fin.mem (by omega) (by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq, or_imp, forall_and]; omega)).trans hgm0_u
      have hv_sp : v.getReg .x2 = BitVec.ofNat 64 T.F := fin.sp.trans E2.sp
      have hF := hT.F
      have o : ∀ d, d % 8 = 0 → d ≤ 96 → OkM M_any (v.getReg .x2 + BitVec.ofNat 64 d) := fun d h1' h2' => by
        rw [hv_sp, ad8]; exact ⟨ok (by omega) (by omega), trivial⟩
      have tail : CodeAt kgGuestImage (Sr.ad KG_PC_ms_search 346) (bS 346 14) :=
        CodeAt.sub srAt_guest.search 346 14 (by decide)
      obtain ⟨t, htM, e1', _, _, _, _, _, _, _, _, _, _, _, _, _, mt⟩ :=
        tXM (M := M_any) tail v fin.pc ⟨by rw [hv_sp]; exact ok (by omega) (by omega), trivial⟩
          (o 8 rfl (by decide)) (o 16 rfl (by decide)) (o 24 rfl (by decide)) (o 32 rfl (by decide))
          (o 40 rfl (by decide)) (o 48 rfl (by decide)) (o 56 rfl (by decide)) (o 64 rfl (by decide))
          (o 72 rfl (by decide)) (o 80 rfl (by decide)) (o 88 rfl (by decide)) (o 96 rfl (by decide))
      have ht := htM.toStp
      have last : Steps kgGuestImage t 1 1 (t.setPC (t.getReg .x1 &&& ~~~1#64)) :=
        Steps.of_ret srAt_guest.search 360 rfl t ht.pc
      have w_pc : (t.setPC (t.getReg .x1 &&& ~~~1#64)).pc = 0x1008#64 := by
        change t.getReg .x1 &&& ~~~1#64 = 0x1008#64
        rw [e1', hv_sp]
        have hgm0' : v.getMem (BitVec.ofNat 64 T.F) = 0x1008#64 := hgm0_v
        rw [hgm0']; decide
      have w_x10 : (t.setPC (t.getReg .x1 &&& ~~~1#64)).getReg .x10 = v.getReg .x10 := by
        rw [MachineState.getReg_setPC]; exact ht.keep .x10
      have w_mem : ∀ a, (t.setPC (t.getReg .x1 &&& ~~~1#64)).getMem a = v.getMem a := fun a => mt a
      refine (Amt.steps (k1 := 15) (K := 0) (ht.run.trans last) le_rfl le_rfl (Amt.pure ?_)).mono
        (by rw [hm, mul_add] at hκ'; rw [mul_add] at x2; unfold moveC at x2; omega) (fun _ _ _ _ _ h => h)
      refine ⟨w_pc, by omega, ?_⟩
      have vt : ∀ {x : VT} {i : Nat}, VTAt v ADDR_L3_HEAP x i → VTAt (t.setPC (t.getReg .x1 &&& ~~~1#64)) ADDR_L3_HEAP x i := fun {x} => by
        induction x with
        | low a n _ => intro i h; simpa only [VTAt, NodeAt, w_mem] using h
        | up a x y _ hx hy => intro i h; exact ⟨by simpa only [NodeAt, w_mem] using h.1, hx h.2.1, hy h.2.2⟩
      have res := fin.res
      cases y with
      | none => exact w_x10.trans res
      | some p => exact ⟨w_x10.trans res.1, vt res.2.1, vt res.2.2⟩
    have e := wAll_eq hT 260 f
    have le : topC 0 T 280 (wT 260) (.join β n tl tr) ≤ msCyc 3 := by
      rw [topC, e]
      have htw : twC T (2 * T.tip0 - 2) 2 = twN 3 := twC_eq ..
      rw [htw]
      have hrm := room3
      have htab_eq : tabTr 3 = .join β n tl tr := hsh
      rw [htab_eq] at hrm
      simp only [cIn, Nat.add_mul, Nat.mul_assoc] at hrm ⊢
      change _ + 280 + _ + _ + 0 + 74 * tip0 3 + _ ≤ msCyc 3
      omega
    have top := SimRun.inv (hAmt.run (B := tl.hardAt + tr.hardAt) fun _ _ _ _ h => h.2.1)
      (fit_search (htCtx 3 0 nds) plain (.join β n tl tr) (htHeight 3))
    simp only [Tr.hard]
    refine top.conseq (by omega) fun u y cst ⟨⟨⟨_, _, _, hpc_u, _, hres⟩, c1, c2⟩, hf⟩ _ =>
      ⟨hpc_u, ⟨by omega, c2⟩, ?_⟩
    cases y with
    | none => exact hres
    | some p => exact ⟨hres.1, hf p rfl, hres.2.1, hres.2.2⟩

end Sec3e

/-! ## Section 3f: `kg_start_head_live`, `pk_chainKG_live`, `post_ms_safeExec`, `guest_keygen_sim` -/

abbrev SH_G (k : Nat) : Word := KG_PC_start_head_g + BitVec.ofNat 64 (4 * k)
abbrev HM_G (k : Nat) : Word := Sr.ad KG_PC_ms_search 656 + BitVec.ofNat 64 (4 * k)
private abbrev PK_G (k : Nat) : Word := KG_PC_pk_chain_g + BitVec.ofNat 64 (4 * k)

theorem live_sh_sub (off len : Nat) (h : off + len ≤ 20) :
    ∀ j < len, LivePC (SH_G off + BitVec.ofNat 64 (4 * j)) := by
  intro j hj
  have h1 := livePC_of_range 0 20 (by decide) (by decide +kernel) (off + j) (by omega)
  have heq : SH_G off + BitVec.ofNat 64 (4 * j) =
      BitVec.ofNat 64 (0x1000 + 4 * 0) + BitVec.ofNat 64 (4 * (off + j)) := by
    apply BitVec.eq_of_toNat_eq; simp only [SH_G, KG_PC_start_head_g, wadd, wof]; omega
  rw [heq]; exact h1

theorem live_hm_sub (off len : Nat) (h : off + len ≤ 20) :
    ∀ j < len, LivePC (HM_G off + BitVec.ofNat 64 (4 * j)) := by
  intro j hj
  have h1 := livePC_of_range 710 20 (by decide) (by decide +kernel) (off + j) (by omega)
  have heq : HM_G off + BitVec.ofNat 64 (4 * j) =
      BitVec.ofNat 64 (0x1000 + 4 * 710) + BitVec.ofNat 64 (4 * (off + j)) := by
    apply BitVec.eq_of_toNat_eq; simp only [HM_G, Sr.ad, KG_PC_ms_search, wadd, wof]; omega
  rw [heq]; exact h1

private theorem live_pk_sub (off len : Nat) (h : off + len ≤ 66) :
    ∀ j < len, LivePC (PK_G off + BitVec.ofNat 64 (4 * j)) := by
  intro j hj
  have h1 := livePC_of_range 1273 66 (by decide) (by decide +kernel) (off + j) (by omega)
  have heq : PK_G off + BitVec.ofNat 64 (4 * j) =
      BitVec.ofNat 64 (0x1000 + 4 * 1273) + BitVec.ofNat 64 (4 * (off + j)) := by
    apply BitVec.eq_of_toNat_eq; simp only [PK_G, KG_PC_pk_chain_g, wadd, wof]; omega
  rw [heq]; exact h1

shrincs_block shCallHtSym_g  := symRun {} ((CODE_kg_start_head_g.drop 1).take 1) (SH_G 1) 5
shrincs_block shTop0Sym_g    := symRun {} ((CODE_kg_start_head_g.drop 2).take 7) (SH_G 2) 15
shrincs_block shTopLoadSym_g := symRun { noAlias := true } ((CODE_kg_start_head_g.drop 9).take 5) (SH_G 9) 15
shrincs_block shHdrSym_g     := symRun {} ((CODE_kg_start_head_g.drop 14).take 5) (SH_G 14) 15
shrincs_block shJmpPkSym_g   := symRun {} ((CODE_kg_start_head_g.drop 19).take 1) (SH_G 19) 5
shrincs_block hmHeadSym_g    := symRun { noAlias := true } ((CODE_hash_merge_m.drop 0).take 18) (HM_G 0) 25
shrincs_block hmRetSym_g     := symRun {} ((CODE_hash_merge_m.drop 19).take 1) (HM_G 19) 5

shrincs_block pkP0Sym_g  := symRun { noAlias := true } ((CODE_pk_chainKG_g.drop 0).take 26) (PK_G 0) 40
shrincs_block pkP27Sym_g := symRun {} ((CODE_pk_chainKG_g.drop 27).take 3) (PK_G 27) 10
shrincs_block pkP17Sym_g := symRun { noAlias := true } ((CODE_pk_chainKG_g.drop 17).take 9) (PK_G 17) 20
shrincs_block pkP30Sym_g := symRun { noAlias := true } ((CODE_pk_chainKG_g.drop 30).take 11) (PK_G 30) 20
shrincs_block pkP41Sym_g := symRun {} ((CODE_pk_chainKG_g.drop 41).take 9) (PK_G 41) 20
shrincs_block pkP50Sym_g := symRun {} ((CODE_pk_chainKG_g.drop 50).take 6) (PK_G 50) 15
shrincs_block pkP56Sym_g := symRun {} ((CODE_pk_chainKG_g.drop 56).take 3) (PK_G 56) 10
shrincs_block pkP59Sym_g := symRun {} ((CODE_pk_chainKG_g.drop 59).take 2) (PK_G 59) 10
shrincs_block pkFinSym_g := symRun { noAlias := true } ((CODE_pk_chainKG_g.drop 61).take 4) (PK_G 61) 10

private theorem pk_end_carry_r (a b k r : Word) (n : Nat)
    (hs : a.toNat + 2^64*b.toNat + 2^128*k.toNat = n) (hn : n < 10 * 2^128) (hr : r.toNat < 5) :
    let kr := k + r
    let l := a + kr + Pk.carry b (Pk.carry a kr)
    let h := b + Pk.carry a kr
    let t := n % 2^128 + n / 2^128 + r.toNat
    l.toNat + 2^64*h.toNat = t % 2^128 + t / 2^128 := by
  intro kr l h t
  have hkr : kr.toNat = k.toNat + r.toNat := by dsimp [kr]; omega
  have A := Pk.carry_eq a kr
  have B := Pk.carry_eq b (Pk.carry a kr)
  have := a.isLt; have := b.isLt; have hL := (a + kr).isLt; have hH := (b + Pk.carry a kr).isLt
  have h1 : t = a.toNat + 2^64*b.toNat + kr.toNat := by
    dsimp [t]
    have hdm := Nat.div_add_mod n (2^128)
    have eq : n / 2^128 = k.toNat := by omega
    omega
  have h2 : t / 2^128 = (Pk.carry b (Pk.carry a kr)).toNat := by omega
  dsimp only [l, h]
  rw [BitVec.toNat_add (a + kr), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem pk_canonical_r (a b : Word) (p : Node × Node) (z : BitVec 256)
    (hs : let n := 5 * (z.toNat % 2^128 + z.toNat / 2^128)
          let t := n % 2^128 + n / 2^128 + pkSumOf p.1 p.2
          a.toNat + 2^64*b.toNat = t % 2^128 + t / 2^128) :
    if (a &&& b) + 1#64 = 0#64 then (pkRootOf p z).toNat = 0
    else a.toNat + 2^64*b.toNat = (pkRootOf p z).toNat := by
  have hp : (pkRootOf p z).toNat = pkSumOf p.1 p.2 + rootFold z.toNat := by
    rw [rootFold_eq _ z.isLt, pkRootOf, pkPack_toNat,
      Nat.mod_eq_of_lt (pkSumOf_lt ..), Nat.mod_eq_of_lt (pkHashOf_lt _)]
    rfl
  have hr : pkSumOf p.1 p.2 < 5 := pkSumOf_lt ..
  have hz := z.isLt
  set n := 5 * (z.toNat % 2^128 + z.toNat / 2^128)
  set t0 := n % 2^128 + n / 2^128
  have hrf_def : rootFold z.toNat = if t0 < 2^128 - 1 then t0 else t0 - (2^128 - 1) := rfl
  have h5rf : 5 ∣ rootFold z.toNat := ⟨z.toNat % PK_MOD, rootFold_eq z.toNat hz⟩
  obtain ⟨q, hq⟩ := h5rf
  have ht0_lt : t0 < 2 * (2^128 - 1) := by dsimp [t0, n]; omega
  dsimp only at hs
  change a.toNat + 2^64 * b.toNat = (t0 + pkSumOf p.1 p.2) % 2^128 + (t0 + pkSumOf p.1 p.2) / 2^128 at hs
  split_ifs with hmax
  · rw [Pk.test_max] at hmax
    by_cases hlt : t0 < 2^128 - 1
    · rw [if_pos hlt] at hrf_def; omega
    · rw [if_neg hlt] at hrf_def
      by_cases heq : t0 = 2^128 - 1
      · by_cases hr0 : pkSumOf p.1 p.2 = 0
        · rw [hp, hrf_def]; omega
        · omega
      · omega
  · rw [Pk.test_max] at hmax
    by_cases hlt : t0 < 2^128 - 1
    · rw [if_pos hlt] at hrf_def; rw [hp, hrf_def]; omega
    · rw [if_neg hlt] at hrf_def
      by_cases heq : t0 = 2^128 - 1
      · by_cases hr0 : pkSumOf p.1 p.2 = 0
        · omega
        · rw [hp, hrf_def]; omega
      · rw [hp, hrf_def]; omega

private theorem pk_words_of_toNat_eq (a b : Word) (pk : PublicKey)
    (h : a.toNat + 2^64 * b.toNat = pk.toNat) :
    a = pk.extractLsb' 0 64 ∧ b = pk.extractLsb' 64 64 := by
  have := a.isLt; have := b.isLt; have := pk.isLt
  constructor <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] <;> omega

private theorem top_high_g {t : Tr} {p : VT × VT} (h : FitPair t p) :
    nodeHiBit p.1.val = 0 ∧ nodeHiBit p.2.val = 0 := by
  have vl : ∀ (t : Tr) (x : VT), Fit t x → InMerkle x.val := fun t x h => by
    cases t <;> cases x <;> first | exact h.1 | exact h.elim
  cases t with
  | tip r => exact h.elim
  | join _ _ _ _ => exact ⟨merkle_hiBit_zero (vl _ _ h.1), merkle_hiBit_zero (vl _ _ h.2)⟩

private theorem pk_call_live (s : MachineState) (p : Node × Node) (j : Nat) (z : BitVec 256)
    (hp : s.pc = PK_G 26) (h : Pk.Context s p j) (v : Pk.Payload s j z) :
    LiveSimRun kgGuestImage s (hQuery (wireHRep 3 0 0 8 j z)) 1 (fun t ans c =>
      t.pc = PK_G 27 ∧ Pk.Context t p j ∧ HoutAt t ans ∧
      (∀ r, t.getReg r = s.getReg r) ∧ MemEqOutside hashBufRange s t ∧ Cost c 0 1) := by
  have hlive : LivePC s.pc := by rw [hp]; exact live_pk_sub 26 1 (by decide) 0 (by decide)
  have hf : fetch kgGuestImage s = some (.base .ECALL) :=
    (CodeAt.fetch_at codeAt_g_pk_chain 26 0x00000073#32 rfl s hp).trans decode_ecall
  have hv := hashArgumentsValid_of s ADDR_HBUF ADDR_HOUT 1 h.x10 h.x11 h.x12 le_rfl
    (by decide) (by decide) (by decide) (by decide)
  have hsafe : SafeHash s := ⟨Or.inl (by rw [h.x10, h.x11]; decide), Or.inl (by rw [h.x12]; decide)⟩
  have he : hashInput s = wireHRep 3 0 0 8 j z := by
    unfold wireHRep wireRep
    apply hashInput_eq_mkQuery s ADDR_HBUF 1 le_rfl _ h.x10 h.x11 (by decide) (by decide)
    intro k hk; interval_cases k
    exacts [v.m0, h.m8, v.m16, v.m24, v.m32, v.m40, h.m48, h.m56]
  refine (LiveSimRun.of_hash hlive hf h.x5 hv hsafe he).conseq le_rfl ?_
  rintro t ans c ⟨rfl, rfl⟩ _
  have mem (a : Word) (ha : a.toNat < 4160 ∨ 4192 ≤ a.toNat) :
      (writeHash s ans).getMem a = s.getMem a := by
    apply writeHash_getMem_ne <;> rw [h.x12] <;> intro e <;> rw [e] at ha <;> simp [ADDR_HOUT] at ha
  have hm := writeHash_getMem_words s ans; rw [h.x12] at hm
  refine ⟨by change s.pc + 4#64 = PK_G 27; rw [hp]; decide,
    ⟨h.x5, h.x6, h.x10, h.x11, h.x12, h.x20, h.x21, (mem _ (by decide)).trans h.m8,
     (mem _ (by decide)).trans h.m48, (mem _ (by decide)).trans h.m56⟩, ?_,
    fun r => writeHash_getReg s ans r, fun a ha => mem a (by have := ha (4096, 4192) (by simp [hashBufRange]); omega),
    le_rfl, le_rfl⟩
  · intro i hi; interval_cases i; exacts [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2]

private theorem pk_fold_fin_live (s : MachineState) (p : Node × Node) (z : BitVec 256)
    (hp : s.pc = PK_G 30) (h12 : s.getReg .x12 = ADDR_HOUT)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 (pkSumOf p.1 p.2))
    (h21 : s.getReg .x21 = 5#64) (ho : HoutAt s z) :
    ∃ t n, n ≤ 35 ∧ PSteps kgGuestImage LivePC s n (n + 15) t ∧
      fetch kgGuestImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧
      t.getReg .x10 = 0#64 ∧ readBuffer t 32 16 = pkRootOf p z := by
  have idr : ∀ r ∈ Pk.regs, r ∈ Pk.regs := fun _ h => h
  have s30 := symRun_psteps_sound pkP30Sym_g (CodeAt.sub codeAt_g_pk_chain 30 11 (by decide))
    (live_take (live_pk_sub 30 11 (by decide))) s hp (by
      simp only [Result.obligsSafe, pkP30Sym_g.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h12]; decide)
  let u := pkP30Sym_g.res.toState s
  have ru : RegsPreserved Pk.regs s u := SymState.regsPreserved rfl s _
  have su : PSteps kgGuestImage LivePC s 11 11 u := s30
  have pu : u.pc = PK_G 41 := rfl
  have hu : Pk.triple u = z.toNat % 2^128 + z.toNat / 2^128 := by
    have e0 : s.getMem ADDR_HOUT = z.extractLsb' 0 64 := ho 0 (by decide)
    have e1 : s.getMem (ADDR_HOUT + 8#64) = z.extractLsb' 64 64 := ho 1 (by decide)
    have e2 : s.getMem (ADDR_HOUT + 16#64) = z.extractLsb' 128 64 := ho 2 (by decide)
    have e3 : s.getMem (ADDR_HOUT + 24#64) = z.extractLsb' 192 64 := ho 3 (by decide)
    simp only [Pk.triple, u, Result.toState_getReg, pkP30Sym_g.res, RegFile.get, E.eval, BinOp.eval,
      h12, BitVec.add_zero, e0, e1, e2, e3]
    exact Pk.sum_halves z
  clear_value u
  have s41 := symRun_psteps_sound pkP41Sym_g (CodeAt.sub codeAt_g_pk_chain 41 9 (by decide))
    (live_take (live_pk_sub 41 9 (by decide))) u pu trivial
  let v := pkP41Sym_g.res.toState u
  have rv : RegsPreserved Pk.regs s v := ru.trans (SymState.regsPreserved (clob := Pk.regs) rfl u _) idr idr
  have sv : PSteps kgGuestImage LivePC s 20 35 v := (su.trans s41).of_eq (by decide) (by decide)
  have pv : v.pc = PK_G 50 := rfl
  have hn := z.isLt
  have hv : Pk.triple v = 5 * (z.toNat % 2^128 + z.toNat / 2^128) := by
    have u21 := (ru .x21 (by decide)).trans h21
    simp only [Pk.triple, v, Result.toState_getReg, pkP41Sym_g.res, RegFile.get, E.eval, BinOp.eval, u21]
    exact Pk.mul_halves _ _ _ _ hu (by omega)
  clear_value v
  have s50 := symRun_psteps_sound pkP50Sym_g (CodeAt.sub codeAt_g_pk_chain 50 6 (by decide))
    (live_take (live_pk_sub 50 6 (by decide))) v pv trivial
  let w := pkP50Sym_g.res.toState v
  have sw : PSteps kgGuestImage LivePC s 26 41 w := (sv.trans s50).of_eq (by decide) (by decide)
  have pw : w.pc = PK_G 56 := rfl
  have v20 : v.getReg .x20 = BitVec.ofNat 64 (pkSumOf p.1 p.2) := (rv .x20 (by decide)).trans h20
  have hr_nat : (v.getReg .x20).toNat = pkSumOf p.1 p.2 := by
    rw [v20]; exact bv_ofNat_toNat_of_lt ((pkSumOf_lt ..).trans (by decide))
  have hw := pk_canonical_r (w.getReg .x13) (w.getReg .x14) p z (by
    have hec := pk_end_carry_r (v.getReg .x13) (v.getReg .x14) (v.getReg .x15) (v.getReg .x20)
      (5 * (z.toNat % 2^128 + z.toNat / 2^128)) hv (by omega) (by rw [hr_nat]; exact pkSumOf_lt ..)
    rw [hr_nat] at hec
    simp only [w, Result.toState_getReg, pkP50Sym_g.res, RegFile.get, E.eval, BinOp.eval]
    exact hec)
  clear_value w
  have s56 := symRun_psteps_sound pkP56Sym_g (CodeAt.sub codeAt_g_pk_chain 56 3 (by decide))
    (live_take (live_pk_sub 56 3 (by decide))) w pw trivial
  set x := pkP56Sym_g.res.toState w with hx
  have px : x.pc = if (w.getReg .x13 &&& w.getReg .x14) + 1#64 = 0#64 then PK_G 59 else PK_G 61 := by
    simp only [hx, Result.toState_pc, pkP56Sym_g.res, E.eval, BinOp.eval, CmpOp.eval, bne_iff_ne]
    split_ifs <;> first | decide | contradiction
  obtain ⟨y, ny, hny, sy, py, y13, y14⟩ :
      ∃ y ny, ny ≤ 31 ∧ PSteps kgGuestImage LivePC s ny (ny + 15) y ∧ y.pc = PK_G 61 ∧
        y.getReg .x13 = (pkRootOf p z).extractLsb' 0 64 ∧ y.getReg .x14 = (pkRootOf p z).extractLsb' 64 64 := by
    split_ifs at px hw with he
    · have s59 := symRun_psteps_sound pkP59Sym_g (CodeAt.sub codeAt_g_pk_chain 59 2 (by decide))
        (live_take (live_pk_sub 59 2 (by decide))) x px trivial
      have hpk0 : (0#64 : Word).toNat + 2^64 * (0#64 : Word).toNat = (pkRootOf p z).toNat := by simp [hw]
      obtain ⟨h0, h1⟩ := pk_words_of_toNat_eq 0#64 0#64 (pkRootOf p z) hpk0
      have sAll : PSteps kgGuestImage LivePC s 31 (31 + 15) (pkP59Sym_g.res.toState x) :=
        ((sw.trans s56).trans s59).of_eq (by decide) (by decide)
      exact ⟨pkP59Sym_g.res.toState x, 31, le_rfl, sAll, rfl, h0, h1⟩
    · have x13 : x.getReg .x13 = w.getReg .x13 := rfl
      have x14 : x.getReg .x14 = w.getReg .x14 := rfl
      obtain ⟨h0, h1⟩ := pk_words_of_toNat_eq (w.getReg .x13) (w.getReg .x14) (pkRootOf p z) hw
      have sAll : PSteps kgGuestImage LivePC s 29 (29 + 15) x :=
        (sw.trans s56).of_eq (by decide) (by decide)
      exact ⟨x, 29, by decide, sAll, px, x13.trans h0, x14.trans h1⟩
  have sFin := symRun_psteps_sound pkFinSym_g (CodeAt.sub codeAt_g_pk_chain 61 4 (by decide))
    (live_take (live_pk_sub 61 4 (by decide))) y py (by
      simp only [Result.obligsSafe, pkFinSym_g.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval])
  set zt := pkFinSym_g.res.toState y with hzt
  have pzt : zt.pc = PK_G 65 := rfl
  refine ⟨zt, ny + 4, by omega, (sy.trans sFin).of_eq rfl (Nat.add_right_comm ny 15 4),
    (CodeAt.fetch_at codeAt_g_pk_chain 65 0x00000073#32 rfl zt pzt).trans decode_ecall,
    rfl, rfl, ShrincsGolfCandidate.S2769.Machine.KeygenTopP.read_pk zt (pkRootOf p z) ?_ ?_⟩ <;>
    simp [hzt, Result.toState, SymState.toState_getMem, pkFinSym_g.res, memEval, Addr.eval, E.eval, y13, y14]

/-- Full `CODE_pk_chainKG_g` (66w @ `0x23e4`): 2 repeat hashes + fold + write `pk` to `[32..48)` + halt ECALL. -/
private theorem pk_chainKG_live (s : MachineState) (p : Node × Node) (a : BitVec 256)
    (hp : s.pc = KG_PC_pk_chain_g)
    (hx5 : s.getReg .x5 = 0#64) (hx10 : s.getReg .x10 = ADDR_HBUF)
    (hx11 : s.getReg .x11 = 64#64) (hx12 : s.getReg .x12 = ADDR_HOUT)
    (hx13 : s.getReg .x13 = nodeLo1 p.1) (hx15 : s.getReg .x15 = nodeLo0 p.2) (hx16 : s.getReg .x16 = nodeLo1 p.2)
    (hm0 : s.getMem 0x1000#64 = packHdr0 0 KIND_H_HT 3 0 8 0 0)
    (hm8 : s.getMem 0x1008#64 = 0#64) (hm16 : s.getMem 0x1010#64 = nodeLo0 p.1)
    (hm48 : s.getMem 0x1030#64 = 0#64) (hm56 : s.getMem 0x1038#64 = 0#64)
    (ha : nodeHiBit p.1 = 0) (hb : nodeHiBit p.2 = 0) (ho : HoutAt s a) :
    LiveSimRun kgGuestImage s (Pk.repeats p a) 85 (fun t pk c =>
      fetch kgGuestImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧
      t.getReg .x10 = 0#64 ∧ readBuffer t 32 16 = pk ∧ Cost c 120 2) := by
  have s0 := symRun_psteps_sound pkP0Sym_g (CodeAt.sub codeAt_g_pk_chain 0 26 (by decide))
    (live_take (live_pk_sub 0 26 (by decide))) s (hp.trans (by decide)) (by
      simp only [Result.obligsSafe, pkP0Sym_g.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hx10, hx12, ADDR_HBUF, ADDR_HOUT]
      decide)
  set u0 := pkP0Sym_g.res.toState s with hu0
  have hdom0 : packHdr0 0 KIND_H_HT 3 0 8 0 0 + 2048#64 = Pk.header 0 := by decide
  have hsum : u0.getReg .x20 = BitVec.ofNat 64 (pkSumOf p.1 p.2) := by
    simp only [hu0, Result.toState_getReg, pkP0Sym_g.res, RegFile.get, E.eval, BinOp.eval,
      hx10, hx13, hx15, hx16, ADDR_HBUF, hm16, BitVec.reduceAdd, BitVec.reduceToNat, Nat.reduceMod]
    exact Pk.residue_sum p.1 p.2 ha hb
  have r0 : RegsPreserved [.x6, .x7, .x13, .x14, .x15, .x16, .x17, .x20, .x21] s u0 := SymState.regsPreserved rfl s _
  have hu0_ctx : Pk.Context u0 p 0 := by
    refine ⟨(r0 .x5 (by decide)).trans hx5, ?_, (r0 .x10 (by decide)).trans hx10,
      (r0 .x11 (by decide)).trans hx11, (r0 .x12 (by decide)).trans hx12, hsum, rfl, ?_, ?_, ?_⟩
    · simp only [hu0, Result.toState_getReg, pkP0Sym_g.res, RegFile.get, E.eval, BinOp.eval,
        hx10, ADDR_HBUF, BitVec.add_zero, hm0, BitVec.reduceToNat, Nat.reduceMod]; exact hdom0
    all_goals simp [hu0, Result.toState, SymState.toState_getMem, pkP0Sym_g.res, memEval, Addr.eval, E.eval, hx10, ADDR_HBUF, hm8, hm48, hm56]
  have hu0_pay : Pk.Payload u0 0 a := by
    have a0 : s.getMem 4160#64 = a.extractLsb' 0 64 := ho 0 (by decide)
    have a1 : s.getMem 4168#64 = a.extractLsb' 64 64 := ho 1 (by decide)
    have a2 : s.getMem 4176#64 = a.extractLsb' 128 64 := ho 2 (by decide)
    have a3 : s.getMem 4184#64 = a.extractLsb' 192 64 := ho 3 (by decide)
    constructor <;> simp [hu0, Result.toState, SymState.toState_getMem, pkP0Sym_g.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hx10, hx12, ADDR_HBUF, ADDR_HOUT, hm0, a0, a1, a2, a3, hdom0]
  have hu0_17 : u0.getReg .x17 = 0x200000000#64 := rfl
  have hu0_15 : u0.getReg .x15 = 2#64 := rfl
  have pu0 : u0.pc = PK_G 26 := rfl
  clear_value u0
  unfold Pk.repeats
  refine LiveSimRun.steps_run (m := 55) s0 ?_ (by simp [pkP0Sym_g.res])
  refine LiveSimRun.bind_flat (pk_call_live u0 p 0 a pu0 hu0_ctx hu0_pay) (m₂ := 54) ?_
  rintro u1 b c1 ⟨pu1, hu1_ctx, hu1_out, ru1, _, hc1⟩ -
  have s27a := symRun_psteps_sound pkP27Sym_g (CodeAt.sub codeAt_g_pk_chain 27 3 (by decide))
    (live_take (live_pk_sub 27 3 (by decide))) u1 pu1 trivial
  set u2 := pkP27Sym_g.res.toState u1 with hu2
  have hu1_15 : u1.getReg .x15 = 2#64 := (ru1 .x15).trans hu0_15
  have hu1_17 : u1.getReg .x17 = 0x200000000#64 := (ru1 .x17).trans hu0_17
  have pu2 : u2.pc = PK_G 17 := by
    simp only [hu2, Result.toState_pc, pkP27Sym_g.res, E.eval, BinOp.eval, CmpOp.eval, hu1_15]; decide
  have r2 : RegsPreserved [.x6, .x15] u1 u2 := SymState.regsPreserved rfl u1 _
  have m2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil rfl u1 _
  have hu2_6 : u2.getReg .x6 = Pk.header 1 := by
    simp only [hu2, Result.toState_getReg, pkP27Sym_g.res, RegFile.get, E.eval, BinOp.eval, hu1_ctx.x6, hu1_17]; decide
  have hu2_15 : u2.getReg .x15 = 1#64 := by
    simp only [hu2, Result.toState_getReg, pkP27Sym_g.res, RegFile.get, E.eval, BinOp.eval, hu1_15]; decide
  have hu2_10 : u2.getReg .x10 = ADDR_HBUF := (r2 .x10 (by decide)).trans hu1_ctx.x10
  have hu2_12 : u2.getReg .x12 = ADDR_HOUT := (r2 .x12 (by decide)).trans hu1_ctx.x12
  clear_value u2
  have s17 := symRun_psteps_sound pkP17Sym_g (CodeAt.sub codeAt_g_pk_chain 17 9 (by decide))
    (live_take (live_pk_sub 17 9 (by decide))) u2 pu2 (by
      simp only [Result.obligsSafe, pkP17Sym_g.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hu2_10, hu2_12, ADDR_HBUF, ADDR_HOUT]; decide)
  set u3 := pkP17Sym_g.res.toState u2 with hu3
  have r3 : RegsPreserved [.x7] u2 u3 := SymState.regsPreserved rfl u2 _
  have hu3_ctx : Pk.Context u3 p 1 := by
    refine ⟨(r3 .x5 (by decide)).trans ((r2 .x5 (by decide)).trans hu1_ctx.x5),
      (r3 .x6 (by decide)).trans hu2_6, (r3 .x10 (by decide)).trans hu2_10,
      (r3 .x11 (by decide)).trans ((r2 .x11 (by decide)).trans hu1_ctx.x11),
      (r3 .x12 (by decide)).trans hu2_12,
      (r3 .x20 (by decide)).trans ((r2 .x20 (by decide)).trans hu1_ctx.x20),
      (r3 .x21 (by decide)).trans ((r2 .x21 (by decide)).trans hu1_ctx.x21), ?_, ?_, ?_⟩
    all_goals simp [hu3, Result.toState, SymState.toState_getMem, pkP17Sym_g.res, memEval, Addr.eval, E.eval, hu2_10, ADDR_HBUF,
      m2, hu1_ctx.m8, hu1_ctx.m48, hu1_ctx.m56]
  have hu3_pay : Pk.Payload u3 1 b := by
    have b0 : u2.getMem 4160#64 = b.extractLsb' 0 64 := (m2 _).trans (hu1_out 0 (by decide))
    have b1 : u2.getMem 4168#64 = b.extractLsb' 64 64 := (m2 _).trans (hu1_out 1 (by decide))
    have b2 : u2.getMem 4176#64 = b.extractLsb' 128 64 := (m2 _).trans (hu1_out 2 (by decide))
    have b3 : u2.getMem 4184#64 = b.extractLsb' 192 64 := (m2 _).trans (hu1_out 3 (by decide))
    constructor <;> simp [hu3, Result.toState, SymState.toState_getMem, pkP17Sym_g.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hu2_10, hu2_12, hu2_6, ADDR_HBUF, ADDR_HOUT, b0, b1, b2, b3]
  have hu3_15 : u3.getReg .x15 = 1#64 := (r3 .x15 (by decide)).trans hu2_15
  have pu3 : u3.pc = PK_G 26 := rfl
  clear_value u3
  refine LiveSimRun.steps_run (m := 42) (s27a.trans s17) ?_ (by simp [pkP27Sym_g.res, pkP17Sym_g.res])
  refine LiveSimRun.bind_flat (pk_call_live u3 p 1 b pu3 hu3_ctx hu3_pay) (m₂ := 41) ?_
  rintro u4 z c2 ⟨pu4, hu4_ctx, hu4_out, ru4, _, hc2⟩ -
  have s27b := symRun_psteps_sound pkP27Sym_g (CodeAt.sub codeAt_g_pk_chain 27 3 (by decide))
    (live_take (live_pk_sub 27 3 (by decide))) u4 pu4 trivial
  set u5 := pkP27Sym_g.res.toState u4 with hu5
  have hu4_15 : u4.getReg .x15 = 1#64 := (ru4 .x15).trans hu3_15
  have pu5 : u5.pc = PK_G 30 := by
    simp only [hu5, Result.toState_pc, pkP27Sym_g.res, E.eval, BinOp.eval, CmpOp.eval, hu4_15]; decide
  have r5 : RegsPreserved [.x6, .x15] u4 u5 := SymState.regsPreserved rfl u4 _
  have m5 : ∀ a, u5.getMem a = u4.getMem a := SymState.memEq_of_nil rfl u4 _
  clear_value u5
  obtain ⟨t, n, hn, st, hfe, hx5t, hx10t, hpk⟩ := pk_fold_fin_live u5 p z pu5
    ((r5 .x12 (by decide)).trans hu4_ctx.x12) ((r5 .x20 (by decide)).trans hu4_ctx.x20)
    ((r5 .x21 (by decide)).trans hu4_ctx.x21) (fun i hi => (m5 _).trans (hu4_out i hi))
  refine (LiveSimRun.of_steps_val (pkRootOf p z) (s27b.trans st)).conseq (by simp [pkP27Sym_g.res]; omega) ?_
  rintro _ _ _ ⟨rfl, rfl, rfl⟩ -
  refine ⟨hfe, hx5t, hx10t, hpk, ?_⟩
  simp only [Cost, ExecCost.add, ORACLE_QUERY_RISCV_CYCLES, pkP0Sym_g.res, pkP27Sym_g.res, pkP17Sym_g.res] at hc1 hc2 ⊢
  omega

/-- Root merge + `pk_chainKG_live` from `0x1008` after `ms_search` returns. -/
private theorem kg_start_tail_live (t : MachineState) (hpc : t.pc = 0x1008#64) (top : Option (VT × VT))
    (htop : match top with | none => t.getReg .x10 = 0#64 | some p => t.getReg .x10 = 1#64 ∧ PairAt t ADDR_L3_HEAP (htShape 3) p) :
    LiveSimRun kgGuestImage t (pkChainM ((top.map nodesOf).getD (0, 0))) 140 (fun u pk c =>
      fetch kgGuestImage u = some (.base .ECALL) ∧ u.getReg .x5 = 1#64 ∧
      u.getReg .x10 = 0#64 ∧ readBuffer u 32 16 = pk ∧ Cost c 180 3) := by
  have hh : nodeHiBit ((top.map nodesOf).getD (0, 0)).1 = 0 ∧
      nodeHiBit ((top.map nodesOf).getD (0, 0)).2 = 0 := by
    cases top with
    | none => exact ⟨rfl, rfl⟩
    | some p => exact top_high_g htop.2.fit
  have s0 := symRun_psteps_sound shTop0Sym_g (CodeAt.sub codeAt_g_start_head 2 7 (by decide))
    (live_take (live_sh_sub 2 7 (by decide))) t (hpc.trans (by decide)) trivial
  set t1 := shTop0Sym_g.res.toState t with ht1
  have m1 : ∀ a, t1.getMem a = t.getMem a := SymState.memEq_of_nil rfl t _
  obtain ⟨t2, k2, hk2, s2, p2, e12, e13, e14, e15, e16, e17⟩ :
      let p := (top.map nodesOf).getD (0, 0)
      ∃ t2 k2, k2 ≤ 5 ∧ PSteps kgGuestImage LivePC t1 k2 k2 t2 ∧ t2.pc = SH_G 14 ∧
        t2.getReg .x12 = nodeLo0 p.1 ∧ t2.getReg .x13 = nodeLo1 p.1 ∧ t2.getReg .x14 = 0#64 ∧
        t2.getReg .x15 = nodeLo0 p.2 ∧ t2.getReg .x16 = nodeLo1 p.2 ∧ t2.getReg .x17 = 0#64 := by
    cases top with
    | none =>
      have p1 : t1.pc = SH_G 14 := by
        simp only [ht1, Result.toState_pc, shTop0Sym_g.res, E.eval, CmpOp.eval, htop]; decide
      exact ⟨t1, 0, by decide, PSteps.refl t1, p1, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | some p =>
      have p1 : t1.pc = SH_G 9 := by
        simp only [ht1, Result.toState_pc, shTop0Sym_g.res, E.eval, CmpOp.eval, htop.1]; decide
      have sL := symRun_psteps_sound shTopLoadSym_g (CodeAt.sub codeAt_g_start_head 9 5 (by decide))
        (live_take (live_sh_sub 9 5 (by decide))) t1 p1 (by
          simp only [Result.obligsSafe, shTopLoadSym_g.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval])
      have v : ∀ (x : VT) i, VTAt t ADDR_L3_HEAP x i → NodeAt t (ADDR_L3_HEAP + BitVec.ofNat 64 (32 * i)) x.val := by
        intro x i hx; cases x <;> exact hx.1
      have n0 := v _ _ htop.2.left
      have n1 := v _ _ htop.2.right
      have h5040 : t1.getMem (0x50000#64 + 64#64) = nodeLo0 p.1.val := (m1 _).trans n0.1
      have h5048 : t1.getMem (0x50000#64 + 72#64) = nodeLo1 p.1.val := (m1 _).trans n0.2.1
      have h5060 : t1.getMem (0x50000#64 + 96#64) = nodeLo0 p.2.val := (m1 _).trans n1.1
      have h5068 : t1.getMem (0x50000#64 + 104#64) = nodeLo1 p.2.val := (m1 _).trans n1.2.1
      refine ⟨shTopLoadSym_g.res.toState t1, 5, le_rfl, sL, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [Result.toState_getReg, shTopLoadSym_g.res, RegFile.get, E.eval, nodesOf] using h5040
      · simpa [Result.toState_getReg, shTopLoadSym_g.res, RegFile.get, E.eval, nodesOf] using h5048
      · exact SymState.regsPreserved (clob := [.x5, .x12, .x13, .x15, .x16]) rfl t1 _ .x14 (by decide)
      · simpa [Result.toState_getReg, shTopLoadSym_g.res, RegFile.get, E.eval, nodesOf] using h5060
      · simpa [Result.toState_getReg, shTopLoadSym_g.res, RegFile.get, E.eval, nodesOf] using h5068
      · exact SymState.regsPreserved (clob := [.x5, .x12, .x13, .x15, .x16]) rfl t1 _ .x17 (by decide)
  generalize (top.map nodesOf).getD (0, 0) = p at hh e12 e13 e15 e16 ⊢
  have sHdr := symRun_psteps_sound shHdrSym_g (CodeAt.sub codeAt_g_start_head 14 5 (by decide))
    (live_take (live_sh_sub 14 5 (by decide))) t2 p2 trivial
  set t3 := shHdrSym_g.res.toState t2 with ht3
  have p3 : t3.pc = HM_G 0 := by simp only [ht3, Result.toState_pc, shHdrSym_g.res, E.eval]; decide
  have r3 : RegsPreserved [.x1, .x10, .x11] t2 t3 := SymState.regsPreserved rfl t2 _
  have e1_3 : t3.getReg .x1 = SH_G 19 := by simp only [ht3, Result.toState_getReg, shHdrSym_g.res, RegFile.get, E.eval]; decide
  have e10_3 : t3.getReg .x10 = packHdr0 0 KIND_H_HT 3 0 8 0 0 := by
    simp only [ht3, Result.toState_getReg, shHdrSym_g.res, RegFile.get, E.eval, BinOp.eval]; decide
  have e11_3 : t3.getReg .x11 = 0#64 := rfl
  have e12_3 : t3.getReg .x12 = nodeLo0 p.1 := (r3 .x12 (by decide)).trans e12
  have e13_3 : t3.getReg .x13 = nodeLo1 p.1 := (r3 .x13 (by decide)).trans e13
  have e14_3 : t3.getReg .x14 = 0#64 := (r3 .x14 (by decide)).trans e14
  have e15_3 : t3.getReg .x15 = nodeLo0 p.2 := (r3 .x15 (by decide)).trans e15
  have e16_3 : t3.getReg .x16 = nodeLo1 p.2 := (r3 .x16 (by decide)).trans e16
  have e17_3 : t3.getReg .x17 = 0#64 := (r3 .x17 (by decide)).trans e17
  clear_value t3
  have sHm := symRun_psteps_sound hmHeadSym_g (CodeAt.sub codeAt_g_hash_merge_m 0 18 (by decide))
    (live_take (live_hm_sub 0 18 (by decide))) t3 p3 (by
      simp only [Result.obligsSafe, hmHeadSym_g.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval])
  set t4 := hmHeadSym_g.res.toState t3 with ht4
  have p4 : t4.pc = HM_G 18 := rfl
  have r4 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12] t3 t4 := SymState.regsPreserved rfl t3 _
  have e5_4 : t4.getReg .x5 = 0#64 := rfl
  have e10_4 : t4.getReg .x10 = ADDR_HBUF := rfl
  have e11_4 : t4.getReg .x11 = 64#64 := rfl
  have e12_4 : t4.getReg .x12 = ADDR_HOUT := rfl
  have hm0_4 : t4.getMem 0x1000#64 = packHdr0 0 KIND_H_HT 3 0 8 0 0 := by
    simp [ht4, Result.toState, SymState.toState_getMem, hmHeadSym_g.res, memEval, Addr.eval, E.eval, BinOp.eval, e10_3, e14_3, e17_3]
  have hm8_4 : t4.getMem 0x1008#64 = 0#64 := by
    simp [ht4, Result.toState, SymState.toState_getMem, hmHeadSym_g.res, memEval, Addr.eval, E.eval, e11_3]
  have hm16_4 : t4.getMem 0x1010#64 = nodeLo0 p.1 := by
    simp [ht4, Result.toState, SymState.toState_getMem, hmHeadSym_g.res, memEval, Addr.eval, E.eval, e12_3]
  have hm24_4 : t4.getMem 0x1018#64 = nodeLo1 p.1 := by
    simp [ht4, Result.toState, SymState.toState_getMem, hmHeadSym_g.res, memEval, Addr.eval, E.eval, e13_3]
  have hm32_4 : t4.getMem 0x1020#64 = nodeLo0 p.2 := by
    simp [ht4, Result.toState, SymState.toState_getMem, hmHeadSym_g.res, memEval, Addr.eval, E.eval, e15_3]
  have hm40_4 : t4.getMem 0x1028#64 = nodeLo1 p.2 := by
    simp [ht4, Result.toState, SymState.toState_getMem, hmHeadSym_g.res, memEval, Addr.eval, E.eval, e16_3]
  have hm48_4 : t4.getMem 0x1030#64 = 0#64 := by
    simp [ht4, Result.toState, SymState.toState_getMem, hmHeadSym_g.res, memEval, Addr.eval, E.eval]
  have hm56_4 : t4.getMem 0x1038#64 = 0#64 := by
    simp [ht4, Result.toState, SymState.toState_getMem, hmHeadSym_g.res, memEval, Addr.eval, E.eval]
  have hlive4 : LivePC t4.pc := by rw [p4]; exact live_hm_sub 18 1 (by decide) 0 (by decide)
  have hf4 : fetch kgGuestImage t4 = some (.base .ECALL) :=
    (CodeAt.fetch_at codeAt_g_hash_merge_m 18 0x00000073#32 rfl t4 p4).trans decode_ecall
  have hv4 := hashArgumentsValid_of t4 ADDR_HBUF ADDR_HOUT 1 e10_4 e11_4 e12_4 le_rfl (by decide) (by decide) (by decide) (by decide)
  have hsafe4 : SafeHash t4 := ⟨Or.inl (by rw [e10_4, e11_4]; decide), Or.inl (by rw [e12_4]; decide)⟩
  have hq4 : hashInput t4 = wireHN 3 0 0 8 0 p.1 p.2 := by
    unfold wireHN wireCircuit
    have hhi0 : hiMaskOf [p.1, p.2] = 0 := by simp [hiMaskOf, hh.1, hh.2]
    rw [hhi0]
    apply hashInput_eq_mkQuery t4 ADDR_HBUF 1 le_rfl _ e10_4 e11_4 (by decide) (by decide)
    intro k hk; interval_cases k
    · exact hm0_4
    · exact hm8_4
    · exact hm16_4
    · exact hm24_4
    · exact hm32_4
    · exact hm40_4
    · exact hm48_4
    · exact hm56_4
  unfold pkChainM
  refine LiveSimRun.steps_run (m := 95) (((s0.trans s2).trans sHdr).trans sHm) ?_ (by simp [shTop0Sym_g.res, shHdrSym_g.res, hmHeadSym_g.res]; omega)
  refine LiveSimRun.bind_flat (LiveSimRun.of_hash hlive4 hf4 e5_4 hv4 hsafe4 hq4) (m₂ := 94) ?_
  rintro t5 ans c5 ⟨rfl, rfl⟩ -
  have p5 : (writeHash t4 ans).pc = HM_G 19 := by change t4.pc + 4#64 = HM_G 19; rw [p4]; decide
  have r5 : ∀ r, (writeHash t4 ans).getReg r = t4.getReg r := fun r => writeHash_getReg t4 ans r
  have m5 (a : Word) (ha : a.toNat < 4160 ∨ 4192 ≤ a.toNat) : (writeHash t4 ans).getMem a = t4.getMem a := by
    apply writeHash_getMem_ne <;> rw [e12_4] <;> intro e <;> rw [e] at ha <;> simp [ADDR_HOUT] at ha
  have ho5 : HoutAt (writeHash t4 ans) ans := by
    have hm := writeHash_getMem_words t4 ans; rw [e12_4] at hm
    intro i hi; interval_cases i; exacts [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2]
  have sRet := symRun_psteps_sound hmRetSym_g (CodeAt.sub codeAt_g_hash_merge_m 19 1 (by decide))
    (live_take (live_hm_sub 19 1 (by decide))) (writeHash t4 ans) p5 trivial
  set t6 := hmRetSym_g.res.toState (writeHash t4 ans) with ht6
  have p6 : t6.pc = SH_G 19 := by
    simp only [ht6, Result.toState_pc, hmRetSym_g.res, E.eval, BinOp.eval, r5 .x1, (r4 .x1 (by decide)).trans e1_3]; decide
  have r6 : ∀ r, t6.getReg r = (writeHash t4 ans).getReg r := fun r => SymState.regsPreserved (clob := []) rfl _ _ r (by simp)
  have m6 : ∀ a, t6.getMem a = (writeHash t4 ans).getMem a := SymState.memEq_of_nil rfl _ _
  have sJmp := symRun_psteps_sound shJmpPkSym_g (CodeAt.sub codeAt_g_start_head 19 1 (by decide))
    (live_take (live_sh_sub 19 1 (by decide))) t6 p6 trivial
  set t7 := shJmpPkSym_g.res.toState t6 with ht7
  have p7 : t7.pc = KG_PC_pk_chain_g := rfl
  have r7 : ∀ r, t7.getReg r = t4.getReg r := fun r => (SymState.regsPreserved (clob := []) rfl t6 _ r (by simp)).trans ((r6 r).trans (r5 r))
  have m7 : ∀ a, t7.getMem a = (writeHash t4 ans).getMem a := fun a => (SymState.memEq_of_nil rfl t6 _ a).trans (m6 a)
  have hPk := pk_chainKG_live t7 p ans p7
    ((r7 .x5).trans e5_4) ((r7 .x10).trans e10_4) ((r7 .x11).trans e11_4) ((r7 .x12).trans e12_4)
    ((r7 .x13).trans ((r4 .x13 (by decide)).trans e13_3))
    ((r7 .x15).trans ((r4 .x15 (by decide)).trans e15_3))
    ((r7 .x16).trans ((r4 .x16 (by decide)).trans e16_3))
    ((m7 _).trans ((m5 _ (by decide)).trans hm0_4))
    ((m7 _).trans ((m5 _ (by decide)).trans hm8_4))
    ((m7 _).trans ((m5 _ (by decide)).trans hm16_4))
    ((m7 _).trans ((m5 _ (by decide)).trans hm48_4))
    ((m7 _).trans ((m5 _ (by decide)).trans hm56_4))
    hh.1 hh.2 (fun i hi => (m7 _).trans (ho5 i hi))
  refine (LiveSimRun.steps_then (sRet.trans sJmp) hPk).conseq (by simp [hmRetSym_g.res, shJmpPkSym_g.res]) ?_
  rintro u pk c' ⟨c2', ⟨hfe, hx5u, hx10u, hpku, hc2'⟩, -, rfl⟩ -
  refine ⟨hfe, hx5u, hx10u, hpku, ?_⟩
  have hbl : (wireHN 3 0 0 8 0 p.1 p.2).blocks = 1 := rfl
  simp only [Cost, ExecCost.add, ORACLE_QUERY_RISCV_CYCLES, shTop0Sym_g.res, shHdrSym_g.res, hmHeadSym_g.res, hmRetSym_g.res, shJmpPkSym_g.res, hbl] at hc2' ⊢
  omega

/-- Unconditional safety of the post-`ms_search` tail (`0x1008..HALT`): every memory address is compile-time constant `< VM_LO`. -/
theorem post_ms_safeExec : ∀ fuel s, s.pc = 0x1008#64 → SafeExec kgGuestImage fuel s := by
  intro fuel s hpc
  have s0 := symRun_psteps_sound shTop0Sym_g (CodeAt.sub codeAt_g_start_head 2 7 (by decide))
    (live_take (live_sh_sub 2 7 (by decide))) s (hpc.trans (by decide)) trivial
  refine SafeExec.of_psteps s0 ?_
  set t1 := shTop0Sym_g.res.toState s with ht1
  obtain ⟨t2, k2, s2, p2⟩ : ∃ t2 k2, PSteps kgGuestImage LivePC t1 k2 k2 t2 ∧ t2.pc = SH_G 14 := by
    by_cases hx10 : s.getReg .x10 = 0#64
    · exact ⟨t1, 0, PSteps.refl t1, by simp only [ht1, Result.toState_pc, shTop0Sym_g.res, E.eval, CmpOp.eval, hx10]; decide⟩
    · have p1 : t1.pc = SH_G 9 := by
        have hne : (s.getReg .x10 == 0#64) = false := beq_false_of_ne hx10
        simp only [ht1, Result.toState_pc, shTop0Sym_g.res, E.eval, CmpOp.eval, hne]; decide
      have sL := symRun_psteps_sound shTopLoadSym_g (CodeAt.sub codeAt_g_start_head 9 5 (by decide))
        (live_take (live_sh_sub 9 5 (by decide))) t1 p1 (by
          simp only [Result.obligsSafe, shTopLoadSym_g.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval])
      exact ⟨shTopLoadSym_g.res.toState t1, 5, sL, rfl⟩
  refine SafeExec.of_psteps s2 ?_
  have sHdr := symRun_psteps_sound shHdrSym_g (CodeAt.sub codeAt_g_start_head 14 5 (by decide))
    (live_take (live_sh_sub 14 5 (by decide))) t2 p2 trivial
  refine SafeExec.of_psteps sHdr ?_
  set t3 := shHdrSym_g.res.toState t2 with ht3
  have p3 : t3.pc = HM_G 0 := by simp only [ht3, Result.toState_pc, shHdrSym_g.res, E.eval]; decide
  have e1_3 : t3.getReg .x1 = SH_G 19 := by simp only [ht3, Result.toState_getReg, shHdrSym_g.res, RegFile.get, E.eval]; decide
  have sHm := symRun_psteps_sound hmHeadSym_g (CodeAt.sub codeAt_g_hash_merge_m 0 18 (by decide))
    (live_take (live_hm_sub 0 18 (by decide))) t3 p3 (by
      simp only [Result.obligsSafe, hmHeadSym_g.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval])
  refine SafeExec.of_psteps sHm ?_
  set t4 := hmHeadSym_g.res.toState t3 with ht4
  have p4 : t4.pc = HM_G 18 := rfl
  have r4 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12] t3 t4 := SymState.regsPreserved rfl t3 _
  have e5_4 : t4.getReg .x5 = 0#64 := rfl
  have e10_4 : t4.getReg .x10 = ADDR_HBUF := rfl
  have e11_4 : t4.getReg .x11 = 64#64 := rfl
  have e12_4 : t4.getReg .x12 = ADDR_HOUT := rfl
  have hlive4 : LivePC t4.pc := by rw [p4]; exact live_hm_sub 18 1 (by decide) 0 (by decide)
  have hf4 : fetch kgGuestImage t4 = some (.base .ECALL) :=
    (CodeAt.fetch_at codeAt_g_hash_merge_m 18 0x00000073#32 rfl t4 p4).trans decode_ecall
  have hv4 := hashArgumentsValid_of t4 ADDR_HBUF ADDR_HOUT 1 e10_4 e11_4 e12_4 le_rfl (by decide) (by decide) (by decide) (by decide)
  have hsafe4 : SafeHash t4 := ⟨Or.inl (by rw [e10_4, e11_4]; decide), Or.inl (by rw [e12_4]; decide)⟩
  refine SafeExec.of_hash hlive4 hf4 e5_4 hv4 hsafe4 fun ans => ?_
  have p5 : (writeHash t4 ans).pc = HM_G 19 := by change t4.pc + 4#64 = HM_G 19; rw [p4]; decide
  have r5 : ∀ r, (writeHash t4 ans).getReg r = t4.getReg r := fun r => writeHash_getReg t4 ans r
  have sRet := symRun_psteps_sound hmRetSym_g (CodeAt.sub codeAt_g_hash_merge_m 19 1 (by decide))
    (live_take (live_hm_sub 19 1 (by decide))) (writeHash t4 ans) p5 trivial
  refine SafeExec.of_psteps sRet ?_
  set t6 := hmRetSym_g.res.toState (writeHash t4 ans) with ht6
  have p6 : t6.pc = SH_G 19 := by
    simp only [ht6, Result.toState_pc, hmRetSym_g.res, E.eval, BinOp.eval, r5 .x1, (r4 .x1 (by decide)).trans e1_3]; decide
  have r6 : ∀ r, t6.getReg r = (writeHash t4 ans).getReg r := fun r => SymState.regsPreserved (clob := []) rfl _ _ r (by simp)
  have sJmp := symRun_psteps_sound shJmpPkSym_g (CodeAt.sub codeAt_g_start_head 19 1 (by decide))
    (live_take (live_sh_sub 19 1 (by decide))) t6 p6 trivial
  refine SafeExec.of_psteps sJmp ?_
  set t7 := shJmpPkSym_g.res.toState t6 with ht7
  have p7 : t7.pc = PK_G 0 := by simp only [ht7, Result.toState_pc, shJmpPkSym_g.res, E.eval]; decide
  have r7 : ∀ r, t7.getReg r = t4.getReg r := fun r => (SymState.regsPreserved (clob := []) rfl t6 _ r (by simp)).trans ((r6 r).trans (r5 r))
  have sP0 := symRun_psteps_sound pkP0Sym_g (CodeAt.sub codeAt_g_pk_chain 0 26 (by decide))
    (live_take (live_pk_sub 0 26 (by decide))) t7 p7 (by
      simp only [Result.obligsSafe, pkP0Sym_g.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval,
        (r7 .x10).trans e10_4, (r7 .x12).trans e12_4, ADDR_HBUF, ADDR_HOUT]; decide)
  refine SafeExec.of_psteps sP0 ?_
  set u0 := pkP0Sym_g.res.toState t7 with hu0
  have ru0 : RegsPreserved [.x6, .x7, .x13, .x14, .x15, .x16, .x17, .x20, .x21] t7 u0 := SymState.regsPreserved rfl t7 _
  have pu0 : u0.pc = PK_G 26 := rfl
  have u0_5 : u0.getReg .x5 = 0#64 := (ru0 .x5 (by decide)).trans ((r7 .x5).trans e5_4)
  have u0_10 : u0.getReg .x10 = ADDR_HBUF := (ru0 .x10 (by decide)).trans ((r7 .x10).trans e10_4)
  have u0_11 : u0.getReg .x11 = 64#64 := (ru0 .x11 (by decide)).trans ((r7 .x11).trans e11_4)
  have u0_12 : u0.getReg .x12 = ADDR_HOUT := (ru0 .x12 (by decide)).trans ((r7 .x12).trans e12_4)
  have u0_15 : u0.getReg .x15 = 2#64 := rfl
  refine SafeExec.of_hash (by rw [pu0]; exact live_pk_sub 26 1 (by decide) 0 (by decide))
    ((CodeAt.fetch_at codeAt_g_pk_chain 26 0x00000073#32 rfl u0 pu0).trans decode_ecall) u0_5
    (hashArgumentsValid_of u0 ADDR_HBUF ADDR_HOUT 1 u0_10 u0_11 u0_12 le_rfl (by decide) (by decide) (by decide) (by decide))
    ⟨Or.inl (by rw [u0_10, u0_11]; decide), Or.inl (by rw [u0_12]; decide)⟩ fun ans1 => ?_
  set u1 := writeHash u0 ans1
  have pu1 : u1.pc = PK_G 27 := by change u0.pc + 4#64 = PK_G 27; rw [pu0]; decide
  have ru1 : ∀ r, u1.getReg r = u0.getReg r := fun r => writeHash_getReg u0 ans1 r
  have s27a := symRun_psteps_sound pkP27Sym_g (CodeAt.sub codeAt_g_pk_chain 27 3 (by decide))
    (live_take (live_pk_sub 27 3 (by decide))) u1 pu1 trivial
  refine SafeExec.of_psteps s27a ?_
  set u2 := pkP27Sym_g.res.toState u1 with hu2
  have pu2 : u2.pc = PK_G 17 := by
    simp only [hu2, Result.toState_pc, pkP27Sym_g.res, E.eval, BinOp.eval, CmpOp.eval, (ru1 .x15).trans u0_15]; decide
  have ru2 : RegsPreserved [.x6, .x15] u1 u2 := SymState.regsPreserved rfl u1 _
  have u2_10 : u2.getReg .x10 = ADDR_HBUF := (ru2 .x10 (by decide)).trans ((ru1 .x10).trans u0_10)
  have u2_12 : u2.getReg .x12 = ADDR_HOUT := (ru2 .x12 (by decide)).trans ((ru1 .x12).trans u0_12)
  have u2_15 : u2.getReg .x15 = 1#64 := by
    simp only [hu2, Result.toState_getReg, pkP27Sym_g.res, RegFile.get, E.eval, BinOp.eval, (ru1 .x15).trans u0_15]; decide
  have s17 := symRun_psteps_sound pkP17Sym_g (CodeAt.sub codeAt_g_pk_chain 17 9 (by decide))
    (live_take (live_pk_sub 17 9 (by decide))) u2 pu2 (by
      simp only [Result.obligsSafe, pkP17Sym_g.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, u2_10, u2_12, ADDR_HBUF, ADDR_HOUT]; decide)
  refine SafeExec.of_psteps s17 ?_
  set u3 := pkP17Sym_g.res.toState u2 with hu3
  have ru3 : RegsPreserved [.x7] u2 u3 := SymState.regsPreserved rfl u2 _
  have pu3 : u3.pc = PK_G 26 := rfl
  have u3_5 : u3.getReg .x5 = 0#64 := (ru3 .x5 (by decide)).trans ((ru2 .x5 (by decide)).trans ((ru1 .x5).trans u0_5))
  have u3_10 : u3.getReg .x10 = ADDR_HBUF := (ru3 .x10 (by decide)).trans u2_10
  have u3_11 : u3.getReg .x11 = 64#64 := (ru3 .x11 (by decide)).trans ((ru2 .x11 (by decide)).trans ((ru1 .x11).trans u0_11))
  have u3_12 : u3.getReg .x12 = ADDR_HOUT := (ru3 .x12 (by decide)).trans u2_12
  have u3_15 : u3.getReg .x15 = 1#64 := (ru3 .x15 (by decide)).trans u2_15
  refine SafeExec.of_hash (by rw [pu3]; exact live_pk_sub 26 1 (by decide) 0 (by decide))
    ((CodeAt.fetch_at codeAt_g_pk_chain 26 0x00000073#32 rfl u3 pu3).trans decode_ecall) u3_5
    (hashArgumentsValid_of u3 ADDR_HBUF ADDR_HOUT 1 u3_10 u3_11 u3_12 le_rfl (by decide) (by decide) (by decide) (by decide))
    ⟨Or.inl (by rw [u3_10, u3_11]; decide), Or.inl (by rw [u3_12]; decide)⟩ fun ans2 => ?_
  set u4 := writeHash u3 ans2
  have pu4 : u4.pc = PK_G 27 := by change u3.pc + 4#64 = PK_G 27; rw [pu3]; decide
  have ru4 : ∀ r, u4.getReg r = u3.getReg r := fun r => writeHash_getReg u3 ans2 r
  have s27b := symRun_psteps_sound pkP27Sym_g (CodeAt.sub codeAt_g_pk_chain 27 3 (by decide))
    (live_take (live_pk_sub 27 3 (by decide))) u4 pu4 trivial
  refine SafeExec.of_psteps s27b ?_
  set u5 := pkP27Sym_g.res.toState u4 with hu5
  have pu5 : u5.pc = PK_G 30 := by
    simp only [hu5, Result.toState_pc, pkP27Sym_g.res, E.eval, BinOp.eval, CmpOp.eval, (ru4 .x15).trans u3_15]; decide
  have u5_12 : u5.getReg .x12 = ADDR_HOUT := (SymState.regsPreserved (clob := [.x6, .x15]) rfl u4 _ .x12 (by decide)).trans ((ru4 .x12).trans u3_12)
  have s30 := symRun_psteps_sound pkP30Sym_g (CodeAt.sub codeAt_g_pk_chain 30 11 (by decide))
    (live_take (live_pk_sub 30 11 (by decide))) u5 pu5 (by
      simp only [Result.obligsSafe, pkP30Sym_g.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, u5_12]; decide)
  refine SafeExec.of_psteps s30 ?_
  set u6 := pkP30Sym_g.res.toState u5
  have s41 := symRun_psteps_sound pkP41Sym_g (CodeAt.sub codeAt_g_pk_chain 41 9 (by decide))
    (live_take (live_pk_sub 41 9 (by decide))) u6 rfl trivial
  refine SafeExec.of_psteps s41 ?_
  set u7 := pkP41Sym_g.res.toState u6
  have s50 := symRun_psteps_sound pkP50Sym_g (CodeAt.sub codeAt_g_pk_chain 50 6 (by decide))
    (live_take (live_pk_sub 50 6 (by decide))) u7 rfl trivial
  refine SafeExec.of_psteps s50 ?_
  set w := pkP50Sym_g.res.toState u7
  have s56 := symRun_psteps_sound pkP56Sym_g (CodeAt.sub codeAt_g_pk_chain 56 3 (by decide))
    (live_take (live_pk_sub 56 3 (by decide))) w rfl trivial
  refine SafeExec.of_psteps s56 ?_
  set x := pkP56Sym_g.res.toState w with hx
  obtain ⟨y, ny, sy, py⟩ : ∃ y ny, PSteps kgGuestImage LivePC x ny ny y ∧ y.pc = PK_G 61 := by
    by_cases h0 : (w.getReg .x13 &&& w.getReg .x14) + 1#64 = 0#64
    · have px : x.pc = PK_G 59 := by
        simp only [hx, Result.toState_pc, pkP56Sym_g.res, E.eval, BinOp.eval, CmpOp.eval, h0]; decide
      exact ⟨_, 2, symRun_psteps_sound pkP59Sym_g (CodeAt.sub codeAt_g_pk_chain 59 2 (by decide))
        (live_take (live_pk_sub 59 2 (by decide))) x px trivial, rfl⟩
    · have hne : ((w.getReg .x13 &&& w.getReg .x14) + 1#64 != 0#64) = true := bne_iff_ne.mpr h0
      exact ⟨x, 0, PSteps.refl x, by simp only [hx, Result.toState_pc, pkP56Sym_g.res, E.eval, BinOp.eval, CmpOp.eval, hne]; decide⟩
  refine SafeExec.of_psteps sy ?_
  have sFin := symRun_psteps_sound pkFinSym_g (CodeAt.sub codeAt_g_pk_chain 61 4 (by decide))
    (live_take (live_pk_sub 61 4 (by decide))) y py (by
      simp only [Result.obligsSafe, pkFinSym_g.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval])
  refine SafeExec.of_psteps sFin ?_
  set zt := pkFinSym_g.res.toState y
  exact SafeExec.of_halt (by change LivePC (PK_G 65); exact live_pk_sub 65 1 (by decide) 0 (by decide))
    ((CodeAt.fetch_at codeAt_g_pk_chain 65 0x00000073#32 rfl zt rfl).trans decode_ecall) rfl _

def KG_STEPS_G : Nat := 47000000 + msCyc 3 + (htShape 3).hard + 1000

/-- Full functional simulation of `kgGuestImage` on `natKgInit sk`, matching `keygenIdealS searchP sk`. -/
theorem guest_keygen_sim (sk : SecretKey) :
    SimRun kgGuestImage (natKgInit sk) (keygenIdealS searchP sk) KG_STEPS_G (fun t pk c =>
      fetch kgGuestImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧
      t.getReg .x10 = 0#64 ∧ readBuffer t 32 16 = pk ∧
      Cost c (58200000 + msCyc 3 + 1000) (trBl 3 + (htShape 3).hard + 3)) := by
  obtain ⟨u0, k0, cyc0, hk0, hcyc0, s0, p0, u0_2, u0_3, hseed0, htab0, hz0⟩ := KgDecG.guest_start sk
  have s1 := symRun_psteps_sound shCallHtSym_g (CodeAt.sub codeAt_g_start_head 1 1 (by decide))
    (live_take (live_sh_sub 1 1 (by decide))) u0 (p0.trans (by decide)) trivial
  set u1 := shCallHtSym_g.res.toState u0 with hu1
  have r1 : RegsPreserved [.x1] u0 u1 := SymState.regsPreserved rfl u0 _
  have m1 : ∀ a, u1.getMem a = u0.getMem a := SymState.memEq_of_nil rfl u0 _
  have hHt := (kg_htTree_live (skSeedOf sk) u1 rfl
    ((r1 .x2 (by decide)).trans u0_2) ((r1 .x3 (by decide)).trans u0_3)
    ⟨(m1 _).trans hseed0.1, (m1 _).trans hseed0.2⟩
    ((m1 _).trans (hz0 0x1740 (by decide) (by decide) rfl))
    ((m1 _).trans (hz0 0x1748 (by decide) (by decide) rfl))).toSimRun
  unfold keygenIdealS htTreeS
  simp only [bind_assoc, pure_bind]
  refine S2795.Machine.TreeT.steps_run (m := 47000000 + msCyc 3 + (htShape 3).hard + 140) (s0.trans s1).toSteps ?_
    (by unfold KG_STEPS_G; simp only [shCallHtSym_g.res]; omega)
  refine SimRun.bind_flat hHt (m₂ := msCyc 3 + (htShape 3).hard + 140) ?_
  rintro u2 lv c2 ⟨p2, u2_1, u2_2, _, hends2, m2, hc2⟩ _
  have htab2 : MsTabAt u2 0xfffd80#64 3 := fun k hk => by
    have hk' : k < 80 := hk
    exact (m2 _ (by simp only [kgHtScr, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, wadd, wof, show (0xfffd80#64 : Word).toNat = 0xfffd80 from rfl]; omega)).trans ((m1 _).trans (htab0 k hk))
  have hz2 : ∀ a, 0x110000 ≤ a → a < 0xdd3000 → a % 8 = 0 → u2.getMem (BitVec.ofNat 64 a) = 0#64 := fun a h1 h2 h8 =>
    (m2 _ (by simp only [kgHtScr, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, wof]; omega)).trans ((m1 _).trans (hz0 a (by omega) h2 h8))
  have hMs := ms_search_sim lv.1 u2 p2 u2_1 u2_2 htab2 hends2 hz2
  refine SimRun.bind_flat hMs (m₂ := 140) ?_
  rintro u3 top c3 ⟨p3, hc3, htop⟩ _
  have hTail := (kg_start_tail_live u3 p3 top htop).toSimRun
  refine hTail.conseq (by omega) fun u4 pk c4 ⟨hfe, hx5, hx10, hpk, hc4⟩ _ => ⟨hfe, hx5, hx10, hpk, ?_⟩
  simp only [Cost, ExecCost.add, ORACLE_QUERY_RISCV_CYCLES, shCallHtSym_g.res] at hc2 hc3 hc4 ⊢
  omega

end ShrincsGolfCandidate.S2769.Machine.KgSafe
