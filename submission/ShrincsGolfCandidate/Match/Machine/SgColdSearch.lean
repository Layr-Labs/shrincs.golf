import ShrincsGolfCandidate.Match.Machine.USearch
import ShrincsGolfCandidate.Match.Machine.SgNatWrap
import ShrincsGolfCandidate.Match.Machine.SgTreeHyb

/-!
# Hybrid Cold-VM Search Components (`SgColdSearch.lean`)

Provides:
- `coldSignImage`, `srCold_sign`, `SimImpl.hybAt`, `srHashOps_hybAt`
- `top_ms_search_3 : SgTreeHyb.MsSpec3Top msS3 msK3` (Tree 3 cold VM via `cb_tree3` + `cb_exit_ms`)
- `epilogue_cold`, `failS_cold`, `accExit_ht_cold`, `accExit_fts_cold`
- `ms_htip_ht_cb` (HT tip callback for `NAT_CODE_ms_search_u`)
-/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine ShrincsGolfCandidate.S2769.Machine.Sr.Z ShrincsGolfCandidate.S2769.Machine.Sr.Top

local notation "bS" => SG_PC_ms_search
variable {T : Tab} {U : Up} {c : Ctx} {β N k : Nat} {tl tr : Tr}

section HybridWave2A

open ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe
open ShrincsGolfCandidate.S2769.Machine.SgNat
open ShrincsGolfCandidate.S2769.Machine.SgNatWrap
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs

set_option maxRecDepth 32000
set_option maxHeartbeats 1600000

/-! ### Part A: Cold-masked signer image, `SimImpl.hybAt`, and `SrHashOps` -/

/-- Signer instruction list with all non-cold slots zeroed (so `fetch` succeeds iff cold). -/
def coldSignCode : List (BitVec 32) :=
  (List.range signImage.code.length).map fun idx =>
    if coldPCBool (0x1000#64 + BitVec.ofNat 64 (4 * idx)) then signImage.code[idx]?.getD 0#32 else 0#32

def coldSignImage : Image := ⟨coldSignCode, []⟩

private theorem coldSignImage_code : coldSignImage.code = coldSignCode := by
  dsimp only [coldSignImage]

theorem fetch_coldSignImage {s : MachineState} {i : Instruction}
    (hf : fetch coldSignImage s = some i) :
    fetch sgGuestImage s = some i ∧ fetch signImage s = some i ∧ ColdPC s.pc := by
  unfold fetch at hf
  split at hf
  · rename_i hpc
    have hpc_lt : s.pc.toNat < 2 ^ 64 := s.pc.isLt
    set idx := (s.pc.toNat - 0x1000) / 4
    have hpc_eq : 0x1000#64 + BitVec.ofNat 64 (4 * idx) = s.pc := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      have h1 : 4 * idx < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)]
      omega
    cases hget : coldSignImage.code[idx]? with
    | none => rw [hget] at hf; cases hf
    | some w =>
      rw [hget] at hf
      have hlt_c : idx < coldSignCode.length := by
        have := (List.getElem?_eq_some_iff.mp hget).1
        rwa [coldSignImage_code] at this
      have hlt : idx < signImage.code.length := by
        simpa only [coldSignCode, List.length_map, List.length_range] using hlt_c
      have hw : w = if coldPCBool s.pc then signImage.code[idx]?.getD 0#32 else 0#32 := by
        have h1 : coldSignImage.code[idx]? =
            some (if coldPCBool (0x1000#64 + BitVec.ofNat 64 (4 * idx)) then signImage.code[idx]?.getD 0#32 else 0#32) := by
          rw [coldSignImage_code, List.getElem?_eq_getElem hlt_c]
          simp only [coldSignCode, List.getElem_map, List.getElem_range]
        rw [h1] at hget
        rw [← hpc_eq]
        exact (Option.some.inj hget).symm
      by_cases hcb : coldPCBool s.pc = true
      · rw [if_pos hcb] at hw
        have hsign : fetch signImage s = some i := by
          unfold fetch
          rw [if_pos hpc]
          have hg : signImage.code[idx]? = some w := by
            rw [hw, List.getElem?_eq_getElem hlt]; rfl
          rw [hg]; exact hf
        exact ⟨fetch_sgGuestImage_of_signImage hsign, hsign, hcb⟩
      · rw [if_neg hcb] at hw
        rw [hw] at hf
        dsimp only at hf
        have hdec : decodeInstruction 0#32 = none := by decide
        rw [hdec] at hf; cases hf
  · cases hf

theorem msteps_coldSignImage_to_coldSteps {s t : MachineState} {k cyc : Nat}
    (h : MSteps M_vm coldSignImage s k cyc t) : ColdSteps s k cyc t := by
  induction h with
  | refl s => exact PSteps.refl s
  | step hf hs hm _ ih =>
    obtain ⟨hfg, _, hcold⟩ := fetch_coldSignImage hf
    exact PSteps.step hfg hs (MInstr_toSafe hm) hcold ih

theorem codeAt_coldSign_of_range {pc : Word} {sub : List (BitVec 32)}
    (h : CodeAt signImage pc sub) (hc : coldRangeBool pc sub.length = true) :
    CodeAt coldSignImage pc sub := by
  obtain ⟨hlo, hmod, hlen, hpfx⟩ := h
  refine ⟨hlo, hmod, hlen, ?_⟩
  rw [coldSignImage_code]
  by_cases hsub0 : sub.length = 0
  · obtain rfl : sub = [] := List.eq_nil_of_length_eq_zero hsub0
    exact List.nil_prefix
  have hcold := coldRangeBool_spec hc
  set k := (pc.toNat - 0x1000) / 4
  obtain ⟨t, ht⟩ := hpfx
  have hk_le : k + sub.length ≤ signImage.code.length := by
    have h1 := congrArg List.length ht
    simp only [List.length_append, List.length_drop] at h1
    omega
  have hclen : coldSignCode.length = signImage.code.length := by
    simp only [coldSignCode, List.length_map, List.length_range]
  have heq : sub = (coldSignCode.drop k).take sub.length := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, hclen]
      omega
    · intro j hj1 hj2
      rw [List.getElem_take, List.getElem_drop]
      have hkj : k + j < signImage.code.length := by omega
      have hcold_el : coldSignCode[k + j]'(by rw [hclen]; exact hkj) =
          if coldPCBool (0x1000#64 + BitVec.ofNat 64 (4 * (k + j))) then signImage.code[k + j]?.getD 0#32 else 0#32 := by
        simp only [coldSignCode, List.getElem_map, List.getElem_range]
      rw [hcold_el]
      have hpcj : (0x1000#64 + BitVec.ofNat 64 (4 * (k + j))) = pc + BitVec.ofNat 64 (4 * j) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        have hlt1 : 4 * (k + j) < 2 ^ 64 := by omega
        have hlt2 : 4 * j < 2 ^ 64 := by omega
        have hpc_lt : pc.toNat < 2 ^ 64 := pc.isLt
        rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      have hcbj : coldPCBool (pc + BitVec.ofNat 64 (4 * j)) = true := hcold j hj1
      rw [hpcj, if_pos hcbj, List.getElem?_eq_getElem hkj]
      have hget : (signImage.code.drop k)[j]'(by simp only [List.length_drop]; omega) = sub[j] := by
        have hidx := congrArg (fun l => l[j]?) ht
        simp only [List.getElem?_append_left hj1, List.getElem?_eq_getElem hj1,
          List.getElem?_eq_getElem (show j < (signImage.code.drop k).length by simp only [List.length_drop]; omega)] at hidx
        exact Option.some.inj hidx.symm
      rw [Option.getD_some]
      rw [List.getElem_drop] at hget
      exact hget.symm
  rw [heq]
  exact List.take_prefix _ _

theorem srCold_sign : SrColdSign coldSignImage SG_PC_ms_search False := by
  have hsearch1 : CodeAt signImage (SG_PC_ms_search + 4#64) (CODE_SG_ms_search.drop 1) := by
    have h := CodeAt.sub codeAt_SG_ms_search 1 (CODE_SG_ms_search.length - 1) (by decide)
    simpa [List.take_of_length_le] using h
  have hfix : FixCold coldSignImage SG_PC_ms_fix False :=
    ⟨codeAt_coldSign_of_range (CodeAt.sub codeAt_SG_ms_fix 0 2 (by decide)) (by decide +kernel),
     fun hf => hf.elim,
     codeAt_coldSign_of_range (CodeAt.sub codeAt_SG_ms_fix 4 11 (by decide)) (by decide +kernel),
     fun hf => hf.elim,
     codeAt_coldSign_of_range (CodeAt.sub codeAt_SG_ms_fix 20 11 (by decide)) (by decide +kernel),
     fun hf => hf.elim,
     codeAt_coldSign_of_range (CodeAt.sub codeAt_SG_ms_fix 36 11 (by decide)) (by decide +kernel),
     fun hf => hf.elim,
     codeAt_coldSign_of_range (CodeAt.sub codeAt_SG_ms_fix 52 11 (by decide)) (by decide +kernel),
     fun hf => hf.elim,
     codeAt_coldSign_of_range (CodeAt.sub codeAt_SG_ms_fix 68 60 (by decide)) (by decide +kernel)⟩
  refine ⟨⟨
    codeAt_coldSign_of_range codeAt_SG_ms_go (by decide +kernel),
    codeAt_coldSign_of_range codeAt_SG_ms_base (by decide +kernel),
    codeAt_coldSign_of_range codeAt_SG_ms_kids (by decide +kernel),
    codeAt_coldSign_of_range codeAt_SG_ms_htip (by decide +kernel),
    Or.inl rfl,
    hfix,
    codeAt_coldSign_of_range codeAt_SG_tip_pad (by decide +kernel),
    codeAt_coldSign_of_range codeAt_SG_ms_append (by decide +kernel),
    codeAt_coldSign_of_range codeAt_SG_ms_link (by decide +kernel),
    codeAt_coldSign_of_range codeAt_SG_ms_mark (by decide +kernel),
    codeAt_coldSign_of_range codeAt_SG_ms_pair (by decide +kernel),
    codeAt_coldSign_of_range codeAt_SG_ms_next_pair (by decide +kernel),
    codeAt_coldSign_of_range codeAt_SG_ms_read (by decide +kernel),
    fun _ => codeAt_coldSign_of_range (CodeAt.sub codeAt_SG_ms_f 29 2 (by decide)) (by decide +kernel),
    fun _ => codeAt_coldSign_of_range (CodeAt.sub codeAt_SG_ms_f 107 2 (by decide)) (by decide +kernel),
    fun _ => codeAt_coldSign_of_range (CodeAt.sub codeAt_SG_ms_f 128 4 (by decide)) (by decide +kernel),
    fun _ => codeAt_coldSign_of_range (CodeAt.sub codeAt_SG_ms_f 167 1 (by decide)) (by decide +kernel)⟩,
    CodeAt1.of_drop1 (by decide) (by decide) (by decide) (by decide)
      (codeAt_coldSign_of_range hsearch1 (by decide +kernel)),
    codeAt_coldSign_of_range codeAt_SG_ms_hjoin (by decide +kernel),
    codeAt_coldSign_of_range (by
      have h := CodeAt.sub codeAt_SG_ms_twins 0 6 (by decide)
      rw [show SG_PC_ms_twins = ad bS 495 by decide] at h
      simpa [Nat.mul_zero, BitVec.add_zero, List.drop_zero] using h) (by decide +kernel)⟩

private theorem instrCycles_pos (i : Instruction) : 1 ≤ instructionCycles i := by
  cases i with
  | base j => cases j <;> simp [instructionCycles]
  | word wop _ _ _ => cases wop <;> simp [instructionCycles]
  | sraiw _ _ _ => simp [instructionCycles]

private theorem msteps_le_cycles {M : MemPred} {image : Image} {s t : MachineState} {k cyc : Nat}
    (h : MSteps M image s k cyc t) : k ≤ cyc := by
  induction h with
  | refl _ => exact le_rfl
  | @step _ _ _ i _ _ _ _ _ _ ih =>
    have := instrCycles_pos i
    omega

/-- Native `hash_merge_m` at any `rb ∈ {SG_VM_REGS, SG_CB_REGS}` and arbitrary `step`. -/
theorem hyb_hash_merge_step_at {rb : Word} (hrb : validRegBase rb) (g : MachineState)
    (hpc : g.pc = SG_PC_hash_merge_m)
    (kind layer word1 idx1 idx2 step : Nat) (l r : Node)
    (ha0 : g.getReg .x10 = packHdr0 0 kind layer idx1 idx2 step 0)
    (ha1 : g.getReg .x11 = BitVec.ofNat 64 word1)
    (ha2 : g.getReg .x12 = nodeLo0 l) (ha3 : g.getReg .x13 = nodeLo1 l) (ha4 : g.getReg .x14 = BitVec.ofNat 64 (nodeHiBit l))
    (ha5 : g.getReg .x15 = nodeLo0 r) (ha6 : g.getReg .x16 = nodeLo1 r) (ha7 : g.getReg .x17 = BitVec.ofNat 64 (nodeHiBit r)) :
    let q := wireCircuit 1 le_rfl kind layer word1 idx1 idx2 step [l, r]
    HybRunAt rb g (hQuery q) 80 (fun u ans c =>
      Ret g u hashMergeMClob hashBufRange ∧
      u.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
      u.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
      u.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
      u.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 ∧
      u.getReg .x12 = ADDR_HOUT ∧
      c.cycles ≤ 62 + ORACLE_QUERY_RISCV_CYCLES ∧ c.blocks = 1 ∧ c.calls = 1) :=
  HybRunAt.of_nat_sim hrb (idx := 878) (npc := NAT_PC_hash_merge_m) (m := 20)
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0 hnpc hx1 hs0 hs1 _ hs4 hregs _ hmem => by
      have hrun := (hashMergePacket_emu h_nat hnpc kind layer word1 idx1 idx2 step l r
        ((hregs .x10 (by decide)).trans ha0) ((hregs .x11 (by decide)).trans ha1)
        ((hregs .x12 (by decide)).trans ha2) ((hregs .x13 (by decide)).trans ha3) ((hregs .x14 (by decide)).trans ha4)
        ((hregs .x15 (by decide)).trans ha5) ((hregs .x16 (by decide)).trans ha6) ((hregs .x17 (by decide)).trans ha7)).toSimRun
      refine hrun.conseq (by decide) fun h_ret ans c ⟨hpc_r, h0', h8', h16', h24', hreg_p, hmem_p, _, _, _, r12, _, hc_eq⟩ _ => by
        have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hpc_r.trans (by rw [hx1]; decide)
        obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret hreg_p (by decide) hs0 hs1 hs4
        have hkp := cbHostKeep_of_ret hreg_p (by decide)
        have hvm := memEqOutside_vm_safe hmem_p (by intro rng hr; simp [hashBufRange] at hr; rcases hr with rfl; left; decide)
        refine ⟨hpc_ret, r8, r9, r20, hkp, hvm, fun ke hke =>
          ⟨natPostGuest_ret hm0 hregs hmem hreg_p hmem_p,
           (natPostGuest_getMem_safe (Or.inl (by decide))).trans h0',
           (natPostGuest_getMem_safe (Or.inl (by decide))).trans h8',
           (natPostGuest_getMem_safe (Or.inl (by decide))).trans h16',
           (natPostGuest_getMem_safe (Or.inl (by decide))).trans h24',
           (natPostGuest_getReg_clob (by decide)).trans r12,
           by subst hc_eq; simp [ExecCost.add]; omega,
           by subst hc_eq; rfl, by subst hc_eq; rfl⟩⟩

/-- Exact host-vs-guest cost invariant for `SimImpl.hybAt`. -/
def hybCostOK (m : Nat) (cg ch : ExecCost) : Prop :=
  cg.steps ≤ m ∧ cg.calls ≤ cg.steps ∧ cg.calls ≤ cg.blocks ∧
  ch.steps ≤ 21 * cg.steps + 3 * cg.calls ∧
  ch.cycles + 2577 * cg.blocks ≤ 21 * cg.cycles ∧
  ch.blocks = cg.blocks ∧ ch.calls = cg.calls

theorem hybCostOK.add {m₁ m₂ M : Nat} {cg₁ ch₁ cg₂ ch₂ : ExecCost}
    (h1 : hybCostOK m₁ cg₁ ch₁) (h2 : hybCostOK m₂ cg₂ ch₂)
    (hsum : cg₁.steps + cg₂.steps ≤ M) :
    hybCostOK M (cg₁.add cg₂) (ch₁.add ch₂) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h2
  refine ⟨hsum, by simp [ExecCost.add]; omega, by simp [ExecCost.add]; omega,
    by simp [ExecCost.add]; omega, by simp [ExecCost.add]; omega,
    by simp [ExecCost.add, a6, b6], by simp [ExecCost.add, a7, b7]⟩

/-- Hybrid VM backend (`HybRunAt rb` on `coldSignImage`) implementing `SimImpl M_vm`. -/
def SimImpl.hybAt (rb : Word) (hrb : validRegBase rb) : SimImpl M_vm where
  Run := fun image g {α} ideal m P =>
    image = coldSignImage →
      HybRunAt rb g ideal (24 * m) (fun u a ch => ∃ cg, P u a cg ∧ hybCostOK m cg ch)
  conseq := fun hr hm himp himg =>
    (hr himg).conseq (by omega) fun u a ch ⟨cg, hp, hok⟩ _ =>
      ⟨cg, himp u a cg hp hok.1, ⟨hok.1.trans hm, hok.2⟩⟩
  inv := fun hr hQ himg h hm =>
    ((hr himg h hm).inv hQ).conseq le_rfl fun _ a c ⟨⟨g', hm', hf, cg, hp, hok⟩, hq⟩ _ =>
      ⟨g', hm', hf, cg, ⟨hp, hq⟩, hok⟩
  of_steps_val := fun {image s t k cyc α} val hs himg => by
    subst himg
    have hle := msteps_le_cycles hs
    exact (HybRunAt.of_cold_steps_val hrb (msteps_coldSignImage_to_coldSteps hs) val).conseq (by omega)
      fun u a ch ⟨hu, ha, hst, hcy, hbl, hcl⟩ _ =>
        ⟨⟨k, cyc, 0, 0⟩, ⟨hu, ha, rfl⟩, le_rfl, Nat.zero_le _, le_rfl,
         by dsimp only; omega, by dsimp only; omega, hbl, hcl⟩
  of_hash := fun {image s q} hf ht0 hv hm hq himg => by
    subst himg
    obtain ⟨_, hf_sign, hcold⟩ := fetch_coldSignImage hf
    have hbl1 : 1 ≤ q.blocks := by unfold Query.blocks; omega
    exact (HybRunAt.of_hash hrb hf_sign ht0 hv (MHash_toSafe hm) hcold hq).conseq (by decide)
      fun u a ch ⟨hu, hst, hcy, hbl, hcl⟩ _ =>
        ⟨⟨1, ORACLE_QUERY_RISCV_CYCLES * q.blocks, q.blocks, 1⟩,
         ⟨hu, rfl⟩, le_rfl, le_rfl, hbl1,
         by dsimp only; omega, by dsimp only; unfold ORACLE_QUERY_RISCV_CYCLES at hcy ⊢; omega,
         hbl, hcl⟩
  steps_then := fun {image s t k cyc α ideal m P} hs hr himg => by
    subst himg
    have hle := msteps_le_cycles hs
    exact (HybRunAt.steps_then hrb (msteps_coldSignImage_to_coldSteps hs) (hr rfl)).conseq (by omega)
      fun u a ch ⟨c0, c', hs0, hc0, hb0, hcl0, ⟨cg', hp', hok'⟩, _, hceq⟩ _ => by
        subst hceq
        have hok0 : hybCostOK k ⟨k, cyc, 0, 0⟩ c0 :=
          ⟨le_rfl, Nat.zero_le _, le_rfl, by dsimp only; omega, by dsimp only; omega, hb0, hcl0⟩
        exact ⟨(ExecCost.mk k cyc 0 0).add cg', ⟨cg', hp', hok'.1, rfl⟩,
          hok0.add hok' (by dsimp only; have := hok'.1; omega)⟩
  bind_var := by
    intro image s α β ideal₁ ideal₂ m₁ M' m₂ P₁ P₂ h₁ hm hbound h₂ himg h hm0 fuel hfuel γ cont R hcont
    rw [bind_assoc]
    apply h₁ himg h hm0 fuel (by omega) (fun a => ideal₂ a >>= cont) R
    rintro h1 a ch₁ ⟨⟨g1, hm1, hf1, cg₁, hp₁, hok₁⟩, ho₁⟩ _
    have hbd := hbound g1 a cg₁ hp₁ hok₁.1
    have hch1_le : ch₁.steps ≤ 24 * cg₁.steps := by
      have := hok₁.2.1; have := hok₁.2.2.2.1; omega
    apply h₂ g1 a cg₁ hp₁ hok₁.1 himg h1 hm1 (fuel - ch₁.steps) (by omega) cont
      (fun e b tailBlks tailCalls =>
        R (e.charge ch₁.cycles ch₁.blocks) b (ch₁.blocks + tailBlks) (ch₁.calls + tailCalls))
    rintro h2 b ch₂ ⟨⟨g2, hm2, hf2, cg₂, hp₂, hok₂⟩, ho₂⟩ _
    have hok_all := hok₁.add hok₂ ((Nat.add_le_add_left hok₂.1 _).trans hbd)
    have hch_le : (ch₁.add ch₂).steps ≤ 24 * M' := by
      have := hok_all.1; have := hok_all.2.1; have := hok_all.2.2.2.1; omega
    have hc := hcont h2 b (ch₁.add ch₂)
      ⟨⟨g2, hm2, hf1.trans hf2, cg₁.add cg₂, ⟨g1, a, cg₁, cg₂, hp₁, hok₁.1, hp₂, hok₂.1, rfl⟩, hok_all⟩,
       ho₁.bind ho₂⟩ hch_le
    rw [Nat.sub_sub]
    refine hc.conseq ?_
    intro e g tailBlks tailCalls hr
    simpa [ExecCost.add, charge_charge, Nat.add_assoc] using hr

/-- Hybrid `SrHashOps` for `coldSignImage` at any `rb ∈ {SG_VM_REGS, SG_CB_REGS}`. -/
theorem srHashOps_hybAt (rb : Word) (hrb : validRegBase rb) :
    Z.SrHashOps (SimImpl.hybAt rb hrb) coldSignImage SG_PC_ms_search where
  merge := fun s hpc kind layer word1 idx1 idx2 step l r ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 _ =>
    (hyb_hash_merge_step_at hrb s (hpc.trans (by decide)) kind layer word1 idx1 idx2 step l r
      ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7).conseq (by decide)
      fun u ans ch ⟨hret, m0, m8, m16, m24, r12, hcyc, hblk, hcl⟩ hst =>
        ⟨⟨20, 19 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩,
         ⟨hret.1, m0, m8, m16, m24, r12, hret.2.1, hret.2.2, rfl⟩,
         le_rfl, by decide, le_rfl, by dsimp only; omega,
         by dsimp only; unfold ORACLE_QUERY_RISCV_CYCLES at hcyc ⊢; omega, hblk, hcl⟩
  hout := fun s hpc ans h12 hm0 hm8 hm16 _ =>
    (hyb_hout_nodem_at hrb s (hpc.trans (by decide)) ans h12 hm0 hm8 hm16).conseq (by decide)
      fun u _ ch ⟨hcyc, hblk, hcl, r10, r11, r12, hret⟩ hst =>
        ⟨⟨13, 16, 0, 0⟩,
         ⟨le_rfl, le_rfl, rfl, hret.1, r10, r11, r12, hret.2.1, fun a => hret.2.2 a (by simp)⟩,
         le_rfl, by decide, le_rfl, by dsimp only; omega, by dsimp only; omega, hblk, hcl⟩

abbrev nsP (i : Nat) : Word := ad NAT_PC_sort i
abbrev nsC (i n : Nat) : List (BitVec 32) := (NAT_CODE_sort.drop i).take n

shrincs_block b_nat_sort_pre := symRun {} (nsC 0 4) (nsP 0) 8
shrincs_block b_ns_init0 := symRun {} (nsC 4 2) (nsP 4) 6
shrincs_block b_ns_fill  := symRun {} (nsC 6 4) (nsP 6) 8
shrincs_block b_ns_out0  := symRun {} (nsC 10 3) (nsP 10) 6
shrincs_block b_ns_r1    := symRun {} (nsC 13 2) (nsP 13) 6
shrincs_block b_ns_r2    := symRun {} (nsC 15 1) (nsP 15) 6
shrincs_block b_ns_r3    := symRun {} (nsC 16 2) (nsP 16) 6
shrincs_block b_ns_r4    := symRun {} (nsC 18 1) (nsP 18) 6
shrincs_block b_ns_r5    := symRun {} (nsC 19 3) (nsP 19) 6
shrincs_block b_ns_s1    := symRun {} (nsC 22 3) (nsP 22) 6
shrincs_block b_ns_s2    := symRun {} (nsC 25 1) (nsP 25) 6
shrincs_block b_ns_s3    := symRun {} (nsC 26 3) (nsP 26) 6
shrincs_block b_ns_s4    := symRun {} (nsC 29 1) (nsP 29) 6
shrincs_block b_ns_s5    := symRun {} (nsC 30 3) (nsP 30) 6
shrincs_block b_ns_l     := symRun {} (nsC 33 3) (nsP 33) 6
shrincs_block b_ns_r     := symRun {} (nsC 36 2) (nsP 36) 6
shrincs_block b_ns_q     := symRun {} (nsC 38 2) (nsP 38) 6
shrincs_block b_ns_e     := symRun {} (nsC 40 2) (nsP 40) 6
shrincs_block b_ns_w     := symRun {} (nsC 42 5) (nsP 42) 8
shrincs_block b_ns_t0    := symRun {} (nsC 47 3) (nsP 47) 6
shrincs_block b_ns_t1    := symRun {} (nsC 50 1) (nsP 50) 6
shrincs_block b_ns_t2    := symRun {} (nsC 51 6) (nsP 51) 10
shrincs_block b_ns_t3    := symRun {} (nsC 57 3) (nsP 57) 6
shrincs_block b_ns_t4    := symRun { noAlias := true } (nsC 60 4) (nsP 60) 8

private theorem ns_sub (i n : Nat) (h : i + n ≤ 64) :
    CodeAt emuSignImage (nsP i) (nsC i n) :=
  CodeAt.sub codeAt_NAT_sort i n h

private theorem ns_okM_b {x : Nat} (hhi : x + 1 ≤ MEMORY_BYTES) (hm : M_vm x 1) :
    accessValid (BitVec.ofNat 64 x) 1 = true ∧ M_vm (BitVec.ofNat 64 x).toNat 1 := by
  have hx : (BitVec.ofNat 64 x).toNat = x := bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hhi; omega)
  refine ⟨?_, by rw [hx]; exact hm⟩
  unfold accessValid rangeValid
  simp only [hx, Nat.mod_one, decide_true, Bool.and_true, decide_eq_true_eq]
  exact hhi

private theorem ns_mvm_b_of_d {x : Nat} (h : M_vm x 8) : M_vm (x + 6) 1 := by
  unfold M_vm at h ⊢; omega

private theorem sb6_idem (w : Word) :
    StoreKind.b.merge (StoreKind.b.merge w 6 1#64) 6 1#64 = StoreKind.b.merge w 6 1#64 := by
  unfold StoreKind.merge replaceByte
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, hb]
  by_cases h48 : b < 48
  · simp [h48]
  · by_cases h56 : b < 56
    · have hlt : b - 48 < 8 := by omega
      have h64 : b - 48 < 64 := by omega
      have hff : (255 : Nat).testBit (b - 48) = true := by
        have : (255 : Nat) = 2 ^ 8 - 1 := rfl
        rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hlt
      simp [h48, h64, hlt, hff]
    · have hge : ¬(b - 48 < 8) := by omega
      have hff : (255 : Nat).testBit (b - 48) = false := Nat.testBit_lt_two_pow (by
        have : 256 ≤ 2 ^ (b - 48) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ b - 48)
        omega)
      simp [h48, hge, hff]

private theorem sb6_eq_or_tbit (w : Word) (h : w.toNat / 2 ^ 48 % 2 ^ 16 ≤ 1) :
    StoreKind.b.merge w 6 1#64 = w ||| tbit := by
  have hbit : ∀ b, 49 ≤ b → b < 56 → w.getLsbD b = false := by
    intro b hlo hhi
    have hlt : w.toNat / 2 ^ 48 % 2 ^ 16 < 2 ^ (b - 48) := by
      have : 2 ≤ 2 ^ (b - 48) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ b - 48)
      omega
    have htb : (w.toNat / 2 ^ 48 % 2 ^ 16).testBit (b - 48) = false := Nat.testBit_lt_two_pow hlt
    rw [Nat.testBit_mod_two_pow, decide_eq_true (by omega : b - 48 < 16), Bool.true_and,
      Nat.testBit_div_two_pow, show b - 48 + 48 = b by omega] at htb
    simpa [BitVec.getLsbD] using htb
  unfold StoreKind.merge replaceByte tbit
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, hb]
  by_cases h48 : b < 48
  · simp [h48]
  · by_cases heq : b = 48
    · subst heq; simp
    · by_cases h56 : b < 56
      · have hf := hbit b (by omega) h56
        have hlt : b - 48 < 8 := by omega
        have h64 : b - 48 < 64 := by omega
        have hne : b - 48 ≠ 0 := by omega
        have htb1 : (1 : Nat).testBit (b - 48) = false := by
          cases hk : b - 48 with
          | zero => omega
          | succ k => simp [Nat.testBit_succ]
        have hff : (255 : Nat).testBit (b - 48) = true := by
          have : (255 : Nat) = 2 ^ 8 - 1 := rfl
          rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hlt
        simp [h48, h64, hlt, hff, hf, htb1]
      · have hge : ¬(b - 48 < 8) := by omega
        have hne : b - 48 ≠ 0 := by omega
        have htb1 : (1 : Nat).testBit (b - 48) = false := by
          cases hk : b - 48 with
          | zero => omega
          | succ k => simp [Nat.testBit_succ]
        have hff : (255 : Nat).testBit (b - 48) = false := Nat.testBit_lt_two_pow (by
          have : 256 ≤ 2 ^ (b - 48) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ b - 48)
          omega)
        simp [h48, hge, hff, htb1]

private theorem ns_step_fill (s : MachineState) (hpc : s.pc = nsP 6) (h : OkM M_vm (s.getReg .x5)) :
    ∃ t, StpM M_vm emuSignImage NAT_PC_sort 4
      (if (s.getReg .x5 + 8#64).toNat < (s.getReg .x6).toNat then 6 else 10) [.x5, .x13] s t ∧
      t.getReg .x5 = s.getReg .x5 + 8#64 ∧ t.getReg .x13 = s.getReg .x13 + 24#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x5 then s.getReg .x13 else s.getMem a := by
  have st := symRun_msteps_sound (M := M_vm) 0 (fun _ _ _ _ => by omega) b_ns_fill (ns_sub 6 4 (by decide)) s hpc
    (by simp only [Result.obligsM, b_ns_fill.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval, BitVec.add_zero]; exact h)
  refine ⟨b_ns_fill.res.toState s, ⟨st, ?_, SymState.regsPreserved rfl s _⟩, rfl, rfl, fun a => by
    simp only [Result.toState_getMem, b_ns_fill.res, memEval, Addr.eval, E.eval, BitVec.add_zero]⟩
  simp only [Result.toState_pc, b_ns_fill.res, E.eval, BinOp.eval, CmpOp.eval, BitVec.ult]
  by_cases hlt : (s.getReg .x5 + 8#64).toNat < (s.getReg .x6).toNat
  · simp only [hlt, decide_true, ↓reduceIte]; decide
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]; decide

private theorem ns_fill {a eb m : Nat} (a8 : a % 8 = 0) (ab : a + 8 * m + 8 ≤ MEMORY_BYTES)
    (haM : ∀ z, a ≤ z → z + 8 ≤ a + 8 * m + 8 → M_vm z 8) :
    ∀ (N : Nat) {s : MachineState} {i : Nat}, i + N + 1 = m → s.pc = nsP 6 →
      s.getReg .x5 = BitVec.ofNat 64 (a + 8 * i) → s.getReg .x6 = BitVec.ofNat 64 (a + 8 * m) →
      s.getReg .x13 = BitVec.ofNat 64 (eb + 24 * i) →
      ∃ t, StpM M_vm emuSignImage NAT_PC_sort (4 * (N + 1)) 10 [.x5, .x13] s t ∧
        Arr t (a + 8 * i) (ptr eb (List.range' i (N + 1))) ∧ MemEqOutside [(a + 8 * i, a + 8 * m)] s t := by
  intro N
  induction N with
  | zero =>
    intro s i hi hpc r5 r6 r13
    obtain ⟨t, ht, -, -, mt⟩ := ns_step_fill s hpc (by rw [r5]; exact okM (by omega) (by omega) (haM _ (by omega) (by omega)))
    rw [r5, r6, ad8, tn (by omega), tn (by omega), if_neg (by omega)] at ht
    rw [r5, r13] at mt
    exact ⟨t, ht, arr_cons.mpr ⟨by rw [mt, if_pos rfl], Arr.nil _ _⟩, memOut mt (by omega) (by omega)⟩
  | succ N ih =>
    intro s i hi hpc r5 r6 r13
    obtain ⟨t, ht, t5, t13, mt⟩ := ns_step_fill s hpc (by rw [r5]; exact okM (by omega) (by omega) (haM _ (by omega) (by omega)))
    rw [r5, r6, ad8, tn (by omega), tn (by omega), if_pos (by omega)] at ht
    rw [r5, r13] at mt
    obtain ⟨u, hu, au, ou⟩ := ih (s := t) (i := i + 1) (by omega) ht.pc
      (by rw [t5, r5, ad8]; congr 1) ((ht.keep .x6).trans r6) (by rw [t13, r13, ad8]; congr 1)
    have j := ht.trans hu [.x5, .x13]
    rw [show 4 + 4 * (N + 1) = 4 * (N + 1 + 1) by omega] at j
    refine ⟨u, j, ?_, fun x hx => ?_⟩
    · rw [List.range'_succ]
      refine arr_cons.mpr ⟨?_, au⟩
      rw [ou _ (fun r hr => by rw [List.mem_singleton.mp hr, tn (by omega)]; dsimp only; omega), mt, if_pos rfl]
    · rw [outMono ou (by omega) le_rfl x hx, memOut mt (v := a + 8 * m) (by omega) (by omega) x hx]

private theorem ns_head {s : MachineState} {a c lo w m : Nat} (hpc : s.pc = nsP 13)
    (r5 : s.getReg .x5 = BitVec.ofNat 64 (a + 8 * m))
    (r6 : s.getReg .x6 = BitVec.ofNat 64 (a + 8 * lo))
    (r14 : s.getReg .x14 = BitVec.ofNat 64 (8 * w))
    (r28 : s.getReg .x28 = BitVec.ofNat 64 (c + 8 * lo))
    (hw : w < m) (hlo : lo < m) (hab : a + 8 * m + 8 ≤ MEMORY_BYTES) (hcb : c + 8 * m + 8 ≤ MEMORY_BYTES) :
    ∃ t k, k ≤ 9 ∧ StpM M_vm emuSignImage NAT_PC_sort k 22 [.x7, .x13, .x15, .x16] s t ∧
      t.getReg .x6 = BitVec.ofNat 64 (a + 8 * lo) ∧
      t.getReg .x15 = BitVec.ofNat 64 (a + 8 * min (lo + w) m) ∧
      t.getReg .x7 = BitVec.ofNat 64 (a + 8 * min (lo + w) m) ∧
      t.getReg .x16 = BitVec.ofNat 64 (a + 8 * min (lo + 2 * w) m) ∧
      t.getReg .x28 = BitVec.ofNat 64 (c + 8 * lo) ∧
      t.getReg .x13 = BitVec.ofNat 64 (c + 8 * min (lo + 2 * w) m) ∧
      ∀ x, t.getMem x = s.getMem x := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have tl : ∀ x, x < 2 ^ 64 → (BitVec.ofNat 64 x).toNat = x := fun x h => bv_ofNat_toNat_of_lt h
  have p1 : ∃ t k, k ≤ 3 ∧ StpM M_vm emuSignImage NAT_PC_sort k 16 [.x15] s t ∧
      t.getReg .x15 = BitVec.ofNat 64 (a + 8 * min (lo + w) m) ∧ ∀ x, t.getMem x = s.getMem x := by
    have st1 := symRun_msteps_sound (M := M_vm) 0 (fun _ _ _ _ => by omega) b_ns_r1 (ns_sub 13 2 (by decide)) s hpc trivial
    set t1 := b_ns_r1.res.toState s
    have ht1r : RegsPreserved [.x15] s t1 := SymState.regsPreserved rfl s _
    have ht1m : ∀ x, t1.getMem x = s.getMem x := SymState.memEq_of_nil rfl s _
    have ht1_15 : t1.getReg .x15 = BitVec.ofNat 64 (a + 8 * lo + 8 * w) := by
      simp only [t1, Result.toState_getReg, b_ns_r1.res, RegFile.get, E.eval, BinOp.eval, r6, r14, ad8]
    by_cases g : a + 8 * lo + 8 * w < a + 8 * m
    · have ht1pc : t1.pc = nsP 16 := by
        simp only [t1, Result.toState_pc, b_ns_r1.res, E.eval, BinOp.eval, CmpOp.eval, BitVec.ult, r6, r14, r5, ad8,
          tl (a + 8 * lo + 8 * w) (by omega), tl (a + 8 * m) (by omega), g, decide_true, ↓reduceIte]
      exact ⟨t1, 2, by omega, ⟨st1, ht1pc, ht1r⟩, by rw [ht1_15]; congr 1; omega, ht1m⟩
    · have ht1pc : t1.pc = nsP 15 := by
        simp only [t1, Result.toState_pc, b_ns_r1.res, E.eval, BinOp.eval, CmpOp.eval, BitVec.ult, r6, r14, r5, ad8,
          tl (a + 8 * lo + 8 * w) (by omega), tl (a + 8 * m) (by omega), g, decide_false, Bool.false_eq_true, ↓reduceIte]
      have st2 := symRun_msteps_sound (M := M_vm) 0 (fun _ _ _ _ => by omega) b_ns_r2 (ns_sub 15 1 (by decide)) t1 ht1pc trivial
      set t2 := b_ns_r2.res.toState t1
      have ht2r : RegsPreserved [.x15] t1 t2 := SymState.regsPreserved rfl t1 _
      have ht2m : ∀ x, t2.getMem x = t1.getMem x := SymState.memEq_of_nil rfl t1 _
      refine ⟨t2, 3, le_rfl, ⟨st1.trans st2, by simp [t2, b_ns_r2.res, E.eval]; decide,
        ht1r.trans ht2r (fun _ h => h) (fun _ h => h)⟩, ?_, fun x => (ht2m x).trans (ht1m x)⟩
      simp only [t2, Result.toState_getReg, b_ns_r2.res, RegFile.get, E.eval, ht1r .x5 (by decide), r5]
      congr 1; omega
  obtain ⟨t, k1, hk1, ht, t15, mt⟩ := p1
  have p2 : ∃ u k, k ≤ 3 ∧ StpM M_vm emuSignImage NAT_PC_sort k 19 [.x16] t u ∧
      u.getReg .x16 = BitVec.ofNat 64 (a + 8 * min (lo + 2 * w) m) ∧ ∀ x, u.getMem x = t.getMem x := by
    have t14 := (ht.keep .x14).trans r14
    have t5 := (ht.keep .x5).trans r5
    have st1 := symRun_msteps_sound (M := M_vm) 0 (fun _ _ _ _ => by omega) b_ns_r3 (ns_sub 16 2 (by decide)) t ht.pc trivial
    set u1 := b_ns_r3.res.toState t
    have hu1r : RegsPreserved [.x16] t u1 := SymState.regsPreserved rfl t _
    have hu1m : ∀ x, u1.getMem x = t.getMem x := SymState.memEq_of_nil rfl t _
    have hu1_16 : u1.getReg .x16 = BitVec.ofNat 64 (a + 8 * min (lo + w) m + 8 * w) := by
      simp only [u1, Result.toState_getReg, b_ns_r3.res, RegFile.get, E.eval, BinOp.eval, t15, t14, ad8]
    by_cases g : a + 8 * min (lo + w) m + 8 * w < a + 8 * m
    · have hu1pc : u1.pc = nsP 19 := by
        simp only [u1, Result.toState_pc, b_ns_r3.res, E.eval, BinOp.eval, CmpOp.eval, BitVec.ult, t15, t14, t5, ad8,
          tl (a + 8 * min (lo + w) m + 8 * w) (by omega), tl (a + 8 * m) (by omega), g, decide_true, ↓reduceIte]
      exact ⟨u1, 2, by omega, ⟨st1, hu1pc, hu1r⟩, by rw [hu1_16]; congr 1; omega, hu1m⟩
    · have hu1pc : u1.pc = nsP 18 := by
        simp only [u1, Result.toState_pc, b_ns_r3.res, E.eval, BinOp.eval, CmpOp.eval, BitVec.ult, t15, t14, t5, ad8,
          tl (a + 8 * min (lo + w) m + 8 * w) (by omega), tl (a + 8 * m) (by omega), g, decide_false, Bool.false_eq_true, ↓reduceIte]
      have st2 := symRun_msteps_sound (M := M_vm) 0 (fun _ _ _ _ => by omega) b_ns_r4 (ns_sub 18 1 (by decide)) u1 hu1pc trivial
      set u2 := b_ns_r4.res.toState u1
      have hu2r : RegsPreserved [.x16] u1 u2 := SymState.regsPreserved rfl u1 _
      have hu2m : ∀ x, u2.getMem x = u1.getMem x := SymState.memEq_of_nil rfl u1 _
      refine ⟨u2, 3, le_rfl, ⟨st1.trans st2, by simp [u2, b_ns_r4.res, E.eval]; decide,
        hu1r.trans hu2r (fun _ h => h) (fun _ h => h)⟩, ?_, fun x => (hu2m x).trans (hu1m x)⟩
      simp only [u2, Result.toState_getReg, b_ns_r4.res, RegFile.get, E.eval, hu1r .x5 (by decide), t5]
      congr 1; omega
  obtain ⟨u, k2, hk2, hu, u16, mu⟩ := p2
  have j := ht.trans hu [.x15, .x16]
  have u6 := (j.keep .x6).trans r6
  have u15 := (hu.keep .x15).trans t15
  have u28 := (j.keep .x28).trans r28
  have st3 := symRun_msteps_sound (M := M_vm) 0 (fun _ _ _ _ => by omega) b_ns_r5 (ns_sub 19 3 (by decide)) u hu.pc trivial
  set v := b_ns_r5.res.toState u
  have hvr : RegsPreserved [.x7, .x13] u v := SymState.regsPreserved rfl u _
  have hvm : ∀ x, v.getMem x = u.getMem x := SymState.memEq_of_nil rfl u _
  have hvpc : v.pc = nsP 22 := by simp [v, b_ns_r5.res, E.eval]; decide
  have hv : StpM M_vm emuSignImage NAT_PC_sort 3 22 [.x7, .x13] u v := ⟨st3, hvpc, hvr⟩
  refine ⟨v, k1 + k2 + 3, by omega, j.trans hv _,
    (hvr .x6 (by decide)).trans u6, (hvr .x15 (by decide)).trans u15,
    by simp only [v, Result.toState_getReg, b_ns_r5.res, RegFile.get, E.eval, u15],
    (hvr .x16 (by decide)).trans u16, (hvr .x28 (by decide)).trans u28, ?_,
    fun x => (hvm x).trans ((mu x).trans (mt x))⟩
  simp only [v, Result.toState_getReg, b_ns_r5.res, RegFile.get, E.eval, BinOp.eval, u28, u16, u6]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub, tl _ (by omega), tl _ (by omega), tl _ (by omega), tl _ (by omega)]
  have hle : a + 8 * lo ≤ a + 8 * min (lo + 2 * w) m := by omega
  omega

private theorem ns_cmp {s : MachineState} (hpc : s.pc = nsP 25) {eb n x y q e₂ : Nat} {K : Nat → Nat}
    (hK : Ks s eb n K) (hx : x < n) (hy : y < n)
    (h8 : eb % 8 = 0) (hb : eb + 24 * n ≤ MEMORY_BYTES) (heM : ∀ z, eb ≤ z → z + 8 ≤ eb + 24 * n → M_vm z 8)
    (r7 : s.getReg .x7 = BitVec.ofNat 64 q) (r16 : s.getReg .x16 = BitVec.ofNat 64 e₂) (hq : q < e₂) (he : e₂ ≤ MEMORY_BYTES)
    (r29 : s.getReg .x29 = BitVec.ofNat 64 (eb + 24 * x)) (r30 : s.getReg .x30 = BitVec.ofNat 64 (eb + 24 * y)) :
    ∃ t k, k ≤ 8 ∧ StpM M_vm emuSignImage NAT_PC_sort k (if K x ≤ K y then 33 else 36) [.x17, .x31] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have st1 := symRun_msteps_sound (M := M_vm) 0 (fun _ _ _ _ => by omega) b_ns_s2 (ns_sub 25 1 (by decide)) s hpc trivial
  set s1 := b_ns_s2.res.toState s
  have h1r : RegsPreserved [] s s1 := SymState.regsPreserved rfl s _
  have m1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have h1pc : s1.pc = nsP 26 := by
    simp only [s1, Result.toState_pc, b_ns_s2.res, E.eval, CmpOp.eval, BitVec.ult, r7, r16, tn (x := q) (by omega), tn he,
      hq, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; decide
  have h1 : StpM M_vm emuSignImage NAT_PC_sort 1 26 [] s s1 := ⟨st1, h1pc, h1r⟩
  have k29 := (h1.keep .x29).trans r29
  have k30 := (h1.keep .x30).trans r30
  have st2 := symRun_msteps_sound (M := M_vm) 0 (fun _ _ _ _ => by omega) b_ns_s3 (ns_sub 26 3 (by decide)) s1 h1pc (by
    simp only [Result.obligsM, b_ns_s3.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval, BitVec.add_zero, k29, k30]
    exact ⟨okM (by omega) (by omega) (heM _ (by omega) (by omega)), okM (by omega) (by omega) (heM _ (by omega) (by omega))⟩)
  set s2 := b_ns_s3.res.toState s1
  have h2r : RegsPreserved [.x17, .x31] s1 s2 := SymState.regsPreserved rfl s1 _
  have m2 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil rfl s1 _
  have m12 : ∀ a, s2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  have a17 : s2.getReg .x17 = s.getMem (BitVec.ofNat 64 (eb + 24 * x)) := by
    simp only [s2, Result.toState_getReg, b_ns_s3.res, RegFile.get, E.eval, k29, m1]
  have a31 : s2.getReg .x31 = s.getMem (BitVec.ofNat 64 (eb + 24 * y)) := by
    simp only [s2, Result.toState_getReg, b_ns_s3.res, RegFile.get, E.eval, k30, m1]
  have kx := hK x hx; have ky := hK y hy; unfold keyAt at kx ky
  have bx := (s.getMem (BitVec.ofNat 64 (eb + 24 * x + 8))).isLt
  have bY := (s.getMem (BitVec.ofNat 64 (eb + 24 * y + 8))).isLt
  by_cases c1 : (s.getMem (BitVec.ofNat 64 (eb + 24 * x))).toNat < (s.getMem (BitVec.ofNat 64 (eb + 24 * y))).toNat
  · have h2pc : s2.pc = nsP 33 := by
      simp only [s2, Result.toState_pc, b_ns_s3.res, E.eval, CmpOp.eval, BitVec.ult, k29, k30, m1, c1, decide_true, ↓reduceIte]; decide
    refine ⟨s2, 4, by omega, ?_, m12⟩
    rw [if_pos (by omega)]
    exact h1.trans ⟨st2, h2pc, h2r⟩ [.x17, .x31]
  · have h2pc : s2.pc = nsP 29 := by
      simp only [s2, Result.toState_pc, b_ns_s3.res, E.eval, CmpOp.eval, BitVec.ult, k29, k30, m1, c1, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
    have h2 : StpM M_vm emuSignImage NAT_PC_sort 3 29 [.x17, .x31] s1 s2 := ⟨st2, h2pc, h2r⟩
    have st3 := symRun_msteps_sound (M := M_vm) 0 (fun _ _ _ _ => by omega) b_ns_s4 (ns_sub 29 1 (by decide)) s2 h2pc trivial
    set s3 := b_ns_s4.res.toState s2
    have h3r : RegsPreserved [] s2 s3 := SymState.regsPreserved rfl s2 _
    have m3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil rfl s2 _
    by_cases c2 : s.getMem (BitVec.ofNat 64 (eb + 24 * x)) = s.getMem (BitVec.ofNat 64 (eb + 24 * y))
    · have h3pc : s3.pc = nsP 30 := by
        simp only [s3, Result.toState_pc, b_ns_s4.res, E.eval, CmpOp.eval, a17, a31, c2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
      have h3 : StpM M_vm emuSignImage NAT_PC_sort 1 30 [] s2 s3 := ⟨st3, h3pc, h3r⟩
      have c2' := congrArg BitVec.toNat c2
      have j29 := ((h2.trans h3 [.x17, .x31]).keep .x29).trans k29
      have j30 := ((h2.trans h3 [.x17, .x31]).keep .x30).trans k30
      have st4 := symRun_msteps_sound (M := M_vm) 0 (fun _ _ _ _ => by omega) b_ns_s5 (ns_sub 30 3 (by decide)) s3 h3pc (by
        simp only [Result.obligsM, b_ns_s5.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval, j29, j30, ad8]
        exact ⟨okM (by omega) (by omega) (heM _ (by omega) (by omega)), okM (by omega) (by omega) (heM _ (by omega) (by omega))⟩)
      set s4 := b_ns_s5.res.toState s3
      have h4r : RegsPreserved [.x17, .x31] s3 s4 := SymState.regsPreserved rfl s3 _
      have m4 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil rfl s3 _
      have h4pc : s4.pc = nsP (if K x ≤ K y then 33 else 36) := by
        simp only [s4, Result.toState_pc, b_ns_s5.res, E.eval, BinOp.eval, CmpOp.eval, BitVec.ult, j29, j30, ad8, m3, m12]
        by_cases hlt : (s.getMem (BitVec.ofNat 64 (eb + 24 * y + 8))).toNat < (s.getMem (BitVec.ofNat 64 (eb + 24 * x + 8))).toNat
        · rw [if_pos (decide_eq_true hlt), if_neg (by omega)]
        · rw [if_neg (by simp [hlt]), if_pos (by omega)]
      exact ⟨s4, 8, le_rfl, ((h1.trans h2 [.x17, .x31]).trans h3 [.x17, .x31]).trans ⟨st4, h4pc, h4r⟩ [.x17, .x31],
        fun a => (m4 a).trans ((m3 a).trans (m12 a))⟩
    · have h3pc : s3.pc = nsP 36 := by
        simp only [s3, Result.toState_pc, b_ns_s4.res, E.eval, CmpOp.eval, a17, a31, bne_iff_ne, ne_eq, c2,
          not_false_eq_true, decide_true, ↓reduceIte]; decide
      have c2' : (s.getMem (BitVec.ofNat 64 (eb + 24 * x))).toNat ≠ (s.getMem (BitVec.ofNat 64 (eb + 24 * y))).toNat :=
        fun e => c2 (BitVec.eq_of_toNat_eq e)
      refine ⟨s3, 5, by omega, ?_, fun a => (m3 a).trans (m12 a)⟩
      rw [if_neg (by omega)]
      exact (h1.trans h2 [.x17, .x31]).trans ⟨st3, h3pc, h3r⟩ [.x17, .x31]

private theorem ns_putL {s : MachineState} (hpc : s.pc = nsP 33) {p r z : Nat}
    (r6 : s.getReg .x6 = BitVec.ofNat 64 p) (r28 : s.getReg .x28 = BitVec.ofNat 64 r)
    (r13 : s.getReg .x13 = BitVec.ofNat 64 z) (h8 : r % 8 = 0) (hr : r + 8 ≤ z) (hz : z ≤ MEMORY_BYTES) (hrM : M_vm r 8) :
    ∃ t, StpM M_vm emuSignImage NAT_PC_sort 5 (if r + 8 < z then 22 else 40) [.x6, .x28] s t ∧
      t.getReg .x6 = BitVec.ofNat 64 (p + 8) ∧ t.getReg .x28 = BitVec.ofNat 64 (r + 8) ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 r then s.getReg .x29 else s.getMem a := by
  have st1 := symRun_msteps_sound (M := M_vm) 0 (fun _ _ _ _ => by omega) b_ns_l (ns_sub 33 3 (by decide)) s hpc (by
    simp only [Result.obligsM, b_ns_l.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval, BitVec.add_zero, r28]
    exact okM h8 (by omega) hrM)
  set s1 := b_ns_l.res.toState s
  have h1pc : s1.pc = nsP 38 := by simp [s1, b_ns_l.res, E.eval]; decide
  have h1r : RegsPreserved [.x6] s s1 := SymState.regsPreserved rfl s _
  have st2 := symRun_msteps_sound (M := M_vm) 0 (fun _ _ _ _ => by omega) b_ns_q (ns_sub 38 2 (by decide)) s1 h1pc trivial
  set s2 := b_ns_q.res.toState s1
  have h2r : RegsPreserved [.x28] s1 s2 := SymState.regsPreserved rfl s1 _
  have h2pc : s2.pc = nsP (if r + 8 < z then 22 else 40) := by
    simp only [s2, Result.toState_pc, b_ns_q.res, E.eval, BinOp.eval, CmpOp.eval, BitVec.ult,
      h1r .x28 (by decide), h1r .x13 (by decide), r28, r13, ad8, tn (x := r + 8) (by omega), tn hz]
    by_cases hlt : r + 8 < z
    · rw [if_pos (decide_eq_true hlt), if_pos hlt]
    · rw [if_neg (by simp [hlt]), if_neg hlt]
  refine ⟨s2, ⟨st1.trans st2, h2pc, h1r.trans h2r (by decide) (by decide)⟩, ?_, ?_, fun a => ?_⟩
  · rw [h2r .x6 (by decide)]; simp only [s1, Result.toState_getReg, b_ns_l.res, RegFile.get, E.eval, BinOp.eval, r6, ad8]
  · simp only [s2, Result.toState_getReg, b_ns_q.res, RegFile.get, E.eval, BinOp.eval, h1r .x28 (by decide), r28, ad8]
  · have hm2 : ∀ x, s2.getMem x = s1.getMem x := SymState.memEq_of_nil rfl s1 _
    rw [hm2 a]; simp only [s1, Result.toState_getMem, b_ns_l.res, memEval, Addr.eval, E.eval, BitVec.add_zero, r28]

private theorem ns_putR {s : MachineState} (hpc : s.pc = nsP 36) {q r z : Nat}
    (r7 : s.getReg .x7 = BitVec.ofNat 64 q) (r28 : s.getReg .x28 = BitVec.ofNat 64 r)
    (r13 : s.getReg .x13 = BitVec.ofNat 64 z) (h8 : r % 8 = 0) (hr : r + 8 ≤ z) (hz : z ≤ MEMORY_BYTES) (hrM : M_vm r 8) :
    ∃ t, StpM M_vm emuSignImage NAT_PC_sort 4 (if r + 8 < z then 22 else 40) [.x7, .x28] s t ∧
      t.getReg .x7 = BitVec.ofNat 64 (q + 8) ∧ t.getReg .x28 = BitVec.ofNat 64 (r + 8) ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 r then s.getReg .x30 else s.getMem a := by
  have st1 := symRun_msteps_sound (M := M_vm) 0 (fun _ _ _ _ => by omega) b_ns_r (ns_sub 36 2 (by decide)) s hpc (by
    simp only [Result.obligsM, b_ns_r.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval, BitVec.add_zero, r28]
    exact okM h8 (by omega) hrM)
  set s1 := b_ns_r.res.toState s
  have h1pc : s1.pc = nsP 38 := by simp [s1, b_ns_r.res, E.eval]; decide
  have h1r : RegsPreserved [.x7] s s1 := SymState.regsPreserved rfl s _
  have st2 := symRun_msteps_sound (M := M_vm) 0 (fun _ _ _ _ => by omega) b_ns_q (ns_sub 38 2 (by decide)) s1 h1pc trivial
  set s2 := b_ns_q.res.toState s1
  have h2r : RegsPreserved [.x28] s1 s2 := SymState.regsPreserved rfl s1 _
  have h2pc : s2.pc = nsP (if r + 8 < z then 22 else 40) := by
    simp only [s2, Result.toState_pc, b_ns_q.res, E.eval, BinOp.eval, CmpOp.eval, BitVec.ult,
      h1r .x28 (by decide), h1r .x13 (by decide), r28, r13, ad8, tn (x := r + 8) (by omega), tn hz]
    by_cases hlt : r + 8 < z
    · rw [if_pos (decide_eq_true hlt), if_pos hlt]
    · rw [if_neg (by simp [hlt]), if_neg hlt]
  refine ⟨s2, ⟨st1.trans st2, h2pc, h1r.trans h2r (by decide) (by decide)⟩, ?_, ?_, fun a => ?_⟩
  · rw [h2r .x7 (by decide)]; simp only [s1, Result.toState_getReg, b_ns_r.res, RegFile.get, E.eval, BinOp.eval, r7, ad8]
  · simp only [s2, Result.toState_getReg, b_ns_q.res, RegFile.get, E.eval, BinOp.eval, h1r .x28 (by decide), r28, ad8]
  · have hm2 : ∀ x, s2.getMem x = s1.getMem x := SymState.memEq_of_nil rfl s1 _
    rw [hm2 a]; simp only [s1, Result.toState_getMem, b_ns_r.res, memEval, Addr.eval, E.eval, BitVec.add_zero, r28]

private theorem ns_step {s : MachineState} {eb n p q r : Nat} {K : Nat → Nat} {L R : List Nat}
    (hpc : s.pc = nsP 22) (h : StI s eb n K L R p q r) (hM : StIM M_vm eb n L R p q r) (hne : 0 < L.length + R.length) :
    ∃ t k m L' R' p' q', k ≤ 16 ∧ StpM M_vm emuSignImage NAT_PC_sort k (if 0 < L'.length + R'.length then 22 else 40) clS s t ∧
      mrg K L R = m :: mrg K L' R' ∧ L.length + R.length = L'.length + R'.length + 1 ∧
      StI t eb n K L' R' p' q' (r + 8) ∧ StIM M_vm eb n L' R' p' q' (r + 8) ∧
      t.getMem (BitVec.ofNat 64 r) = BitVec.ofNat 64 (eb + 24 * m) ∧ MemEqOutside [(r, r + 8)] s t := by
  have h' := h
  obtain ⟨h6, h15, h7, h16, h28, h13, aL, aR, nL, nR, ks, p8, q8, r8, e8, pb, qb, rb, eB, dp, dq, de⟩ := h'
  have st1 := symRun_msteps_sound (M := M_vm) 0 (fun _ _ _ _ => by omega) b_ns_s1 (ns_sub 22 3 (by decide)) s hpc (by
    simp only [Result.obligsM, b_ns_s1.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval, BitVec.add_zero, h6, h7]
    exact ⟨okM q8 (by omega) (hM.qM q le_rfl (by omega)), okM p8 (by omega) (hM.pM p le_rfl (by omega))⟩)
  set u := b_ns_s1.res.toState s
  have hur : RegsPreserved [.x29, .x30] s u := SymState.regsPreserved rfl s _
  have mu : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have a29 : u.getReg .x29 = s.getMem (BitVec.ofNat 64 p) := by simp only [u, Result.toState_getReg, b_ns_s1.res, RegFile.get, E.eval, h6]
  have a30 : u.getReg .x30 = s.getMem (BitVec.ofNat 64 q) := by simp only [u, Result.toState_getReg, b_ns_s1.res, RegFile.get, E.eval, h7]
  have hupc : u.pc = nsP (if p < p + 8 * L.length then 25 else 36) := by
    simp only [u, Result.toState_pc, b_ns_s1.res, E.eval, CmpOp.eval, BitVec.ult, h6, h15,
      tn (x := p) (by omega), tn (x := p + 8 * L.length) (by omega)]
    by_cases hlt : p < p + 8 * L.length
    · rw [if_pos hlt, show (!decide (p < p + 8 * L.length)) = false by simp [hlt]]; decide
    · rw [if_neg hlt, show (!decide (p < p + 8 * L.length)) = true by simp [hlt]]; decide
  have hu : StpM M_vm emuSignImage NAT_PC_sort 3 (if p < p + 8 * L.length then 25 else 36) [.x29, .x30] s u := ⟨st1, hupc, hur⟩
  have goL : ∀ x L₁ v k, L = x :: L₁ → StpM M_vm emuSignImage NAT_PC_sort k 33 [.x17, .x29, .x30, .x31] s v → k ≤ 11 →
      (∀ a, v.getMem a = s.getMem a) → v.getReg .x29 = BitVec.ofNat 64 (eb + 24 * x) → mrg K L R = x :: mrg K L₁ R →
      ∃ t k m L' R' p' q', k ≤ 16 ∧ StpM M_vm emuSignImage NAT_PC_sort k (if 0 < L'.length + R'.length then 22 else 40) clS s t ∧
        mrg K L R = m :: mrg K L' R' ∧ L.length + R.length = L'.length + R'.length + 1 ∧
        StI t eb n K L' R' p' q' (r + 8) ∧ StIM M_vm eb n L' R' p' q' (r + 8) ∧
        t.getMem (BitVec.ofNat 64 r) = BitVec.ofNat 64 (eb + 24 * m) ∧ MemEqOutside [(r, r + 8)] s t := by
    rintro x L₁ v k rfl hv hk mv v29 hmr
    have hl : (x :: L₁).length = L₁.length + 1 := rfl
    obtain ⟨t, ht, t6, t28, mt⟩ := ns_putL hv.pc ((hv.keep .x6).trans h6) ((hv.keep .x28).trans h28) ((hv.keep .x13).trans h13) r8 (by omega) rb (hM.rM r le_rfl (by omega))
    have hm : MemEqOutside [(r, r + 8)] s t := memOut (w := v.getReg .x29) (fun a => by rw [mt, mv]) (by omega) le_rfl
    refine ⟨t, k + 5, x, L₁, R, p + 8, q, by omega, ?_, hmr, by omega, h.left hv.regs ht.regs (by decide) t6 t28 hm, hM.left, by rw [mt, if_pos rfl, v29], hm⟩
    have e : (if 0 < L₁.length + R.length then 22 else 40) = if r + 8 < r + 8 * ((x :: L₁).length + R.length) then 22 else 40 := by split_ifs <;> omega
    rw [e]; exact hv.trans ht clS
  have goR : ∀ y R₁ v k, R = y :: R₁ → StpM M_vm emuSignImage NAT_PC_sort k 36 [.x17, .x29, .x30, .x31] s v → k ≤ 12 →
      (∀ a, v.getMem a = s.getMem a) → v.getReg .x30 = BitVec.ofNat 64 (eb + 24 * y) → mrg K L R = y :: mrg K L R₁ →
      ∃ t k m L' R' p' q', k ≤ 16 ∧ StpM M_vm emuSignImage NAT_PC_sort k (if 0 < L'.length + R'.length then 22 else 40) clS s t ∧
        mrg K L R = m :: mrg K L' R' ∧ L.length + R.length = L'.length + R'.length + 1 ∧
        StI t eb n K L' R' p' q' (r + 8) ∧ StIM M_vm eb n L' R' p' q' (r + 8) ∧
        t.getMem (BitVec.ofNat 64 r) = BitVec.ofNat 64 (eb + 24 * m) ∧ MemEqOutside [(r, r + 8)] s t := by
    rintro y R₁ v k rfl hv hk mv v30 hmr
    have hl : (y :: R₁).length = R₁.length + 1 := rfl
    obtain ⟨t, ht, t7, t28, mt⟩ := ns_putR hv.pc ((hv.keep .x7).trans h7) ((hv.keep .x28).trans h28) ((hv.keep .x13).trans h13) r8 (by omega) rb (hM.rM r le_rfl (by omega))
    have hm : MemEqOutside [(r, r + 8)] s t := memOut (w := v.getReg .x30) (fun a => by rw [mt, mv]) (by omega) le_rfl
    refine ⟨t, k + 4, y, L, R₁, p, q + 8, by omega, ?_, hmr, by omega, h.right hv.regs ht.regs (by decide) t7 t28 hm, hM.right, by rw [mt, if_pos rfl, v30], hm⟩
    have e : (if 0 < L.length + R₁.length then 22 else 40) = if r + 8 < r + 8 * (L.length + (y :: R₁).length) then 22 else 40 := by split_ifs <;> omega
    rw [e]; exact hv.trans ht clS
  rcases hL : L with _ | ⟨x, L₁⟩
  · rcases hR : R with _ | ⟨y, R₁⟩
    · subst hL hR; simp at hne
    · rw [← hL, ← hR]
      rw [if_neg (by subst hL; simp)] at hu
      have a0 := (arr_cons.mp (by rw [hR] at aR; exact aR)).1
      exact goR y R₁ u 3 hR ⟨hu.run, hu.pc, hu.regs.mono (by decide)⟩ (by omega) mu (a30.trans a0) (by rw [hL, hR, mrg_nil_left, mrg_nil_left])
  · have x0 := (arr_cons.mp (by rw [hL] at aL; exact aL)).1
    have hl : L.length = L₁.length + 1 := by rw [hL]; rfl
    rw [if_pos (by omega)] at hu
    rcases hR : R with _ | ⟨y, R₁⟩
    · rw [← hL, ← hR]
      have st2 := symRun_msteps_sound (M := M_vm) 0 (fun _ _ _ _ => by omega) b_ns_s2 (ns_sub 25 1 (by decide)) u hu.pc trivial
      set v := b_ns_s2.res.toState u
      have hvpc : v.pc = nsP 33 := by
        simp only [v, Result.toState_pc, b_ns_s2.res, E.eval, CmpOp.eval, BitVec.ult, hu.keep .x7, hu.keep .x16, h7, h16,
          tn (x := q) (by omega), tn (x := q + 8 * R.length) (by omega), show ¬(q < q + 8 * R.length) by rw [hR]; simp,
          decide_false, Bool.not_false, ↓reduceIte]; decide
      have hv : StpM M_vm emuSignImage NAT_PC_sort 1 33 [] u v := ⟨st2, hvpc, SymState.regsPreserved rfl u _⟩
      exact goL x L₁ v 4 hL (hu.trans hv _) (by omega) (fun a => (SymState.memEq_of_nil rfl u _ a).trans (mu a))
        ((hv.keep .x29).trans (a29.trans x0)) (by rw [hL, hR, mrg_nil_right, mrg_nil_right])
    · rw [← hL, ← hR]
      have y0 := (arr_cons.mp (by rw [hR] at aR; exact aR)).1
      have hr : R.length = R₁.length + 1 := by rw [hR]; rfl
      obtain ⟨v, k, hk, hv, mv⟩ := ns_cmp hu.pc (ks.same mu) (nL x (by simp [hL])) (nR y (by simp [hR])) e8 eB hM.eM
        ((hu.keep .x7).trans h7) ((hu.keep .x16).trans h16) (by omega) (by omega) (a29.trans x0) (a30.trans y0)
      have mv' : ∀ a, v.getMem a = s.getMem a := fun a => (mv a).trans (mu a)
      have hmr := mrg_cons K x y L₁ R₁
      rw [← hL, ← hR] at hmr
      by_cases c : K x ≤ K y
      · rw [if_pos c] at hv hmr
        exact goL x L₁ v (3 + k) hL (hu.trans hv _) (by omega) mv' ((hv.keep .x29).trans (a29.trans x0)) hmr
      · rw [if_neg c] at hv hmr
        exact goR y R₁ v (3 + k) hR (hu.trans hv _) (by omega) mv' ((hv.keep .x30).trans (a30.trans y0)) hmr

private theorem ns_merge {eb n : Nat} {K : Nat → Nat} :
    ∀ (N : Nat) {s : MachineState} {p q r : Nat} {L R : List Nat}, L.length + R.length = N + 1 → s.pc = nsP 22 →
      StI s eb n K L R p q r → StIM M_vm eb n L R p q r →
      ∃ t k, k ≤ 16 * (N + 1) ∧ StpM M_vm emuSignImage NAT_PC_sort k 40 clS s t ∧
        t.getReg .x28 = BitVec.ofNat 64 (r + 8 * (N + 1)) ∧
        Arr t r (ptr eb (mrg K L R)) ∧ MemEqOutside [(r, r + 8 * (N + 1))] s t := by
  intro N
  induction N with
  | zero =>
    intro s p q r L R hN hpc h hM
    obtain ⟨t, k, m, L', R', p', q', hk, ht, hm, hl, hi, -, hw, ho⟩ := ns_step hpc h hM (by omega)
    rw [if_neg (by omega)] at ht
    have e := List.eq_nil_of_length_eq_zero (l := mrg K L' R') (by rw [mrg_length]; omega)
    refine ⟨t, k, by omega, ht, hi.r28, ?_, ho⟩
    rw [hm, e]; exact arr_cons.mpr ⟨hw, Arr.nil _ _⟩
  | succ N ih =>
    intro s p q r L R hN hpc h hM
    obtain ⟨t, k, m, L', R', p', q', hk, ht, hm, hl, hi, hiM, hw, ho⟩ := ns_step hpc h hM (by omega)
    have rb := h.rb
    rw [if_pos (by omega)] at ht
    obtain ⟨u, k', hk', hu, u28, ha, ho'⟩ := ih (by omega) ht.pc hi hiM
    refine ⟨u, k + k', by omega, ht.trans hu clS, by rw [u28]; congr 1; omega, ?_, fun a ha => ?_⟩
    · rw [hm]
      refine arr_cons.mpr ⟨?_, ha⟩
      rw [ho' _ (fun x hx => by rw [List.mem_singleton.mp hx, tn (by omega)]; dsimp only; omega)]; exact hw
    · have h0 := ha _ (List.mem_singleton.mpr rfl)
      dsimp only at h0
      rw [ho' a (fun x hx => by rw [List.mem_singleton.mp hx]; dsimp only; omega), ho a (fun x hx => by rw [List.mem_singleton.mp hx]; dsimp only; omega)]

private theorem ns_run {a c eb m w : Nat} {K : Nat → Nat} (g : Geo a c eb m) (gM : GeoM M_vm a c eb m)
    (hw : 0 < w) (hwm : w < m) : ∀ (C : Nat) {s : MachineState} {lo : Nat} {l : List Nat},
    l.length ≤ 2 * w * C → 0 < l.length → lo + l.length = m → s.pc = nsP 13 →
    s.getReg .x5 = BitVec.ofNat 64 (a + 8 * m) → s.getReg .x6 = BitVec.ofNat 64 (a + 8 * lo) →
    s.getReg .x14 = BitVec.ofNat 64 (8 * w) → s.getReg .x28 = BitVec.ofNat 64 (c + 8 * lo) →
    Arr s (a + 8 * lo) (ptr eb l) → (∀ x ∈ l, x < m) → Ks s eb m K → Runs K w l →
    ∃ t k l', k ≤ 16 * l.length + 11 * C ∧ StpM M_vm emuSignImage NAT_PC_sort k 42 clR s t ∧
      Arr t (c + 8 * lo) (ptr eb l') ∧ l'.Perm l ∧ Runs K (2 * w) l' ∧
      MemEqOutside [(c + 8 * lo, c + 8 * m)] s t := by
  intro C
  induction C with
  | zero => intro s lo l h1 h2; rw [Nat.mul_zero] at h1; omega
  | succ C ih =>
    intro s lo l h1 h2 h3 hpc r5 r6 r14 r28 hA hl hK hR
    obtain ⟨a8, c8, e8, ab, cb, eB, ac, ae, ce⟩ := g
    obtain ⟨s1, k1, hk1, t1, u6, u15, u7, u16, u28, u13, m1⟩ := ns_head hpc r5 r6 r14 r28 hwm (by omega) ab cb
    generalize hLd : l.take w = L at *
    generalize hRd : (l.drop w).take w = R' at *
    generalize hTd : l.drop (2 * w) = T at *
    have eL : L.length = min w l.length := by rw [← hLd, List.length_take]
    have eR : R'.length = min w (l.length - w) := by rw [← hRd, List.length_take, List.length_drop]
    have eT : T.length = l.length - 2 * w := by rw [← hTd, List.length_drop]
    have e0 : l = L ++ (R' ++ T) := by
      rw [← hLd, ← hRd, ← hTd, show 2 * w = w + w by omega, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
    have hA' := hA
    rw [e0, ptr, List.map_append, List.map_append, arr_append, arr_append] at hA'
    obtain ⟨aL, aR, aT⟩ := hA'
    simp only [List.length_map] at aR aT
    have st : StI s1 eb m K L R' (a + 8 * lo) (a + 8 * lo + 8 * L.length) (c + 8 * lo) :=
      ⟨u6, by rw [u15]; congr 1; omega, by rw [u7]; congr 1; omega, by rw [u16]; congr 1; omega, u28, by rw [u13]; congr 1; omega,
        aL.same m1, aR.same m1, fun x hx => hl x (by rw [e0]; simp [hx]), fun x hx => hl x (by rw [e0]; simp [hx]),
        hK.same m1, by omega, by omega, by omega, e8, by omega, by omega, by omega, eB, by omega, by omega, by omega⟩
    have stM : StIM M_vm eb m L R' (a + 8 * lo) (a + 8 * lo + 8 * L.length) (c + 8 * lo) :=
      ⟨fun z hz1 hz2 => gM.aM z (by omega) (by omega), fun z hz1 hz2 => gM.aM z (by omega) (by omega),
       fun z hz1 hz2 => gM.cM z (by omega) (by omega), gM.eM⟩
    obtain ⟨N, hN⟩ : ∃ N, L.length + R'.length = N + 1 := ⟨L.length + R'.length - 1, by omega⟩
    obtain ⟨s2, k2, hk2, t2, v28, a2, o2⟩ := ns_merge N hN t1.pc st stM
    have j2 := t1.trans t2 clR
    have st3 := symRun_msteps_sound (M := M_vm) 0 (fun _ _ _ _ => by omega) b_ns_e (ns_sub 40 2 (by decide)) s2 t2.pc trivial
    set s3 := b_ns_e.res.toState s2
    have h3r : RegsPreserved [.x6] s2 s3 := SymState.regsPreserved rfl s2 _
    have m3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil rfl s2 _
    have s2_16 := (t2.keep .x16).trans u16
    have s2_5 := (t2.keep .x5).trans ((t1.keep .x5).trans r5)
    have h3_6 : s3.getReg .x6 = BitVec.ofNat 64 (a + 8 * min (lo + 2 * w) m) := by
      simp only [s3, Result.toState_getReg, b_ns_e.res, RegFile.get, E.eval, s2_16]
    have h3pc : s3.pc = nsP (if 2 * w < l.length then 13 else 42) := by
      simp only [s3, Result.toState_pc, b_ns_e.res, E.eval, CmpOp.eval, BitVec.ult, s2_16, s2_5,
        tn (x := a + 8 * min (lo + 2 * w) m) (by omega), tn (x := a + 8 * m) (by omega)]
      by_cases hlt : 2 * w < l.length
      · rw [if_pos (decide_eq_true (by omega)), if_pos hlt]; decide
      · rw [if_neg (by simp only [decide_eq_true_eq]; omega), if_neg hlt]; decide
    have t3 : StpM M_vm emuSignImage NAT_PC_sort 2 (if 2 * w < l.length then 13 else 42) [.x6] s2 s3 := ⟨st3, h3pc, h3r⟩
    have j3 := j2.trans t3 clR
    have o3 : MemEqOutside [(c + 8 * lo, c + 8 * lo + 8 * (N + 1))] s s3 := fun x hx => by rw [m3, o2 x hx, m1]
    have hMs := mrg_srt hR.fst hR.snd
    rw [hLd, hRd] at hMs
    have hMl := mrg_length K L R'
    by_cases c3 : 2 * w < l.length
    · rw [if_pos c3] at t3 j3
      have hRT := hR.rest
      rw [hTd] at hRT
      have eN : N + 1 = 2 * w := by omega
      obtain ⟨t, k, l', hk, ht, al, pl, rl, ol⟩ := ih (s := s3) (lo := lo + 2 * w) (l := T)
        (by rw [eT]; rw [Nat.mul_succ] at h1; omega) (by omega) (by omega) t3.pc
        ((h3r .x5 (by decide)).trans s2_5) (by rw [h3_6]; congr 1; omega)
        ((j3.keep .x14).trans r14) (by rw [h3r .x28 (by decide), v28]; congr 1; omega)
        (by
          have := aT.out o3 (by simp only [List.length_map]; omega) (by simp only [List.length_map]; omega)
          rwa [show a + 8 * lo + 8 * L.length + 8 * R'.length = a + 8 * (lo + 2 * w) by omega] at this)
        (fun x hx => hl x (by rw [e0]; simp [hx])) (hK.out o3 eB (by omega)) hRT
      refine ⟨t, k1 + k2 + 2 + k, mrg K L R' ++ l', by omega, j3.trans ht clR, ?_, ?_, Runs.cons hMs rl (Or.inl (by omega)), fun x hx => ?_⟩
      · rw [ptr, List.map_append, arr_append]
        refine ⟨Arr.out (a2.same m3) ol (by simp only [List.length_map]; omega) (by simp only [List.length_map]; omega), ?_⟩
        rw [List.length_map, show c + 8 * lo + 8 * (mrg K L R').length = c + 8 * (lo + 2 * w) by omega]; exact al
      · rw [e0, ← List.append_assoc]; exact (mrg_perm K L R').append pl
      · rw [outMono ol (by omega) le_rfl x hx, outMono o3 le_rfl (by omega) x hx]
    · rw [if_neg c3] at j3
      have T0 : T = [] := List.eq_nil_of_length_eq_zero (by omega)
      refine ⟨s3, k1 + k2 + 2, mrg K L R', by omega, j3, a2.same m3, ?_, ?_, outMono o3 le_rfl (by omega)⟩
      · rw [e0, T0, List.append_nil]; exact mrg_perm K L R'
      · have := Runs.cons (w := 2 * w) (r := []) hMs (fun k => by simp [Srt]) (Or.inr ⟨by omega, rfl⟩)
        rwa [List.append_nil] at this

private theorem ns_pass {eb m : Nat} {K : Nat → Nat} :
    ∀ (p : Nat) {s : MachineState} {a c w R : Nat} {l : List Nat}, Geo a c eb m → GeoM M_vm a c eb m →
      0 < w → w < m → m ≤ w * 2 ^ p → m ≤ w * R → l.length = m →
      s.pc = nsP 10 → s.getReg .x14 = BitVec.ofNat 64 (8 * w) → s.getReg .x12 = BitVec.ofNat 64 (8 * m) →
      s.getReg .x10 = BitVec.ofNat 64 a → s.getReg .x11 = BitVec.ofNat 64 c →
      Arr s a (ptr eb l) → (∀ x ∈ l, x < m) → Ks s eb m K → Runs K w l →
      ∃ t k l' a', k ≤ p * (16 * m + 19) + 11 * R ∧ StpM M_vm emuSignImage NAT_PC_sort k 47 clP s t ∧
        (a' = a ∨ a' = c) ∧ t.getReg .x10 = BitVec.ofNat 64 a' ∧ Arr t a' (ptr eb l') ∧ l'.Perm l ∧ Srt K l' ∧
        Ks t eb m K ∧ MemEqOutside [(a, a + 8 * m), (c, c + 8 * m)] s t := by
  intro p
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  induction p with
  | zero => intro s a c w R l _ _ _ hwm hp; simp at hp; omega
  | succ p ih =>
    intro s a c w R l g gM hw hwm hp hR hl hpc r14 r12 r10 r11 hA hn hK hr
    have ab := g.ab; have cb := g.cb
    have st0 := symRun_msteps_sound (M := M_vm) 0 (fun _ _ _ _ => by omega) b_ns_out0 (ns_sub 10 3 (by decide)) s hpc trivial
    set u := b_ns_out0.res.toState s
    have hur : RegsPreserved [.x5, .x6, .x28] s u := SymState.regsPreserved rfl s _
    have mu : ∀ x, u.getMem x = s.getMem x := SymState.memEq_of_nil rfl s _
    have hupc : u.pc = nsP 13 := by simp [u, b_ns_out0.res, E.eval]; decide
    have hu : StpM M_vm emuSignImage NAT_PC_sort 3 13 [.x5, .x6, .x28] s u := ⟨st0, hupc, hur⟩
    have u5 : u.getReg .x5 = BitVec.ofNat 64 (a + 8 * m) := by
      simp only [u, Result.toState_getReg, b_ns_out0.res, RegFile.get, E.eval, BinOp.eval, r10, r12, ad8]
    have u6 : u.getReg .x6 = BitVec.ofNat 64 (a + 8 * 0) := by
      simp only [u, Result.toState_getReg, b_ns_out0.res, RegFile.get, E.eval, r10, Nat.mul_zero, Nat.add_zero]
    have u28 : u.getReg .x28 = BitVec.ofNat 64 (c + 8 * 0) := by
      simp only [u, Result.toState_getReg, b_ns_out0.res, RegFile.get, E.eval, r11, Nat.mul_zero, Nat.add_zero]
    have h1 : m ≤ 2 * w * ((R + 1) / 2) := by
      rcases Nat.even_or_odd' R with ⟨z, rfl | rfl⟩
      · rw [show (2 * z + 1) / 2 = z by omega]; nlinarith
      · rw [show (2 * z + 1 + 1) / 2 = z + 1 by omega]; nlinarith
    obtain ⟨v, k, l', hk, hv, av, pv, rv, ov⟩ := ns_run g gM hw hwm ((R + 1) / 2) (s := u) (lo := 0) (l := l)
      (by omega) (by omega) (by omega) hupc u5 u6 ((hur .x14 (by decide)).trans r14) u28
      (by simpa [Nat.mul_zero, Nat.add_zero] using hA.same mu) hn (hK.same mu) hr
    have j1 := hu.trans hv clP
    have v10 := (hv.keep .x10).trans ((hu.keep .x10).trans r10)
    have v11 := (hv.keep .x11).trans ((hu.keep .x11).trans r11)
    have v12 := (hv.keep .x12).trans ((hu.keep .x12).trans r12)
    have v14 := (hv.keep .x14).trans ((hu.keep .x14).trans r14)
    have stw := symRun_msteps_sound (M := M_vm) 0 (fun _ _ _ _ => by omega) b_ns_w (ns_sub 42 5 (by decide)) v hv.pc trivial
    set y := b_ns_w.res.toState v
    have hyr : RegsPreserved [.x5, .x10, .x11, .x14] v y := SymState.regsPreserved rfl v _
    have my : ∀ x, y.getMem x = v.getMem x := SymState.memEq_of_nil rfl v _
    have y10 : y.getReg .x10 = BitVec.ofNat 64 c := by simp only [y, Result.toState_getReg, b_ns_w.res, RegFile.get, E.eval, v11]
    have y11 : y.getReg .x11 = BitVec.ofNat 64 a := by simp only [y, Result.toState_getReg, b_ns_w.res, RegFile.get, E.eval, v10]
    have y12 : y.getReg .x12 = BitVec.ofNat 64 (8 * m) := (hyr .x12 (by decide)).trans v12
    have hshl : v.getReg .x14 <<< ((1#64 : Word).toNat % 64) = BitVec.ofNat 64 (8 * (2 * w)) := by
      rw [v14, show (1#64 : Word).toNat % 64 = 1 from rfl]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      omega
    have y14 : y.getReg .x14 = BitVec.ofNat 64 (8 * (2 * w)) := by
      simp only [y, Result.toState_getReg, b_ns_w.res, RegFile.get, E.eval, BinOp.eval]; exact hshl
    have oy : MemEqOutside [(c, c + 8 * m)] s y := fun x hx => by
      rw [my, ov x (by simpa [Nat.mul_zero, Nat.add_zero] using hx), mu]
    have av' : Arr y c (ptr eb l') := by simpa [Nat.mul_zero, Nat.add_zero] using av.same my
    have hKy : Ks y eb m K := hK.out oy g.eB g.ce.symm
    by_cases h2w : 2 * w < m
    · have hypc : y.pc = nsP 10 := by
        simp only [y, Result.toState_pc, b_ns_w.res, E.eval, BinOp.eval, CmpOp.eval, BitVec.ult, hshl, v12,
          bv_ofNat_toNat_of_lt (show 8 * (2 * w) < 2 ^ 64 by omega), bv_ofNat_toNat_of_lt (show 8 * m < 2 ^ 64 by omega),
          show 8 * (2 * w) < 8 * m by omega, decide_true, ↓reduceIte]; decide
      have hy : StpM M_vm emuSignImage NAT_PC_sort 5 10 [.x5, .x10, .x11, .x14] v y := ⟨stw, hypc, hyr⟩
      obtain ⟨z, k', l2, a', hk', hz, ha', z10, az, pz, sz, kz, oz⟩ := ih (s := y) (a := c) (c := a) (w := 2 * w)
        (R := (R + 1) / 2) (l := l') g.swap gM.swap (by omega) h2w
        (by rw [Nat.pow_succ] at hp; nlinarith) h1 (by rw [pv.length_eq, hl]) hypc y14 y12 y10 y11
        av' (fun x hx => hn x (pv.mem_iff.mp hx)) hKy rv
      refine ⟨z, 3 + k + 5 + k', l2, a', ?_, (j1.trans hy clP).trans hz clP, ha'.symm, z10, az, pz.trans pv, sz, kz, fun x hx => ?_⟩
      · rw [hl] at hk; rw [Nat.succ_mul]; omega
      · rw [oz x (fun r hr => hx r (by simp at hr ⊢; tauto)), oy x (fun r hr => hx r (by simp at hr ⊢; tauto))]
    · have hypc : y.pc = nsP 47 := by
        simp only [y, Result.toState_pc, b_ns_w.res, E.eval, BinOp.eval, CmpOp.eval, BitVec.ult, hshl, v12,
          bv_ofNat_toNat_of_lt (show 8 * (2 * w) < 2 ^ 64 by omega), bv_ofNat_toNat_of_lt (show 8 * m < 2 ^ 64 by omega),
          show ¬(8 * (2 * w) < 8 * m) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
      have hy : StpM M_vm emuSignImage NAT_PC_sort 5 47 [.x5, .x10, .x11, .x14] v y := ⟨stw, hypc, hyr⟩
      refine ⟨y, 3 + k + 5, l', c, ?_, j1.trans hy clP, Or.inr rfl, y10, av', pv, rv.srt (by rw [pv.length_eq, hl]; omega), hKy, fun x hx => ?_⟩
      · rw [hl] at hk; rw [Nat.succ_mul]; omega
      · exact oy x (fun r hr => hx r (by simp at hr ⊢; tauto))

open Classical in
private def MkB (eb m : Nat) (P : Nat → Prop) (s t : MachineState) : Prop :=
  ∀ w, t.getMem w = if ∃ j < m, P j ∧ w = BitVec.ofNat 64 (eb + 24 * j + 16)
    then StoreKind.b.merge (s.getMem w) 6 1#64 else s.getMem w

private theorem MkB.refl {eb m : Nat} {P : Nat → Prop} {s t : MachineState}
    (h : ∀ a, t.getMem a = s.getMem a) (hP : ∀ j, ¬ P j) : MkB eb m P s t := fun w => by
  rw [if_neg (fun ⟨j, _, hp, _⟩ => hP j hp), h]

open Classical in
private theorem MkB.trans {eb m : Nat} {P Q O : Nat → Prop} {s t u : MachineState}
    (h₁ : MkB eb m P s t) (h₂ : MkB eb m Q t u) (hO : ∀ j, O j ↔ P j ∨ Q j) : MkB eb m O s u := fun w => by
  rw [h₂ w, h₁ w]
  by_cases hq : ∃ j < m, Q j ∧ w = BitVec.ofNat 64 (eb + 24 * j + 16)
  · have hO' : ∃ j < m, O j ∧ w = BitVec.ofNat 64 (eb + 24 * j + 16) := by
      obtain ⟨j, hj, hqj, hw⟩ := hq; exact ⟨j, hj, (hO j).mpr (Or.inr hqj), hw⟩
    rw [if_pos hq, if_pos hO']
    by_cases hp : ∃ j < m, P j ∧ w = BitVec.ofNat 64 (eb + 24 * j + 16)
    · rw [if_pos hp, sb6_idem]
    · rw [if_neg hp]
  · rw [if_neg hq]
    by_cases hp : ∃ j < m, P j ∧ w = BitVec.ofNat 64 (eb + 24 * j + 16)
    · have hO' : ∃ j < m, O j ∧ w = BitVec.ofNat 64 (eb + 24 * j + 16) := by
        obtain ⟨j, hj, hpj, hw⟩ := hp; exact ⟨j, hj, (hO j).mpr (Or.inl hpj), hw⟩
      rw [if_pos hp, if_pos hO']
    · rw [if_neg hp, if_neg]
      rintro ⟨j, hj, ho, hw⟩
      rcases (hO j).mp ho with hpj | hqj
      · exact hp ⟨j, hj, hpj, hw⟩
      · exact hq ⟨j, hj, hqj, hw⟩

private theorem MkB.other {eb m x : Nat} {P : Nat → Prop} {s t : MachineState}
    (h : MkB eb m P s t) (hb : eb + 24 * m ≤ MEMORY_BYTES) (hx : x ≤ MEMORY_BYTES)
    (hne : ∀ j < m, x ≠ eb + 24 * j + 16) : t.getMem (BitVec.ofNat 64 x) = s.getMem (BitVec.ofNat 64 x) := by
  rw [h, if_neg]
  rintro ⟨j, hj, -, e⟩
  exact hne j hj (by have := congrArg BitVec.toNat e; rw [tn hx, tn (by omega)] at this; exact this)

open Classical in
private theorem MkB.last {eb m j : Nat} {P : Nat → Prop} {s t : MachineState}
    (h : MkB eb m P s t) (hb : eb + 24 * m ≤ MEMORY_BYTES) (hj : j < m) :
    t.getMem (BitVec.ofNat 64 (eb + 24 * j + 16)) =
      if P j then StoreKind.b.merge (s.getMem (BitVec.ofNat 64 (eb + 24 * j + 16))) 6 1#64
      else s.getMem (BitVec.ofNat 64 (eb + 24 * j + 16)) := by
  rw [h]
  by_cases hp : P j
  · rw [if_pos ⟨j, hj, hp, rfl⟩, if_pos hp]
  · rw [if_neg, if_neg hp]
    rintro ⟨i, hi, hpi, e⟩
    have := congrArg BitVec.toNat e
    rw [tn (by omega), tn (by omega)] at this
    have : i = j := by omega
    subst this; exact hp hpi

private theorem MkB.ks {eb m : Nat} {P : Nat → Prop} {K : Nat → Nat} {s t : MachineState}
    (h : MkB eb m P s t) (hb : eb + 24 * m ≤ MEMORY_BYTES) (hk : Ks s eb m K) : Ks t eb m K := fun j hj => by
  unfold keyAt
  rw [h.other hb (by omega) (fun i _ => by omega), h.other hb (by omega) (fun i _ => by omega)]
  exact hk j hj

private theorem MkB.arr {eb m a : Nat} {P : Nat → Prop} {l : List Nat} {s t : MachineState}
    (h : MkB eb m P s t) (hb : eb + 24 * m ≤ MEMORY_BYTES) (ha : a + 8 * l.length ≤ MEMORY_BYTES)
    (hd : a + 8 * l.length ≤ eb ∨ eb + 24 * m ≤ a) (hA : Arr s a (ptr eb l)) : Arr t a (ptr eb l) := fun i hi => by
  rw [List.length_map] at hi
  rw [h.other hb (by omega) (fun j hj => by omega)]
  exact hA i (by simpa using hi)

open Classical in
private theorem ns_twin {eb m : Nat} {K : Nat → Nat} (e8 : eb % 8 = 0) (eB : eb + 24 * m ≤ MEMORY_BYTES)
    (heM : ∀ z, eb ≤ z → z + 8 ≤ eb + 24 * m → M_vm z 8) :
    ∀ (l : List Nat) {s : MachineState} {x a : Nat},
      s.pc = nsP 50 → s.getReg .x10 = BitVec.ofNat 64 a → s.getReg .x12 = BitVec.ofNat 64 (a + 8 * l.length) →
      a % 8 = 0 → a + 8 * l.length + 8 ≤ MEMORY_BYTES →
      (∀ z, a ≤ z → z + 8 ≤ a + 8 * l.length + 8 → M_vm z 8) →
      (a + 8 * l.length + 8 ≤ eb ∨ eb + 24 * m ≤ a) → Arr s a (ptr eb (x :: l)) →
      (∀ j ∈ x :: l, j < m) → (x :: l).Nodup → Ks s eb m K →
      ∃ t k, k ≤ 14 * l.length + 1 ∧ MSteps M_vm emuSignImage s k k t ∧ t.pc = SG_PC_NAT_RET ∧
        RegsPreserved clT s t ∧
        t.getReg .x17 = (if ∃ j, tw K (x :: l) j then 1#64 else s.getReg .x17) ∧ MkB eb m (tw K (x :: l)) s t := by
  intro l
  induction l with
  | nil =>
    intro s x a hpc r10 r12 _ _ _ _ _ _ _ _
    have st1 := symRun_msteps_sound (M := M_vm) 0 (fun _ _ _ _ => by omega) b_ns_t1 (ns_sub 50 1 (by decide)) s hpc trivial
    set t := b_ns_t1.res.toState s
    have htr : RegsPreserved [] s t := SymState.regsPreserved rfl s _
    have htm : ∀ a, t.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
    have htpc : t.pc = SG_PC_NAT_RET := by
      simp only [t, Result.toState_pc, b_ns_t1.res, E.eval, CmpOp.eval, BitVec.ult, r10, r12,
        List.length_nil, Nat.mul_zero, Nat.add_zero, lt_self_iff_false, decide_false, Bool.not_false, ↓reduceIte]; decide
    exact ⟨t, 1, by simp, st1, htpc, htr.mono (by decide),
      by rw [if_neg (by simp [tw]), htr .x17 (by simp)], MkB.refl htm (fun j => by simp [tw])⟩
  | cons y l ih =>
    intro s x a hpc r10 r12 a8 ab haM hdisj hA hn hd hK
    have hl : (y :: l).length = l.length + 1 := rfl
    rw [hl] at r12 ab haM hdisj
    have st1 := symRun_msteps_sound (M := M_vm) 0 (fun _ _ _ _ => by omega) b_ns_t1 (ns_sub 50 1 (by decide)) s hpc trivial
    set t := b_ns_t1.res.toState s
    have htr : RegsPreserved [] s t := SymState.regsPreserved rfl s _
    have mt : ∀ a, t.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
    have htpc : t.pc = nsP 51 := by
      simp only [t, Result.toState_pc, b_ns_t1.res, E.eval, CmpOp.eval, BitVec.ult, r10, r12,
        tn (x := a) (by omega), tn (x := a + 8 * (l.length + 1)) (by omega), show a < a + 8 * (l.length + 1) by omega,
        decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; decide
    have ht : StpM M_vm emuSignImage NAT_PC_sort 1 51 [] s t := ⟨st1, htpc, htr⟩
    obtain ⟨x0, hA1⟩ := arr_cons.mp hA
    obtain ⟨y0, -⟩ := arr_cons.mp hA1
    dsimp only at x0 y0
    have hx : x < m := hn x (by simp); have hy : y < m := hn y (by simp)
    have hxy : x ≠ y := fun e => (List.nodup_cons.mp hd).1 (by simp [e])
    have t10 := (ht.keep .x10).trans r10
    have st2 := symRun_msteps_sound (M := M_vm) 0 (fun _ _ _ _ => by omega) b_ns_t2 (ns_sub 51 6 (by decide)) t htpc (by
      simp only [Result.obligsM, b_ns_t2.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero, t10, ad8, mt, x0, y0]
      exact ⟨okM (by omega) (by omega) (heM _ (by omega) (by omega)), okM (by omega) (by omega) (heM _ (by omega) (by omega)),
        okM (by omega) (by omega) (haM _ (by omega) (by omega)), okM a8 (by omega) (haM _ (by omega) (by omega))⟩)
    set u := b_ns_t2.res.toState t
    have hur : RegsPreserved [.x5, .x6, .x10, .x29, .x30] t u := SymState.regsPreserved rfl t _
    have mu : ∀ a, u.getMem a = t.getMem a := SymState.memEq_of_nil rfl t _
    have mu' : ∀ a, u.getMem a = s.getMem a := fun a => (mu a).trans (mt a)
    have u10 : u.getReg .x10 = BitVec.ofNat 64 (a + 8) := by
      simp only [u, Result.toState_getReg, b_ns_t2.res, RegFile.get, E.eval, BinOp.eval, t10, ad8]
    have u29 : u.getReg .x29 = BitVec.ofNat 64 (eb + 24 * x) := by
      simp only [u, Result.toState_getReg, b_ns_t2.res, RegFile.get, E.eval, t10, mt, x0]
    have u30 : u.getReg .x30 = BitVec.ofNat 64 (eb + 24 * y) := by
      simp only [u, Result.toState_getReg, b_ns_t2.res, RegFile.get, E.eval, BinOp.eval, t10, ad8, mt, y0]
    have kx := hK x hx; have ky := hK y hy; unfold keyAt at kx ky
    have bx := (s.getMem (BitVec.ofNat 64 (eb + 24 * x + 8))).isLt
    have bY := (s.getMem (BitVec.ofNat 64 (eb + 24 * y + 8))).isLt
    have goN : ∀ v k, StpM M_vm emuSignImage NAT_PC_sort k 50 clT s v → k ≤ 10 → K x ≠ K y →
        v.getReg .x10 = BitVec.ofNat 64 (a + 8) → v.getReg .x17 = s.getReg .x17 → (∀ a, v.getMem a = s.getMem a) →
        ∃ t k, k ≤ 14 * (y :: l).length + 1 ∧ MSteps M_vm emuSignImage s k k t ∧ t.pc = SG_PC_NAT_RET ∧
          RegsPreserved clT s t ∧
          t.getReg .x17 = (if ∃ j, tw K (x :: y :: l) j then 1#64 else s.getReg .x17) ∧ MkB eb m (tw K (x :: y :: l)) s t := by
      intro v k hv hk hne v10 v17 mv
      obtain ⟨z, k', hk', hz_run, hz_pc, hz_regs, z17, mz⟩ := ih (s := v) (x := y) (a := a + 8) hv.pc v10
        (by rw [hv.keep .x12, r12]; congr 1; omega) (by omega) (by omega)
        (fun z h1 h2 => haM z (by omega) (by omega)) (by omega)
        (hA1.same mv) (fun j hj => hn j (List.mem_cons_of_mem _ hj)) (List.nodup_cons.mp hd).2 (hK.same mv)
      have e : ∀ j, tw K (x :: y :: l) j ↔ tw K (y :: l) j := fun j => by simp [tw, hne]
      refine ⟨z, k + k', by omega, hv.run.trans hz_run, hz_pc, hv.regs.trans hz_regs (fun _ h => h) (fun _ h => h), ?_,
        (MkB.refl (P := fun _ => False) mv (fun _ => id)).trans mz (fun j => by rw [e]; simp)⟩
      rw [z17, v17]; simp only [e]
    by_cases c1 : s.getMem (BitVec.ofNat 64 (eb + 24 * x)) = s.getMem (BitVec.ofNat 64 (eb + 24 * y))
    · have hupc : u.pc = nsP 57 := by
        simp only [u, Result.toState_pc, b_ns_t2.res, E.eval, BinOp.eval, CmpOp.eval, t10, ad8, mt, x0, y0, c1,
          bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have hu : StpM M_vm emuSignImage NAT_PC_sort 6 57 [.x5, .x6, .x10, .x29, .x30] t u := ⟨st2, hupc, hur⟩
      have j1 := ht.trans hu clT
      have st3 := symRun_msteps_sound (M := M_vm) 0 (fun _ _ _ _ => by omega) b_ns_t3 (ns_sub 57 3 (by decide)) u hupc (by
        simp only [Result.obligsM, b_ns_t3.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval, u29, u30, ad8]
        exact ⟨okM (by omega) (by omega) (heM _ (by omega) (by omega)), okM (by omega) (by omega) (heM _ (by omega) (by omega))⟩)
      set v := b_ns_t3.res.toState u
      have hvr : RegsPreserved [.x5, .x6] u v := SymState.regsPreserved rfl u _
      have mv : ∀ a, v.getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
      have mv' : ∀ a, v.getMem a = s.getMem a := fun a => (mv a).trans (mu' a)
      have v10 := (hvr .x10 (by decide)).trans u10
      have v17 : v.getReg .x17 = s.getReg .x17 := by rw [hvr .x17 (by decide), hur .x17 (by decide), htr .x17 (by simp)]
      by_cases c2 : s.getMem (BitVec.ofNat 64 (eb + 24 * x + 8)) = s.getMem (BitVec.ofNat 64 (eb + 24 * y + 8))
      · have hvpc : v.pc = nsP 60 := by
          simp only [v, Result.toState_pc, b_ns_t3.res, E.eval, BinOp.eval, CmpOp.eval, u29, u30, ad8, mu', c2,
            bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        have hv : StpM M_vm emuSignImage NAT_PC_sort 3 60 [.x5, .x6] u v := ⟨st3, hvpc, hvr⟩
        have j2 := j1.trans hv clT
        have hk : K x = K y := by rw [← kx, ← ky, c1, c2]
        have v29 := (hvr .x29 (by decide)).trans u29
        have v30 := (hvr .x30 (by decide)).trans u30
        have st4 := symRun_msteps_sound (M := M_vm) 0 (fun _ _ _ _ => by omega) b_ns_t4 (ns_sub 60 4 (by decide)) v hvpc (by
          simp only [Result.obligsM, b_ns_t4.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval, v29, v30, ad8]
          refine ⟨ne' (by omega) (by omega) (by omega), ?_, ?_, ?_, ?_⟩
          · rw [tn (x := eb + 24 * y) (by omega)]; omega
          · exact ns_okM_b (by omega) (ns_mvm_b_of_d (heM (eb + 24 * y + 16) (by omega) (by omega)))
          · rw [tn (x := eb + 24 * x) (by omega)]; omega
          · exact ns_okM_b (by omega) (ns_mvm_b_of_d (heM (eb + 24 * x + 16) (by omega) (by omega))))
        set w := b_ns_t4.res.toState v
        have hwr : RegsPreserved [.x17] v w := SymState.regsPreserved rfl v _
        have hwpc : w.pc = nsP 50 := by simp [w, b_ns_t4.res, E.eval]; decide
        have hw : StpM M_vm emuSignImage NAT_PC_sort 4 50 [.x17] v w := ⟨st4, hwpc, hwr⟩
        have w17 : w.getReg .x17 = 1#64 := by simp [w, b_ns_t4.res, RegFile.get, E.eval]
        have j3 := j2.trans hw clT
        have mk1 : MkB eb m (fun j => j = x ∨ j = y) s w := fun q => by
          simp only [w, Result.toState_getMem, b_ns_t4.res, memEval, Addr.eval, E.eval, BinOp.eval, v29, v30, ad8, mv']
          by_cases q1 : q = BitVec.ofNat 64 (eb + 24 * y + 16)
          · rw [if_pos q1, if_pos (show ∃ j < m, (j = x ∨ j = y) ∧ q = BitVec.ofNat 64 (eb + 24 * j + 16) from ⟨y, hy, Or.inr rfl, q1⟩), q1]
          · by_cases q2 : q = BitVec.ofNat 64 (eb + 24 * x + 16)
            · rw [if_neg q1, if_pos q2, if_pos (show ∃ j < m, (j = x ∨ j = y) ∧ q = BitVec.ofNat 64 (eb + 24 * j + 16) from ⟨x, hx, Or.inl rfl, q2⟩), q2]
            · rw [if_neg q1, if_neg q2, if_neg]
              rintro ⟨j, -, rfl | rfl, e⟩
              · exact q2 e
              · exact q1 e
        obtain ⟨z, k', hk', hz_run, hz_pc, hz_regs, z17, mz⟩ := ih (s := w) (x := y) (a := a + 8) hwpc
          ((hwr .x10 (by decide)).trans v10) (by rw [j3.keep .x12, r12]; congr 1; omega) (by omega) (by omega)
          (fun z h1 h2 => haM z (by omega) (by omega)) (by omega)
          (mk1.arr eB (by omega) (by omega) hA1)
          (fun j hj => hn j (List.mem_cons_of_mem _ hj)) (List.nodup_cons.mp hd).2 (mk1.ks eB hK)
        refine ⟨z, 1 + 6 + 3 + 4 + k', by omega, j3.run.trans hz_run, hz_pc,
          j3.regs.trans hz_regs (fun _ h => h) (fun _ h => h), ?_, mk1.trans mz (fun j => by simp [tw, hk])⟩
        rw [z17, w17, ite_self, if_pos ⟨x, Or.inl ⟨hk, Or.inl rfl⟩⟩]
      · have hvpc : v.pc = nsP 50 := by
          simp only [v, Result.toState_pc, b_ns_t3.res, E.eval, BinOp.eval, CmpOp.eval, u29, u30, ad8, mu',
            bne_iff_ne, ne_eq, c2, not_false_eq_true, ↓reduceIte]
        have hv : StpM M_vm emuSignImage NAT_PC_sort 3 50 [.x5, .x6] u v := ⟨st3, hvpc, hvr⟩
        have c2' : (s.getMem (BitVec.ofNat 64 (eb + 24 * x + 8))).toNat ≠ (s.getMem (BitVec.ofNat 64 (eb + 24 * y + 8))).toNat :=
          fun e => c2 (BitVec.eq_of_toNat_eq e)
        have c1' := congrArg BitVec.toNat c1
        exact goN v _ (j1.trans hv clT) (by omega) (by omega) v10 v17 mv'
    · have hupc : u.pc = nsP 50 := by
        simp only [u, Result.toState_pc, b_ns_t2.res, E.eval, BinOp.eval, CmpOp.eval, t10, ad8, mt, x0, y0,
          bne_iff_ne, ne_eq, c1, not_false_eq_true, ↓reduceIte]
      have hu : StpM M_vm emuSignImage NAT_PC_sort 6 50 [.x5, .x6, .x10, .x29, .x30] t u := ⟨st2, hupc, hur⟩
      have c1' : (s.getMem (BitVec.ofNat 64 (eb + 24 * x))).toNat ≠ (s.getMem (BitVec.ofNat 64 (eb + 24 * y))).toNat :=
        fun e => c1 (BitVec.eq_of_toNat_eq e)
      exact goN u _ (ht.trans hu clT) (by omega) (by omega) u10 (by rw [hur .x17 (by decide), htr .x17 (by simp)]) mu'

open Classical in
private theorem nat_sort_body {s : MachineState} {a c eb m : Nat} (g : Geo a c eb m) (gM : GeoM M_vm a c eb m)
    (hm : 1 < m) (hpc : s.pc = nsP 4) (r12 : s.getReg .x12 = BitVec.ofNat 64 (8 * m))
    (r14 : s.getReg .x14 = BitVec.ofNat 64 8)
    (r10 : s.getReg .x10 = BitVec.ofNat 64 a) (r11 : s.getReg .x11 = BitVec.ofNat 64 c)
    (r13 : s.getReg .x13 = BitVec.ofNat 64 eb) :
    ∃ t k, k ≤ Nat.clog 2 m * (16 * m + 21) + 32 * m ∧ MSteps M_vm emuSignImage s k k t ∧
      t.pc = SG_PC_NAT_RET ∧
      t.getReg .x17 = (if ∃ j < m, Dup (keyAt s eb) m j then 1#64 else 0#64) ∧
      (∀ j < m, t.getMem (BitVec.ofNat 64 (eb + 24 * j)) = s.getMem (BitVec.ofNat 64 (eb + 24 * j)) ∧
        t.getMem (BitVec.ofNat 64 (eb + 24 * j + 8)) = s.getMem (BitVec.ofNat 64 (eb + 24 * j + 8)) ∧
        t.getMem (BitVec.ofNat 64 (eb + 24 * j + 16)) =
          if Dup (keyAt s eb) m j then StoreKind.b.merge (s.getMem (BitVec.ofNat 64 (eb + 24 * j + 16))) 6 1#64
          else s.getMem (BitVec.ofNat 64 (eb + 24 * j + 16))) ∧
      RegsPreserved leafClob s t ∧
      MemEqOutside [(a, a + 8 * m), (c, c + 8 * m), (eb, eb + 24 * m)] s t := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have ab := g.ab; have cb := g.cb; have eB := g.eB
  have st2 := symRun_msteps_sound (M := M_vm) 0 (fun _ _ _ _ => by omega) b_ns_init0 (ns_sub 4 2 (by decide)) s hpc trivial
  set s2 := b_ns_init0.res.toState s
  have h2r : RegsPreserved [.x5, .x6] s s2 := SymState.regsPreserved rfl s _
  have m2 : ∀ a, s2.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have h2pc : s2.pc = nsP 6 := by simp [s2, b_ns_init0.res, E.eval]; decide
  have h2 : StpM M_vm emuSignImage NAT_PC_sort 2 6 [.x5, .x6] s s2 := ⟨st2, h2pc, h2r⟩
  obtain ⟨N, hN⟩ : ∃ N, m = N + 1 := ⟨m - 1, by omega⟩
  obtain ⟨s3, h3, a3, o3⟩ := ns_fill g.a8 ab gM.aM N (s := s2) (i := 0) (by omega) h2pc
    (by simp only [s2, Result.toState_getReg, b_ns_init0.res, RegFile.get, E.eval, r10, Nat.mul_zero, Nat.add_zero])
    (by simp only [s2, Result.toState_getReg, b_ns_init0.res, RegFile.get, E.eval, BinOp.eval, r10, r12, ad8])
    (by rw [h2r .x13 (by decide), r13]; rfl)
  have j3 := h2.trans h3 (.x12 :: clP)
  have o3' : MemEqOutside [(a, a + 8 * m)] s s3 := fun w hw => by
    rw [o3 w (by simpa [Nat.mul_zero, Nat.add_zero] using hw), m2]
  have K0 : Ks s eb m (keyAt s eb) := fun _ _ => rfl
  rw [← hN, ← List.range_eq_range'] at a3
  have a3' : Arr s3 a (ptr eb (List.range m)) := by simpa [Nat.mul_zero, Nat.add_zero] using a3
  obtain ⟨s5, k5, l, a', hk5, h5, ha', f10, a5, p5, t5, K5, o5⟩ := ns_pass (Nat.clog 2 m) (s := s3) (w := 1) (R := m)
    (l := List.range m) g gM (by omega) hm
    (by rw [Nat.one_mul]; exact Nat.le_pow_clog (by omega) m) (by omega) List.length_range h3.pc
    ((h3.keep .x14).trans ((h2.keep .x14).trans r14)) ((h3.keep .x12).trans ((h2.keep .x12).trans r12))
    ((h3.keep .x10).trans ((h2.keep .x10).trans r10)) ((h3.keep .x11).trans ((h2.keep .x11).trans r11))
    a3' (fun x hx => List.mem_range.mp hx) (K0.out o3' eB g.ae.symm) (runs_one _ _)
  have st6 := symRun_msteps_sound (M := M_vm) 0 (fun _ _ _ _ => by omega) b_ns_t0 (ns_sub 47 3 (by decide)) s5 h5.pc trivial
  set s6 := b_ns_t0.res.toState s5
  have h6r : RegsPreserved [.x12, .x17] s5 s6 := SymState.regsPreserved rfl s5 _
  have m6 : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil rfl s5 _
  have h6pc : s6.pc = nsP 50 := by simp [s6, b_ns_t0.res, E.eval]; decide
  have h6 : StpM M_vm emuSignImage NAT_PC_sort 3 50 [.x12, .x17] s5 s6 := ⟨st6, h6pc, h6r⟩
  have g17 : s6.getReg .x17 = 0#64 := by simp [s6, b_ns_t0.res, RegFile.get, E.eval]
  have hl : l.length = m := by rw [p5.length_eq, List.length_range]
  obtain ⟨x, l, rfl⟩ : ∃ x l', l = x :: l' := by
    cases l with
    | nil => simp at hl; omega
    | cons x l => exact ⟨x, l, rfl⟩
  rw [List.length_cons] at hl
  have ga : a' % 8 = 0 ∧ a' + 8 * m + 8 ≤ MEMORY_BYTES ∧ (a' + 8 * m ≤ eb ∨ eb + 24 * m ≤ a') ∧
      (∀ z, a' ≤ z → z + 8 ≤ a' + 8 * m + 8 → M_vm z 8) := by
    rcases ha' with rfl | rfl
    · exact ⟨g.a8, ab, g.ae, gM.aM⟩
    · exact ⟨g.c8, cb, g.ce, gM.cM⟩
  have g12 : s6.getReg .x12 = BitVec.ofNat 64 (a' + 8 * l.length) := by
    have s5_12 := (h5.keep .x12).trans ((h3.keep .x12).trans ((h2.keep .x12).trans r12))
    simp only [s6, Result.toState_getReg, b_ns_t0.res, RegFile.get, E.eval, BinOp.eval, f10, s5_12, ad8]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]; omega
  obtain ⟨s7, k7, hk7, h7_run, h7_pc, h7_regs, g7, mk7⟩ := ns_twin g.e8 eB gM.eM l (s := s6) (x := x) (a := a')
    h6pc ((h6r .x10 (by decide)).trans f10) g12 ga.1 (by omega)
    (fun z h1 h2 => ga.2.2.2 z h1 (by omega)) (by omega) (a5.same m6)
    (fun j hj => List.mem_range.mp (p5.mem_iff.mp hj)) (p5.nodup_iff.mpr List.nodup_range) (K5.same m6)
  have tw' := tw_iff_dup p5 t5
  have o6 : MemEqOutside [(a, a + 8 * m), (c, c + 8 * m)] s s6 := fun w hw => by
    rw [m6, o5 w hw, o3' w (fun r hr => hw r (by simp at hr ⊢; tauto))]
  have hE : ∀ y, eb ≤ y → y < eb + 24 * m → s6.getMem (BitVec.ofNat 64 y) = s.getMem (BitVec.ofNat 64 y) := fun y h1 h2 =>
    o6 _ (fun r hr => by
      have ae := g.ae; have ce := g.ce
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rw [tn (by omega)]
      rcases hr with rfl | rfl <;> dsimp only <;> omega)
  have j6 := (j3.trans h5 (.x12 :: clP)).trans h6 (.x12 :: clP)
  have j7_regs : RegsPreserved (.x12 :: clP) s s7 := j6.regs.trans h7_regs (fun _ h => h) (by decide)
  have hclog : Nat.clog 2 m * (16 * m + 19) ≤ Nat.clog 2 m * (16 * m + 21) := Nat.mul_le_mul_left _ (by omega)
  refine ⟨s7, ((2 + 4 * (N + 1)) + k5 + 3) + k7, by omega, j6.run.trans h7_run, h7_pc, ?_, fun j hj => ⟨?_, ?_, ?_⟩,
    fun r hr => j7_regs r (fun h => hr (subL r h)), fun w hw => ?_⟩
  · rw [g7, g17]; simp only [tw']
  · rw [mk7.other eB (by omega) (fun i hi => by omega), hE _ (by omega) (by omega)]
  · rw [mk7.other eB (by omega) (by omega), hE _ (by omega) (by omega)]
  · rw [mk7.last eB hj, hE (eb + 24 * j + 16) (by omega) (by omega)]; simp only [tw', hj, true_and]
  · rw [mk7 w, if_neg, o6 w (fun r hr => hw r (by simp at hr ⊢; tauto))]
    rintro ⟨j, hj, -, rfl⟩
    have := hw (eb, eb + 24 * m) (by simp)
    rw [tn (by omega)] at this; dsimp only at this; omega

private theorem geoM_disj_vm {lo hi : Nat} (hlo8 : lo % 8 = 0) (hhi8 : hi % 8 = 0)
    (hM : ∀ z, lo ≤ z → z + 8 ≤ hi → M_vm z 8)
    {x : Word} (hns : ¬SafeWord x) : x.toNat < lo ∨ hi ≤ x.toNat := by
  by_contra h
  push_neg at h
  unfold SafeWord at hns
  have hvm_lo : VM_LO = 0xfd0000 := rfl
  have hvm_hi : VM_HI = 0xfe0000 := rfl
  set z := (x.toNat / 8) * 8
  have hz1 : lo ≤ z := by omega
  have hz2 : z + 8 ≤ hi := by omega
  have hvm := hM z hz1 hz2
  unfold M_vm at hvm
  omega

/-- Native `CODE_sort` (`NAT_CODE_sort` 64w at `NAT_PC_sort`, guest `ad SG_PC_ms_search 501`, `idx = 723`)
    for any register bank `rb ∈ {SG_VM_REGS, SG_CB_REGS}`. -/
theorem hyb_sort_at {rb : Word} (hrb : validRegBase rb) (g : MachineState) {a c eb m : Nat}
    (geo : Geo a c eb m) (gM : GeoM M_vm a c eb m)
    (hpc : g.pc = ad (ad SG_PC_ms_search 495) 6)
    (r25 : g.getReg .x25 = BitVec.ofNat 64 m)
    (r10 : g.getReg .x10 = BitVec.ofNat 64 a)
    (r11 : g.getReg .x11 = BitVec.ofNat 64 c)
    (r13 : g.getReg .x13 = BitVec.ofNat 64 eb)
    (r17 : g.getReg .x17 = 0#64) :
    HybRunAt rb g (pure ()) (42 + (sCStd m + 6) + 18) (fun t _ cst =>
      cst.steps ≤ sCStd m + 48 ∧ cst.cycles ≤ sCStd m + 48 ∧ cst.blocks = 0 ∧ cst.calls = 0 ∧
      t.getReg .x17 = (if ∃ j < m, Dup (keyAt g eb) m j then 1#64 else 0#64) ∧
      (∀ j < m, t.getMem (BitVec.ofNat 64 (eb + 24 * j)) = g.getMem (BitVec.ofNat 64 (eb + 24 * j)) ∧
        t.getMem (BitVec.ofNat 64 (eb + 24 * j + 8)) = g.getMem (BitVec.ofNat 64 (eb + 24 * j + 8)) ∧
        t.getMem (BitVec.ofNat 64 (eb + 24 * j + 16)) =
          if Dup (keyAt g eb) m j then StoreKind.b.merge (g.getMem (BitVec.ofNat 64 (eb + 24 * j + 16))) 6 1#64
          else g.getMem (BitVec.ofNat 64 (eb + 24 * j + 16))) ∧
      Ret g t leafClob [(a, a + 8 * m), (c, c + 8 * m), (eb, eb + 24 * m)]) := by
  classical
  have hMem : MEMORY_BYTES = 2 ^ 24 := rfl
  refine HybRunAt.of_nat_steps hrb (idx := 723) (npc := NAT_PC_sort) (k := sCStd m + 6) (cyc := sCStd m + 6)
    (by rw [hpc]; decide) (by decide) rfl (by decide) ?_
  intro h0 h_nat hm0 hnpc hx1 hs0 hs1 _ hs4 hregs _ hmem
  have hc_pre : CodeAt emuSignImage NAT_PC_sort (nsC 0 4) := by
    have h := ns_sub 0 4 (by decide)
    simpa [nsP, ad, Nat.mul_zero, BitVec.add_zero] using h
  have hav_rb : accessValid (h_nat.getReg .x9 + 216#64) 8 = true := by
    rw [hs1]; rcases hrb with rfl | rfl <;> decide
  have st1 := symRun_sound b_nat_sort_pre hc_pre h_nat hnpc (by
    simp only [Result.obligs, b_nat_sort_pre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact hav_rb)
  set h1 := b_nat_sort_pre.res.toState h_nat with hh1
  have hslot : h_nat.getMem (h_nat.getReg .x9 + 216#64) = BitVec.ofNat 64 m := by
    have hslot0 : h_nat.getMem (h_nat.getReg .x9 + 216#64) = g.getReg .x25 := by
      rw [hs1, hmem]; simpa [sgSlot] using hm0.regsH .x25
    exact hslot0.trans r25
  have h1_x12 : h1.getReg .x12 = BitVec.ofNat 64 (8 * m) := by
    have hraw : h1.getReg .x12 = BitVec.ofNat 64 m <<< 3 := by
      simp only [hh1, Result.toState_getReg, b_nat_sort_pre.res, RegFile.get, E.eval, BinOp.eval, hslot]; rfl
    rw [hraw]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    have := geo.eB; omega
  have h1_x14 : h1.getReg .x14 = BitVec.ofNat 64 8 := by
    simp only [hh1, Result.toState_getReg, b_nat_sort_pre.res, RegFile.get, E.eval]
  have h1_regs : RegsPreserved [.x12, .x14] h_nat h1 := SymState.regsPreserved rfl h_nat _
  have h1_mem : ∀ x, h1.getMem x = h_nat.getMem x := SymState.memEq_of_nil rfl h_nat _
  have h8m_lt : (BitVec.ofNat 64 m <<< ((3#64 : Word).toNat % 64)).toNat = 8 * m := by
    rw [show ((3#64 : Word).toNat % 64) = 3 from rfl, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    have := geo.eB; omega
  by_cases hm : m ≤ 1
  · have h1_pc : h1.pc = SG_PC_NAT_RET := by
      simp only [hh1, Result.toState_pc, b_nat_sort_pre.res, E.eval, BinOp.eval, CmpOp.eval, BitVec.ult, hslot,
        h8m_lt, show (8#64 : Word).toNat = 8 from rfl, show ¬(8 < 8 * m) by omega,
        decide_false, Bool.not_false, ↓reduceIte]
      decide
    have hndup : ∀ j < m, ¬Dup (keyAt g eb) m j := fun j hj ⟨i, hi, hne, _⟩ => by omega
    have hr8 : h1.getReg .x8 = 0xfce000#64 := (h1_regs .x8 (by decide)).trans hs0
    have hr9 : h1.getReg .x9 = rb := (h1_regs .x9 (by decide)).trans hs1
    have hr20 : h1.getReg .x20 = SG_PC_S4_BASE := (h1_regs .x20 (by decide)).trans hs4
    have hkp : ∀ r ∈ cbHostKeep, h1.getReg r = h_nat.getReg r := fun r hr =>
      h1_regs r (by revert r hr; decide)
    have hst1 : Steps emuSignImage h_nat 4 4 h1 := st1
    refine ⟨h1, 4, 4, by unfold sCStd; omega, by unfold sCStd; omega,
      hst1, h1_pc, hr8, hr9, hr20, hkp, fun x _ => h1_mem x, fun ke hke => ?_⟩
    refine ⟨by dsimp only; unfold sCStd; omega, by dsimp only; unfold sCStd; omega, rfl, rfl, ?_, ?_, ?_⟩
    · rw [natPostGuest_getReg_clob (by decide), h1_regs .x17 (by decide), hregs .x17 (by decide), r17,
        if_neg (fun ⟨j, hj, hd⟩ => hndup j hj hd)]
    · intro j hj
      have hs0' : SafeWord (BitVec.ofNat 64 (eb + 24 * j)) := by
        have hvm := gM.eM (eb + 24 * j) (by omega) (by omega)
        unfold M_vm at hvm; unfold SafeWord; rw [tn (by have := geo.eB; omega)]; omega
      have hs8' : SafeWord (BitVec.ofNat 64 (eb + 24 * j + 8)) := by
        have hvm := gM.eM (eb + 24 * j + 8) (by omega) (by omega)
        unfold M_vm at hvm; unfold SafeWord; rw [tn (by have := geo.eB; omega)]; omega
      have hs16' : SafeWord (BitVec.ofNat 64 (eb + 24 * j + 16)) := by
        have hvm := gM.eM (eb + 24 * j + 16) (by omega) (by omega)
        unfold M_vm at hvm; unfold SafeWord; rw [tn (by have := geo.eB; omega)]; omega
      rw [if_neg (hndup j hj)]
      exact ⟨by rw [natPostGuest_getMem_safe hs0', h1_mem, hmem, hm0.memH _ hs0'],
             by rw [natPostGuest_getMem_safe hs8', h1_mem, hmem, hm0.memH _ hs8'],
             by rw [natPostGuest_getMem_safe hs16', h1_mem, hmem, hm0.memH _ hs16']⟩
    · exact ⟨natPostGuest_pc g h1,
        fun r hr => natPostGuest_getReg_keep (fun h => hr (by revert h; cases r <;> decide)),
        fun x _ => by
          by_cases hsx : SafeWord x
          · rw [natPostGuest_getMem_safe hsx, h1_mem x, hmem x, hm0.memH x hsx]
          · exact natPostGuest_getMem_unsafe hsx⟩
  have h1_pc : h1.pc = nsP 4 := by
    simp only [hh1, Result.toState_pc, b_nat_sort_pre.res, E.eval, BinOp.eval, CmpOp.eval, BitVec.ult, hslot,
      h8m_lt, show (8#64 : Word).toNat = 8 from rfl, show 8 < 8 * m by omega,
      decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    decide
  obtain ⟨h_ret, k', hk', st2, hret_pc, h2_x17, h2_e, h2_regs, h2_mem⟩ :=
    nat_sort_body geo gM (by omega) h1_pc h1_x12 h1_x14
      ((h1_regs .x10 (by decide)).trans ((hregs .x10 (by decide)).trans r10))
      ((h1_regs .x11 (by decide)).trans ((hregs .x11 (by decide)).trans r11))
      ((h1_regs .x13 (by decide)).trans ((hregs .x13 (by decide)).trans r13))
  have hret_keep_other : ∀ r, r ∉ leafClob → h_ret.getReg r = h_nat.getReg r := fun r hr =>
    (h2_regs r hr).trans (h1_regs r (fun h => hr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> decide)))
  have hr8 : h_ret.getReg .x8 = 0xfce000#64 := (hret_keep_other .x8 (by decide)).trans hs0
  have hr9 : h_ret.getReg .x9 = rb := (hret_keep_other .x9 (by decide)).trans hs1
  have hr20 : h_ret.getReg .x20 = SG_PC_S4_BASE := (hret_keep_other .x20 (by decide)).trans hs4
  have hkp : ∀ r ∈ cbHostKeep, h_ret.getReg r = h_nat.getReg r := fun r hr =>
    hret_keep_other r (by revert r hr; decide)
  have hmem_out : MemEqOutside [(a, a + 8 * m), (c, c + 8 * m), (eb, eb + 24 * m)] h_nat h_ret :=
    fun x hx => (h2_mem x hx).trans (h1_mem x)
  have hvm_safe : ∀ x : Word, ¬SafeWord x → h_ret.getMem x = h_nat.getMem x := fun x hns => by
    apply hmem_out x
    intro rng hrng
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl | rfl
    · exact geoM_disj_vm geo.a8 (by have := geo.a8; omega) (fun z h1 h2 => gM.aM z h1 (by omega)) hns
    · exact geoM_disj_vm geo.c8 (by have := geo.c8; omega) (fun z h1 h2 => gM.cM z h1 (by omega)) hns
    · exact geoM_disj_vm geo.e8 (by have := geo.e8; omega) gM.eM hns
  have heb_safe : ∀ j < m, ∀ o ∈ [0, 8, 16], SafeWord (BitVec.ofNat 64 (eb + 24 * j + o)) := by
    intro j hj o ho
    have ho16 : o ≤ 16 := by simp at ho; omega
    have hvm := gM.eM (eb + 24 * j + o) (by omega) (by omega)
    unfold M_vm at hvm
    unfold SafeWord
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := geo.eB; omega)]
    omega
  have hkey : ∀ j < m, keyAt h1 eb j = keyAt g eb j := fun j hj => by
    unfold keyAt
    have h0' : h1.getMem (BitVec.ofNat 64 (eb + 24 * j)) = g.getMem (BitVec.ofNat 64 (eb + 24 * j)) := by
      rw [h1_mem, hmem, hm0.memH _ (by simpa using heb_safe j hj 0 (by simp))]
    have h8' : h1.getMem (BitVec.ofNat 64 (eb + 24 * j + 8)) = g.getMem (BitVec.ofNat 64 (eb + 24 * j + 8)) := by
      rw [h1_mem, hmem, hm0.memH _ (heb_safe j hj 8 (by simp))]
    rw [h0', h8']
  have hdup_iff : ∀ j < m, (Dup (keyAt h1 eb) m j ↔ Dup (keyAt g eb) m j) := fun j hj =>
    ⟨fun ⟨i, hi, hne, heq⟩ => ⟨i, hi, hne, (hkey i hi).symm.trans (heq.trans (hkey j hj))⟩,
     fun ⟨i, hi, hne, heq⟩ => ⟨i, hi, hne, (hkey i hi).trans (heq.trans (hkey j hj).symm)⟩⟩
  have hst_all : Steps emuSignImage h_nat (4 + k') (4 + k') h_ret := by
    have h12 := st1.trans st2.toSteps
    simpa only [b_nat_sort_pre.res] using h12
  refine ⟨h_ret, 4 + k', 4 + k', by unfold sCStd; omega, by unfold sCStd; omega,
    hst_all, hret_pc, hr8, hr9, hr20, hkp, hvm_safe, fun ke hke => ?_⟩
  refine ⟨by dsimp only; unfold sCStd; omega, by dsimp only; unfold sCStd; omega, rfl, rfl, ?_, ?_, ?_⟩
  · rw [natPostGuest_getReg_clob (by decide), h2_x17]
    exact if_congr ⟨fun ⟨j, hj, hd⟩ => ⟨j, hj, (hdup_iff j hj).mp hd⟩,
                    fun ⟨j, hj, hd⟩ => ⟨j, hj, (hdup_iff j hj).mpr hd⟩⟩ rfl rfl
  · intro j hj
    obtain ⟨e0, e8, e16⟩ := h2_e j hj
    have hs0' : SafeWord (BitVec.ofNat 64 (eb + 24 * j)) := by simpa using heb_safe j hj 0 (by simp)
    have hs8' : SafeWord (BitVec.ofNat 64 (eb + 24 * j + 8)) := heb_safe j hj 8 (by simp)
    have hs16' : SafeWord (BitVec.ofNat 64 (eb + 24 * j + 16)) := heb_safe j hj 16 (by simp)
    refine ⟨?_, ?_, ?_⟩
    · rw [natPostGuest_getMem_safe hs0', e0, h1_mem, hmem, hm0.memH _ hs0']
    · rw [natPostGuest_getMem_safe hs8', e8, h1_mem, hmem, hm0.memH _ hs8']
    · rw [natPostGuest_getMem_safe hs16', e16, h1_mem, hmem, hm0.memH _ hs16']
      exact if_congr (hdup_iff j hj) rfl rfl
  · exact ⟨natPostGuest_pc g h_ret,
      fun r hr => natPostGuest_getReg_keep (fun h => hr (by revert h; cases r <;> decide)),
      fun x hx => by
        by_cases hsx : SafeWord x
        · rw [natPostGuest_getMem_safe hsx, hmem_out x hx, hmem x, hm0.memH x hsx]
        · exact natPostGuest_getMem_unsafe hsx⟩

/-- Guest-equivalent sort cost bound when `CODE_sort` executes natively (`1×` host vs `21×` cold). -/
def sCHyb (m : Nat) : Nat := (sCStd m + 68) / 21

theorem sCHyb_le (m : Nat) : sCHyb m ≤ sCStd m := by
  unfold sCHyb sCStd
  cases m with
  | zero => decide
  | succ m => omega

theorem sCHyb_mono {m₁ m₂ : Nat} (h : m₁ ≤ m₂) : sCHyb m₁ ≤ sCHyb m₂ := by
  unfold sCHyb
  have := sCStd_mono h
  omega

/-- Hybrid `SortOps` for `coldSignImage` at any `rb ∈ {SG_VM_REGS, SG_CB_REGS}`. -/
theorem sortOps_hybAt (rb : Word) (hrb : validRegBase rb) :
    SortOps (SimImpl.hybAt rb hrb) coldSignImage SG_PC_ms_search sCHyb where
  le := sCHyb_le
  mono := sCHyb_mono
  sort := fun s {a c eb m} geo gM hpc r25 r10 r11 r13 r17 h48 _ => by
    have hfuel : 42 + (sCStd m + 6) + 18 ≤ 24 * sCHyb m := by
      unfold sCHyb sCStd
      match m with
      | 0 => decide
      | 1 => decide
      | m + 2 => omega
    exact (hyb_sort_at hrb s geo gM hpc r25 r10 r11 r13 r17).conseq hfuel
      fun t _ ch ⟨hst, hcy, hbl, hcl, t17, tE, tret⟩ _ =>
        ⟨⟨(ch.steps + 20) / 21, (ch.cycles + 20) / 21, 0, 0⟩,
         ⟨by dsimp only; unfold sCHyb; omega, rfl, rfl, t17, fun j hj => by
           obtain ⟨e0, e8, e16⟩ := tE j hj
           refine ⟨e0, e8, ?_⟩
           rw [e16]
           by_cases hd : Dup (keyAt s eb) m j
           · rw [if_pos hd, if_pos hd]
             exact sb6_eq_or_tbit _ (h48 j hj)
           · rw [if_neg hd, if_neg hd, BitVec.or_zero],
          tret⟩,
         by dsimp only; unfold sCHyb; omega, Nat.zero_le _, le_rfl,
         by dsimp only; omega, by dsimp only; omega, hbl, hcl⟩

/-! ### Part B: Piece 1 — Tree 3 Hybrid Top-Level Spec (`top_ms_search_3`) -/

abbrev msCyc3Hyb : Nat := 37_100_000
abbrev msS3 : Nat := 42 + (8 + 2 + (28 + 24 * (msCyc3Hyb - 1 + (htShape 3).hard) + 36)) + 18
abbrev msK3 : Nat := 21 * (msCyc3Hyb - 1) + 23 * (htShape 3).hard + 120

private theorem hard3_hyb : Sr.TopE.hardOK sCHyb 263 (Wk.tabTr 3) = true := by
  decide +kernel

private theorem room3_hyb :
    Wk.cIn + 280 + Wk.wAllOf sCHyb 263 (Wk.tabTr 3) + twCOf sCHyb (msT 3 0 0 0 0#64 (Sr.TopE.htInputs [])) (2 * tip0 3 - 2) 2 +
      86 * tip0 3 + frC (Wk.tabTr 3) ≤ msCyc3Hyb := by
  decide +kernel

shrincs_block b_nat_ms_u_pro := symRun {} (NAT_CODE_ms_search_u.take 8) NAT_PC_ms_search_u 10
shrincs_block b_nat_cb_tree3 := symRun {} NAT_CODE_cb_tree3 NAT_PC_cb_tree3 4

def trHt : Tr → Nat
  | .tip _ => 0
  | .join _ _ l r => 1 + max (trHt l) (trHt r)

theorem trHt_shape_le (t nd : Nat) (ht : t ≠ 4) :
    ∀ m d i, trHt (shape t nd m d i) ≤ m
  | 0, d, _ => by simp [shape, ht, trHt]
  | m + 1, d, i => by
    unfold shape
    by_cases h0 : t ≠ 4 ∧ m = 0 ∧ nd ≤ 2 * i
    · rw [if_pos h0]; simp [trHt]
    · rw [if_neg h0]; dsimp only; simp only [trHt]
      have h1 := trHt_shape_le t nd ht m (d + 1) (2 * i)
      have h2 := trHt_shape_le t nd ht m (d + 1) (2 * i + 1)
      omega

theorem vtAt_safe_lift {s t : MachineState} {heap : Word}
    (hmem : ∀ a : Word, SafeWord a → t.getMem a = s.getMem a)
    (hheap : heap.toNat + 65536 ≤ VM_LO) :
    ∀ {tr : Tr} {v : VT} {i : Nat}, Fit tr v → (i + 1) * 2 ^ trHt tr ≤ 2048 →
      VTAt s heap v i → VTAt t heap v i
  | .tip _, .low nd n _, i, _, hbd, ⟨hnd, hnv⟩ => by
    have hi : i < 2048 := by simp [trHt] at hbd; omega
    have hsf : ∀ o ≤ 24, SafeWord (heap + BitVec.ofNat 64 (32 * i + o)) := fun o ho => Or.inl (by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold VM_LO at hheap ⊢; simp only [Nat.reducePow]; omega)
    refine ⟨?_, (hmem _ (hsf 24 (by decide))).trans hnv⟩
    refine ⟨(hmem _ (by simpa using hsf 0 (by decide))).trans hnd.1,
            (hmem _ (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hsf 8 (by decide))).trans hnd.2.1,
            (hmem _ (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hsf 16 (by decide))).trans hnd.2.2⟩
  | .join _ _ l r, .up nd x y _, i, ⟨_, fl, fr⟩, hbd, ⟨hnd, hx, hy⟩ => by
    have hp1 : 1 ≤ 2 ^ trHt (.join 0 0 l r) := Nat.one_le_two_pow
    have hi : i < 2048 := by
      have : i + 1 ≤ (i + 1) * 2 ^ trHt (.join 0 0 l r) := Nat.le_mul_of_pos_right _ hp1
      simp only [trHt] at this hbd; omega
    have hsf : ∀ o ≤ 16, SafeWord (heap + BitVec.ofNat 64 (32 * i + o)) := fun o ho => Or.inl (by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold VM_LO at hheap ⊢; simp only [Nat.reducePow]; omega)
    have hpowL : 2 ^ (trHt l + 1) ≤ 2 ^ (1 + max (trHt l) (trHt r)) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hpowR : 2 ^ (trHt r + 1) ≤ 2 ^ (1 + max (trHt l) (trHt r)) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hbdL : (2 * i + 1) * 2 ^ trHt l ≤ 2048 := by
      have h1 : (2 * i + 1) * 2 ^ trHt l ≤ (2 * i + 2) * 2 ^ trHt l :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : (2 * i + 2) * 2 ^ trHt l = (i + 1) * 2 ^ (trHt l + 1) := by
        rw [pow_succ]; ring
      have h3 : (i + 1) * 2 ^ (trHt l + 1) ≤ (i + 1) * 2 ^ (1 + max (trHt l) (trHt r)) :=
        Nat.mul_le_mul_left _ hpowL
      simp only [trHt] at hbd; omega
    have hbdR : (2 * i + 1 + 1) * 2 ^ trHt r ≤ 2048 := by
      have h2 : (2 * i + 1 + 1) * 2 ^ trHt r = (i + 1) * 2 ^ (trHt r + 1) := by
        rw [pow_succ]; ring
      have h3 : (i + 1) * 2 ^ (trHt r + 1) ≤ (i + 1) * 2 ^ (1 + max (trHt l) (trHt r)) :=
        Nat.mul_le_mul_left _ hpowR
      simp only [trHt] at hbd; omega
    refine ⟨⟨(hmem _ (by simpa using hsf 0 (by decide))).trans hnd.1,
             (hmem _ (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hsf 8 (by decide))).trans hnd.2.1,
             (hmem _ (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hsf 16 (by decide))).trans hnd.2.2⟩,
            vtAt_safe_lift hmem hheap fl hbdL hx,
            vtAt_safe_lift hmem hheap fr hbdR hy⟩
  | .tip _, .up .., _, hf, _, _ => hf.elim
  | .join .., .low .., _, hf, _, _ => hf.elim

theorem pairAt_safe_lift {s t : MachineState} {heap : Word}
    (hmem : ∀ a : Word, SafeWord a → t.getMem a = s.getMem a)
    (hheap : heap.toNat + 65536 ≤ VM_LO)
    {tr : Tr} (hht : trHt tr ≤ 9) {p : VT × VT} (hp : PairAt s heap tr p) :
    PairAt t heap tr p := by
  cases tr with
  | tip _ => exact hp.fit.elim
  | join b n tl tr =>
    simp only [trHt] at hht
    refine ⟨hp.fit, vtAt_safe_lift hmem hheap hp.fit.1 ?_ hp.left, vtAt_safe_lift hmem hheap hp.fit.2 ?_ hp.right⟩
    · have : 2 ^ trHt tl ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega); omega
    · have : 2 ^ trHt tr ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega); omega

private theorem top_ms_search_3_pro
    {g h0 h_nat : MachineState} {tab heap : Word} {tree : Nat}
    (hm0 : SgHostMatches h0 g)
    (hnpc : h_nat.pc = NAT_PC_ms_search_u)
    (hs1 : h_nat.getReg .x9 = SG_VM_REGS)
    (hs4 : h_nat.getReg .x20 = SG_PC_S4_BASE)
    (hregs : ∀ r ∈ natEntryRegs, h_nat.getReg r = g.getReg r)
    (hmem : ∀ a, h_nat.getMem a = h0.getMem a)
    (htab : MsTabAt g tab 3) (htab8 : tab.toNat % 8 = 0)
    (hsp_tab : (g.getReg .x2).toNat + 112 ≤ tab.toNat)
    (htab_hi : tab.toNat + 8 * msCount 3 ≤ MEMORY_BYTES)
    (hsp_vm : VM_HI + 144 ≤ (g.getReg .x2).toNat)
    (ha0 : g.getReg .x10 = tab) (ha1 : g.getReg .x11 = heap)
    (ha2 : g.getReg .x12 = BitVec.ofNat 64 tree) :
    ∃ h_p2 : MachineState,
      Steps emuSignImage h_nat 10 10 h_p2 ∧
      h_p2.pc = NAT_PC_vm_cb_enter + 8#64 ∧
      h_p2.getReg .x5 = 18446744073709549791#64 ∧
      h_p2.getReg .x7 = SG_CB_EXIT_PC ∧
      h_p2.getReg .x2 = BitVec.ofNat 64 ((g.getReg .x2).toNat - 144) ∧
      h_p2.getReg .x10 = tab ∧
      h_p2.getReg .x11 = heap ∧
      h_p2.getReg .x12 = BitVec.ofNat 64 tree ∧
      (∀ a : Word, h_p2.getMem a =
        if a = 0xfd9128#64 then SG_PC_S4_BASE
        else if a = 0xfd9118#64 then SG_VM_REGS
        else h0.getMem a) := by
  have hMem : MEMORY_BYTES = 2 ^ 24 := rfl
  have htab_vm : VM_HI ≤ tab.toNat := by unfold VM_HI at hsp_vm ⊢; omega
  have htab_cnt : 4 ≤ msCount 3 := by decide
  have htab24_safe : SafeWord (tab + 24#64) := Or.inr (by
    rw [BitVec.toNat_add, show (24#64 : Word).toNat = 24 from rfl,
      Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at htab_hi; omega)]
    omega)
  have htab24_val : h_nat.getMem (tab + 24#64) = 0#64 := by
    rw [hmem, hm0.memH _ htab24_safe]
    have h3 := htab 3 (by decide)
    rw [show BitVec.ofNat 64 (8 * 3) = 24#64 from rfl] at h3
    exact h3.trans (flag_tab 3 (by decide))
  have hc_pro : CodeAt emuSignImage NAT_PC_ms_search_u (NAT_CODE_ms_search_u.take 8) := by
    have h := CodeAt.sub codeAt_NAT_ms_search_u 0 8 (by decide)
    simpa [Nat.mul_zero, BitVec.add_zero, List.drop_zero] using h
  have hnat_a0 : h_nat.getReg .x10 = tab := (hregs .x10 (by decide)).trans ha0
  have hnat_a1 : h_nat.getReg .x11 = heap := (hregs .x11 (by decide)).trans ha1
  have hnat_a2 : h_nat.getReg .x12 = BitVec.ofNat 64 tree := (hregs .x12 (by decide)).trans ha2
  have hnat_sp : h_nat.getReg .x2 = g.getReg .x2 := hregs .x2 (by decide)
  have hobl_pro : b_nat_ms_u_pro.res.obligs h_nat := by
    have hv24 : accessValid (tab + 24#64) 8 = true := by
      have h24 : (tab + 24#64).toNat = tab.toNat + 24 := by
        rw [BitVec.toNat_add, show (24#64 : Word).toNat = 24 from rfl]
        exact Nat.mod_eq_of_lt (by omega)
      exact accessValid_of_nat (tab + 24#64) 8 (by omega) (by omega)
    simp only [Result.obligs, b_nat_ms_u_pro.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hnat_a0]
    repeat' apply And.intro
    all_goals first | trivial | decide | exact hv24
  have st1 := symRun_sound b_nat_ms_u_pro hc_pro h_nat hnpc hobl_pro
  set h_p1 := b_nat_ms_u_pro.res.toState h_nat with hp1_def
  have hp1_pc : h_p1.pc = NAT_PC_cb_tree3 := by
    simp only [hp1_def, Result.toState_pc, b_nat_ms_u_pro.res, E.eval, BinOp.eval, CmpOp.eval,
      hnat_a0, htab24_val]
    decide
  have hp1_sp : h_p1.getReg .x2 = BitVec.ofNat 64 ((g.getReg .x2).toNat - 144) := by
    change h_nat.getReg .x2 + 18446744073709551472#64 = _
    rw [hnat_sp]
    have hge : 144 ≤ (g.getReg .x2).toNat := by unfold VM_HI at hsp_vm; omega
    have hlt : (g.getReg .x2).toNat < 2 ^ 64 := (g.getReg .x2).isLt
    have hsub : BitVec.ofNat 64 ((g.getReg .x2).toNat - 144) + 144#64 = g.getReg .x2 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), show (144#64 : Word).toNat = 144 from rfl,
        Nat.sub_add_cancel hge, Nat.mod_eq_of_lt hlt]
    calc g.getReg .x2 + 18446744073709551472#64
        = (BitVec.ofNat 64 ((g.getReg .x2).toNat - 144) + 144#64) + 18446744073709551472#64 := by rw [hsub]
      _ = BitVec.ofNat 64 ((g.getReg .x2).toNat - 144) + (144#64 + 18446744073709551472#64) := BitVec.add_assoc _ _ _
      _ = BitVec.ofNat 64 ((g.getReg .x2).toNat - 144) := by
          rw [show (144#64 : Word) + 18446744073709551472#64 = 0#64 from by decide, BitVec.add_zero]
  have hp1_x7 : h_p1.getReg .x7 = SG_CB_EXIT_PC := by
    simp only [hp1_def, Result.toState_getReg, b_nat_ms_u_pro.res, RegFile.get, E.eval]
  have hp1_regs : RegsPreserved [.x2, .x5, .x6, .x7] h_nat h_p1 := SymState.regsPreserved rfl h_nat _
  have hp1_mem : ∀ a : Word, h_p1.getMem a =
      if a = 0xfd9128#64 then SG_PC_S4_BASE
      else if a = 0xfd9118#64 then SG_VM_REGS
      else h0.getMem a := fun a => by
    simp only [hp1_def, Result.toState_getMem, b_nat_ms_u_pro.res, memEval, Addr.eval, E.eval,
      hs1, hs4, hmem]
  have st2 := symRun_sound b_nat_cb_tree3 codeAt_NAT_cb_tree3 h_p1 hp1_pc (by
    simp only [Result.obligs, b_nat_cb_tree3.res, Oblig.all])
  set h_p2 := b_nat_cb_tree3.res.toState h_p1 with hp2_def
  have hp2_pc : h_p2.pc = NAT_PC_vm_cb_enter + 8#64 := by
    simp only [hp2_def, Result.toState_pc, b_nat_cb_tree3.res, E.eval]; decide
  have hp2_x5 : h_p2.getReg .x5 = 18446744073709549791#64 := by
    simp only [hp2_def, Result.toState_getReg, b_nat_cb_tree3.res, RegFile.get, E.eval]
  have hp2_regs : RegsPreserved [.x5] h_p1 h_p2 := SymState.regsPreserved rfl h_p1 _
  have hp2_mem : ∀ a : Word, h_p2.getMem a = h_p1.getMem a := SymState.memEq_of_nil rfl h_p1 _
  have st12 : Steps emuSignImage h_nat 10 10 h_p2 := by
    have h := st1.trans st2
    simpa only [b_nat_ms_u_pro.res, b_nat_cb_tree3.res] using h
  refine ⟨h_p2, st12, hp2_pc, hp2_x5,
    (hp2_regs .x7 (by decide)).trans hp1_x7,
    (hp2_regs .x2 (by decide)).trans hp1_sp,
    (hp2_regs .x10 (by decide)).trans ((hp1_regs .x10 (by decide)).trans hnat_a0),
    (hp2_regs .x11 (by decide)).trans ((hp1_regs .x11 (by decide)).trans hnat_a1),
    (hp2_regs .x12 (by decide)).trans ((hp1_regs .x12 (by decide)).trans hnat_a2),
    fun a => (hp2_mem a).trans (hp1_mem a)⟩

private theorem top_ms_search_3_body
    {g0 : MachineState} {tree : Nat} {ends : List (List Node)} {tab heap : Word}
    (hpc : g0.pc = ad SG_PC_ms_search 1)
    (hra : g0.getReg .x1 = SG_CB_EXIT_PC)
    (htree : tree < 2 ^ 64)
    (hg0_tab : MsTabAt g0 tab 3) (htab8 : tab.toNat % 8 = 0)
    (hlo : (g0.getReg .x2).toNat + 144 ≤ tab.toNat)
    (htab_hi : tab.toNat + 8 * msCount 3 ≤ MEMORY_BYTES)
    (hheap : heap = ADDR_L3_HEAP ∨ heap = ADDR_HT_HEAP)
    (hg0_ends : EndsAt g0 3 ends)
    (hsp8 : (g0.getReg .x2).toNat % 8 = 0)
    (hsp_lo : VM_HI ≤ (g0.getReg .x2).toNat)
    (hsp_hi : (g0.getReg .x2).toNat + 144 ≤ MEMORY_BYTES)
    (hg0_a0 : g0.getReg .x10 = tab) (hg0_a1 : g0.getReg .x11 = heap)
    (hg0_a2 : g0.getReg .x12 = BitVec.ofNat 64 tree) :
    HybRunAt SG_CB_REGS g0 (searchP (htCtx 3 tree ends) (htShape 3) (htHeight 3))
      (24 * (msCyc3Hyb - 1 + (htShape 3).hard)) (fun g1 r ch =>
        g1.pc = SG_CB_EXIT_PC ∧
        ∃ cg,
          (MemEqOutside [(0x1000, 0x1060), (heap.toNat + 64, heap.toNat + 64 * tip0 3),
            (MS_STATE, MS_TAB_END), ((g0.getReg .x2).toNat, (g0.getReg .x2).toNat + 144)] g0 g1 ∧
           Cost cg (msCyc3Hyb - 1) (htShape 3).hard ∧
           match r with
           | none => g1.getReg .x10 = 0#64
           | some p => g1.getReg .x10 = 1#64 ∧ PairAt g1 heap (htShape 3) p) ∧
          hybCostOK (msCyc3Hyb - 1 + (htShape 3).hard) cg ch) := by
  have hM_vm : TabM M_vm (msT 3 (g0.getReg .x2).toNat tab.toNat heap.toNat (BitVec.ofNat 64 tree) (Sr.TopE.htInputs ends)) :=
    tabM_vm (Or.inr (by dsimp only [msT]; omega)) (Or.inr (by dsimp only [msT]; omega))
  have hbody := Sr.TopE.ms_body_cold_I (SimImpl.hybAt SG_CB_REGS (Or.inr rfl)) srCold_sign
    (srHashOps_hybAt SG_CB_REGS (Or.inr rfl)) (sortOps_hybAt SG_CB_REGS (Or.inr rfl)) hard3_hyb room3_hyb
    g0 tree ends tab heap
    hpc htree hg0_tab htab8 hlo htab_hi hheap hg0_ends
    hsp8 (by have : MS_TAB_END = 0xdd3000 := rfl; unfold VM_HI at hsp_lo; omega) hsp_hi
    hg0_a0 hg0_a1 hg0_a2 hM_vm rfl
  exact hbody.conseq le_rfl fun g1 r ch ⟨cg, ⟨hpc1, _, _, hmem1, hcost1, hres1⟩, hok1⟩ _ =>
    ⟨hpc1.trans (by rw [hra]; decide), cg, ⟨hmem1, hcost1, hres1⟩, hok1⟩

/-- Tree 3 hybrid `TopRun` spec (`SG_PC_ms_search` → `NAT_CODE_ms_search_u[0..7]` →
    `NAT_CODE_cb_tree3` → `cb_enter_t2_step` → `Sr.TopE.ms_body_cold_I` in `SG_CB_REGS` →
    `cb_exit_ms_bridge` → `SG_PC_NAT_RET`). -/
theorem top_ms_search_3 : SgTreeHyb.MsSpec3Top msS3 msK3 := by
  intro g tree ends tab heap hpc htree htab htab8 hsp_tab htab_hi hheap hends hsp_ms hsp_vm ha0 ha1 ha2
  refine TopRun.of_nat_sim_raw (idx := 222) (npc := NAT_PC_ms_search_u)
    (m := 10 + (28 + 24 * (msCyc3Hyb - 1 + (htShape 3).hard) + 36))
    (by rw [hpc]; decide) (by decide) (by decide) (by decide) ?_
  intro h0 h_nat hm0 hnpc hx1 hs0 hs1 hs2 hs4 hregs hmem
  have hsp_lt : (g.getReg .x2).toNat ≤ MEMORY_BYTES := hsp_ms.2.2
  have htab_vm : VM_HI ≤ tab.toNat := by unfold VM_HI at hsp_vm ⊢; omega
  obtain ⟨h_p2, st12, hp2_pc, hp2_x5, hp2_x7, hp2_sp, hp2_a0, hp2_a1, hp2_a2, hp2_mem⟩ :=
    top_ms_search_3_pro hm0 hnpc hs1 hs4 hregs hmem htab htab8 hsp_tab htab_hi hsp_vm ha0 ha1 ha2
  have hp2_uops : UopsAt h_p2 := fun idx u hi hu => by
    rw [hp2_mem]
    have hlt : (SG_VM_UOPS + BitVec.ofNat 64 (8 * idx)).toNat < 0xfd9000 := by
      simp only [SG_VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [if_neg (by intro heq; rw [heq] at hlt; simp at hlt),
        if_neg (by intro heq; rw [heq] at hlt; simp at hlt)]
    exact hm0.uopsH idx u hi hu
  have hp2_cb0 : h_p2.getMem SG_CB_REGS = 0#64 := by
    rw [hp2_mem, if_neg (by decide), if_neg (by decide)]; exact hm0.cbZeroH
  have hp2_s1 : h_p2.getMem 0xfd9118#64 = SG_VM_REGS := by rw [hp2_mem]; simp
  have hp2_s4 : h_p2.getMem 0xfd9128#64 = SG_PC_S4_BASE := by rw [hp2_mem]; simp
  have hent := cb_enter_t2_step (h := h_p2) (ep := ad SG_PC_ms_search 1) hp2_pc
    (by rw [hp2_x5]; decide) hp2_uops hp2_cb0 hp2_s4
  rw [hp2_x7] at hent
  set g0 := cbGuestInit h_p2 (ad SG_PC_ms_search 1) SG_CB_EXIT_PC with hg0_def
  have hg0_mem_safe : ∀ a : Word, SafeWord a → g0.getMem a = g.getMem a := fun a hsa => by
    rw [cbGuestInit_getMem, hp2_mem]
    have hne1 : a ≠ 0xfd9128#64 := by intro heq; subst heq; unfold SafeWord VM_LO VM_HI at hsa; simp only [BitVec.toNat_ofNat] at hsa; omega
    have hne2 : a ≠ 0xfd9118#64 := by intro heq; subst heq; unfold SafeWord VM_LO VM_HI at hsa; simp only [BitVec.toNat_ofNat] at hsa; omega
    rw [if_neg hne1, if_neg hne2]
    exact hm0.memH a hsa
  have hg0_sp : g0.getReg .x2 = BitVec.ofNat 64 ((g.getReg .x2).toNat - 144) :=
    (cbGuestInit_getReg_saved h_p2 _ _ (by decide)).trans hp2_sp
  have hg0_sp_nat : (g0.getReg .x2).toNat = (g.getReg .x2).toNat - 144 := by
    rw [hg0_sp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hsp_lt; omega)]
  have hg0_a0 : g0.getReg .x10 = tab := (cbGuestInit_getReg_saved h_p2 _ _ (by decide)).trans hp2_a0
  have hg0_a1 : g0.getReg .x11 = heap := (cbGuestInit_getReg_saved h_p2 _ _ (by decide)).trans hp2_a1
  have hg0_a2 : g0.getReg .x12 = BitVec.ofNat 64 tree := (cbGuestInit_getReg_saved h_p2 _ _ (by decide)).trans hp2_a2
  have hg0_tab : MsTabAt g0 tab 3 := fun idx hidx => by
    have hMem : MEMORY_BYTES = 2 ^ 24 := rfl
    have hsf : SafeWord (tab + BitVec.ofNat 64 (8 * idx)) := Or.inr (by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have h1 : 8 * idx < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)]
      omega)
    exact (hg0_mem_safe _ hsf).trans (htab idx hidx)
  have hg0_ends : EndsAt g0 3 ends := by
    have hsr := staging_room.1 3 (by decide)
    refine ⟨hends.len, hends.size, hends.lt, fun lf hlf j hj => ?_⟩
    exact nodeAt_safe_lift hg0_mem_safe (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; unfold VM_LO; omega) (hends.mem lf hlf j hj)
  have hsp8_g : (g.getReg .x2).toNat % 8 = 0 := hsp_ms.1
  have hbody_cb := top_ms_search_3_body (g0 := g0) rfl (cbGuestInit_ra h_p2 _ _) htree hg0_tab htab8
    (by rw [hg0_sp_nat]; omega) htab_hi hheap hg0_ends
    (by rw [hg0_sp_nat]; omega) (by rw [hg0_sp_nat]; omega) (by rw [hg0_sp_nat]; omega) hg0_a0 hg0_a1 hg0_a2
  have hbridge := cb_exit_ms_bridge hent hp2_cb0 hbody_cb
  have hfull := SimRun.steps_then st12 hbridge
  refine hfull.conseq (by omega) ?_
  rintro h_ret r c ⟨c_br, ⟨g1, ch, ⟨cg, ⟨hmem1, hcost1, hres1⟩, hok1⟩,
    hc_st, hc_cy, hc_bl, hc_cl, hr_pc, hr_x10, hr_s0, hr_s1, hr_s4,
    hr_safe, hr_out, hr_cb0⟩, _, hc_eq⟩ _
  rw [hp2_s1] at hr_s1
  rw [hp2_s4] at hr_s4
  refine ⟨natPostGuest g h_ret, hr_pc, hr_s0, hr_s1, hr_s4, ?_, ?_, ?_, ?_, ?_, hr_cb0, ?_⟩
  · intro idx u hi hu
    have hlt : (SG_VM_UOPS + BitVec.ofNat 64 (8 * idx)).toNat < 0xfd9000 := by
      simp only [SG_VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hns : ¬SafeWord (SG_VM_UOPS + BitVec.ofNat 64 (8 * idx)) := by
      unfold SafeWord VM_LO VM_HI; simp only [SG_VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hr_out _ hns (Or.inl hlt)]
    exact hp2_uops idx u hi hu
  · intro reg hreg
    have hlt : (SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot reg)).toNat < 0xfd9000 := by
      have hsl : sgSlot reg < 32 := by cases reg <;> decide
      simp only [SG_VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hns : ¬SafeWord (SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot reg)) := by
      have hsl : sgSlot reg < 32 := by cases reg <;> decide
      unfold SafeWord VM_LO VM_HI; simp only [SG_VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hr_out _ hns (Or.inl hlt), hp2_mem,
        if_neg (by intro heq; rw [heq] at hlt; simp at hlt),
        if_neg (by intro heq; rw [heq] at hlt; simp at hlt),
        hm0.regsH reg, natPostGuest_getReg_keep hreg]
  · intro reg hreg; exact (natPostGuest_getReg_clob hreg).symm
  · rw [natPostGuest_pc, natPostGuest_getReg_keep (by decide)]
  · intro a hsa; exact (natPostGuest_getMem_safe hsa).symm
  · intro ke hke
    have hret_mem : MemEqOutside [(0x1000, 0x1060), (heap.toNat + 64, heap.toNat + 64 * tip0 3),
        (MS_STATE, MS_TAB_END), stk g 144] g (natPostGuest g h_ret) := by
      intro a ha
      by_cases hsa : SafeWord a
      · rw [natPostGuest_getMem_safe hsa, hr_safe a hsa]
        have ha' : ∀ rng ∈ [(0x1000, 0x1060), (heap.toNat + 64, heap.toNat + 64 * tip0 3),
            (MS_STATE, MS_TAB_END), ((g0.getReg .x2).toNat, (g0.getReg .x2).toNat + 144)],
            a.toNat < rng.1 ∨ rng.2 ≤ a.toNat := by
          intro rng hrng
          have := ha rng (by
            simp only [stk, List.mem_cons, List.not_mem_nil, or_false] at hrng ⊢
            rcases hrng with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr (by rw [hg0_sp_nat, Nat.sub_add_cancel (by unfold VM_HI at hsp_vm; omega)]))))
          exact this
        rw [hmem1 a ha', hg0_mem_safe a hsa]
      · exact natPostGuest_getMem_unsafe hsa
    have hret_all : Ret g (natPostGuest g h_ret) callerClob
        [(0x1000, 0x1060), (heap.toNat + 64, heap.toNat + 64 * tip0 3), (MS_STATE, MS_TAB_END), stk g 144] :=
      ⟨natPostGuest_pc g h_ret,
       fun r hr => natPostGuest_getReg_keep (fun h => hr (by revert h; cases r <;> decide)),
       hret_mem⟩
    have hcost_out : Cost ((ExecCost.mk ke ke 0 0).add (c.add ⟨11, 11, 0, 0⟩)) msK3 (htShape 3).hard := by
      have hcg_cy := hcost1.1
      have hcg_bl := hcost1.2
      have hch_cy := hok1.2.2.2.2.1
      have hch_bl := hok1.2.2.2.2.2.1
      refine ⟨?_, ?_⟩
      · simp only [hc_eq, ExecCost.add, hc_bl, hch_bl, msK3, ORACLE_QUERY_RISCV_CYCLES] at hcg_cy hch_cy ⊢
        omega
      · simp only [hc_eq, ExecCost.add, hc_bl, hch_bl]
        omega
    refine ⟨hret_all, hcost_out, ?_⟩
    cases r with
    | none =>
      exact (natPostGuest_getReg_clob (by decide)).trans (hr_x10.trans hres1)
    | some p =>
      refine ⟨(natPostGuest_getReg_clob (by decide)).trans (hr_x10.trans hres1.1), ?_⟩
      have hheap_lo : heap.toNat + 65536 ≤ VM_LO := by
        rcases hheap with rfl | rfl <;> decide
      have hmem_p : ∀ a : Word, SafeWord a → (natPostGuest g h_ret).getMem a = g1.getMem a :=
        fun a hsa => (natPostGuest_getMem_safe hsa).trans (hr_safe a hsa)
      exact pairAt_safe_lift hmem_p hheap_lo
        (trHt_shape_le 3 (htDeep 3) (by decide) (htHeight 3) 0 0) hres1.2

/-! ### Part C: Piece 2 — Cold Epilogue, `failS_cold`, and HT/FTS Cold Acceptance -/

private theorem avSafe_lo {n : Nat} (h8 : n % 8 = 0) (hhi : n + 8 ≤ VM_LO) :
    safeAccessValid (BitVec.ofNat 64 n) 8 = true :=
  have hmb : VM_LO ≤ MEMORY_BYTES := by decide
  safeAccessValid_of_align8 h8 (by omega) (Or.inl (by omega))

private theorem avSafe_F {n : Nat} (h8 : n % 8 = 0) (hhi : n + 8 ≤ MEMORY_BYTES)
    (hsf : n + 8 ≤ VM_LO ∨ VM_HI ≤ n) :
    safeAccessValid (BitVec.ofNat 64 n) 8 = true :=
  safeAccessValid_of_align8 h8 hhi (hsf.elim (fun h => Or.inl (by omega)) Or.inr)

/-- Cold epilogue of `ms_search` (`CODE_SG_ms_search[346..360]`, 15 steps): restores registers from
    `sp..sp+96`, increments `sp += 144`, and returns to `*(sp) &&& ~~~1#64` (e.g. `SG_CB_EXIT_PC`).
    Does NOT require `Sav T` (callee-saved regs in `SG_CB_REGS` are discarded at `cb_exit_ms`). -/
theorem epilogue_cold {F : Nat} (hF8 : F % 8 = 0) (hFhi : F + 144 ≤ MEMORY_BYTES)
    (hFsafe : F + 144 ≤ VM_LO ∨ VM_HI ≤ F)
    {s : MachineState} (hpc : s.pc = ad bS 346) (hsp : s.getReg .x2 = BitVec.ofNat 64 F) :
    ∃ t, ColdSteps s 15 15 t ∧
      t.pc = s.getMem (BitVec.ofNat 64 F) &&& ~~~1#64 ∧
      t.getReg .x2 = BitVec.ofNat 64 (F + 144) ∧
      t.getReg .x10 = s.getReg .x10 ∧
      ∀ a, t.getMem a = s.getMem a := by
  have okF : ∀ d, d % 8 = 0 → d ≤ 96 → OkM M_vm (s.getReg .x2 + BitVec.ofNat 64 d) := fun d hd1 hd2 => by
    rw [hsp, ad8]
    exact okM (by omega) (by omega)
      (hFsafe.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
  have tail : CodeAt coldSignImage (ad bS 346) (Top.bS 346 14) := by
    have h := srCold_sign.search.sub 346 14 (by decide) (by decide)
    rwa [show (CODE_SG_ms_search.drop 346).take 14 = Top.bS 346 14 by decide] at h
  obtain ⟨u, h, e1, _, _, _, _, _, _, _, _, _, _, _, _, e2, m⟩ :=
    Top.tXM (M := M_vm) tail s hpc
      (by rw [hsp]; exact okM hF8 (by omega) (hFsafe.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))))
      (okF 8 rfl (by decide)) (okF 16 rfl (by decide)) (okF 24 rfl (by decide)) (okF 32 rfl (by decide))
      (okF 40 rfl (by decide)) (okF 48 rfl (by decide)) (okF 56 rfl (by decide)) (okF 64 rfl (by decide))
      (okF 72 rfl (by decide)) (okF 80 rfl (by decide)) (okF 88 rfl (by decide)) (okF 96 rfl (by decide))
  have last : MSteps M_vm coldSignImage u 1 1 (u.setPC (u.getReg .x1 &&& ~~~1#64)) :=
    MSteps.of_ret1 srCold_sign.search 360 (by decide) rfl u h.pc
  refine ⟨_, msteps_coldSignImage_to_coldSteps (h.run.trans last), ?_, ?_, ?_, m⟩
  · change u.getReg .x1 &&& ~~~1#64 = _
    rw [e1, hsp]
  · rw [MachineState.getReg_setPC, e2, hsp]; exact ad8 _ _
  · rw [MachineState.getReg_setPC]; exact h.keep .x10

/-- Cold `u_fail` to `ad bS 346` (`FinU ... none`). -/
theorem failU_cold {s : MachineState} (hpc : s.pc = ufP) (sp : s.getReg .x2 = BitVec.ofNat 64 T.F) :
    ∃ u, ColdSteps s 2 2 u ∧ FinU T U tl tr s u none := by
  obtain ⟨t, p, e, q, r, m⟩ := fail_run_cold s hpc
  exact ⟨t, q, p, (r _ (by decide)).trans sp, r.mono (by decide), fun a _ => m a, e⟩

/-- Cold `u_fail` composed with `epilogue_cold` (`ufP` → `*(F) &&& ~~~1#64`, 17 steps). -/
theorem failS_cold {F : Nat} (hF8 : F % 8 = 0) (hFhi : F + 144 ≤ MEMORY_BYTES)
    (hFsafe : F + 144 ≤ VM_LO ∨ VM_HI ≤ F)
    {s : MachineState} (hpc : s.pc = ufP) (hsp : s.getReg .x2 = BitVec.ofNat 64 F) :
    ∃ t, ColdSteps s 17 17 t ∧
      t.pc = s.getMem (BitVec.ofNat 64 F) &&& ~~~1#64 ∧
      t.getReg .x2 = BitVec.ofNat 64 (F + 144) ∧
      t.getReg .x10 = 0#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨u, pu, e10, qu, ru, mu⟩ := fail_run_cold s hpc
  obtain ⟨t, qt, pt, sp_t, x10_t, mt⟩ := epilogue_cold hF8 hFhi hFsafe pu ((ru .x2 (by decide)).trans hsp)
  exact ⟨t, qu.trans qt, pt.trans (by rw [mu]), sp_t, x10_t.trans e10, fun a => (mt a).trans (mu a)⟩

private theorem mvCold_env (g : GU T U) {p : Nat} {s t : MachineState} (m : MvCold p s t) (E : Env T s) :
    Env T t := by
  have h1 := g.nums; have h2 := g.hp; have h3 := g.F; have h4 := g.tb; have hB : UB = 0x4900 := rfl
  exact Env.out E g.ok (fun r hr => m.regs r (by revert r; decide)) m.mem
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; omega)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; omega)

private theorem mvCold_all {p : Nat} {s t : MachineState} (m : MvCold p s t) :
    RegsPreserved allClob s t := m.regs.mono (by decide)

/-! #### HT Trees 0..2 Cold Acceptance (`signF2_cold`, `chkS_cold`, `pickU_cold`, `accS_cold`, `accExit_ht_cold`) -/

theorem signF2_cold (s : MachineState) (hpc : s.pc = ad bS 69) :
    ∃ t, StpM M_vm coldSignImage bS 2 71 [.x8, .x27] s t ∧
      t.getReg .x8 = 2#64 ∧
      t.getReg .x27 = 2#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  have hsub : CodeAt coldSignImage (ad bS 69) (Top.bS 69 2) := by
    have h := srCold_sign.search.sub 69 2 (by decide) (by decide)
    rwa [show (CODE_SG_ms_search.drop 69).take 2 = Top.bS 69 2 by decide] at h
  refine ⟨_, ⟨symRun_msteps_reloc (M := M_vm) kF2 rfl hsub s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    rfl, rfl, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kF2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

/-- Hybrid twin check for HT Trees 0..2 (word 69 to 82 or 116) in `SG_CB_REGS`, using native `NAT_CODE_sort`. -/
theorem chkS_hyb (J : GJ T U c β N k tl tr) (hfew : T.few = false) (hM : TabM M_vm T)
    {l r : PSt} {st : Nat} {q : List (Nat × Nat)} {s : MachineState} (hpc : s.pc = ad bS 69)
    (E : Env T s) (e9 : s.getReg .x9 = BitVec.ofNat 64 T.tb)
    (la : LazyAt T s (.join β N tl tr) 1 0 (.join [] l r st q)) (el : Even tl l) (er : Even tr r) :
    HybRunAt SG_CB_REGS s (pure ()) (42 + 24 * (twCOf sCHyb T (2 * T.tip0 - 2) 2 + 6 * T.tip0))
      (fun u _ ch =>
        ch.cycles ≤ 42 + 21 * (twCOf sCHyb T (2 * T.tip0 - 2) 2 + 6 * T.tip0) ∧
        ch.blocks = 0 ∧ ch.calls = 0 ∧
        Env T u ∧ LazyAt T u (.join β N tl tr) 1 0 (.join [] l r st q) ∧
        RegsPreserved allClob s u ∧ MemEqOutside (RetryWr T) s u ∧ Top.KM s u ∧
        (u.pc = ad bS 82 ∧ (l.twins || r.twins) = false ∨ u.pc = ad bS 116 ∧ (l.twins || r.twins) = true)) := by
  have h4 := J.h4
  have f := J.f
  have fl := f.2.2.2.2.2.1
  have fr := f.2.2.2.2.2.2
  obtain ⟨s1, h1, a8, a27, m1⟩ := signF2_cold s hpc
  have E1 : Env T s1 := Env.out (rs := []) E J.g.ok (fun q hq => h1.regs q (by revert q; decide)) (fun a _ => m1 a) (by simp) (by simp)
  have la1 : LazyAt T s1 (.join β N tl tr) 1 0 (.join [] l r st q) := LazyAt.frameZ J.g.ok f le_rfl (fun _ _ _ _ _ => m1 _) la
  have sm : Small T (.join [] l r st q) := fun j es hj j1 => by
    rcases hj with ⟨rfl, -⟩ | h | h
    · exact absurd rfl j1
    · exact small_of fl (by decide) el h
    · exact small_of fr (by decide) er h
  have htw := Top.twSI (I := SimImpl.hybAt SG_CB_REGS (Or.inr rfl)) (srCold_sign.walkCold hfew)
    (sortOps_hybAt SG_CB_REGS (Or.inr rfl)) J.g.ok hM J.lim J.f sm (2 * T.tip0 - 3) (i := 2)
    (by omega) le_rfl E1 la1 ⟨a8, (h1.keep .x9).trans e9, a27⟩ h1.pc rfl
  have htw_bd : twCOf sCHyb T (2 * T.tip0 - 3 + 1) 2 + 3 * (2 * T.tip0 - 3 + 1) ≤
      twCOf sCHyb T (2 * T.tip0 - 2) 2 + 6 * T.tip0 := by
    rw [show 2 * T.tip0 - 3 + 1 = 2 * T.tip0 - 2 by omega]; omega
  have hstep := HybRunAt.steps_then (Or.inr rfl) (msteps_coldSignImage_to_coldSteps h1.run)
    (htw.conseq (m₂ := 24 * (twCOf sCHyb T (2 * T.tip0 - 2) 2 + 6 * T.tip0)) (by omega) fun u _ ch h _ => h)
  have tw : (l.twins || r.twins) = false ↔ ∀ j es, AtE (.join [] l r st q) 1 j es → j ≠ 1 → (es.map PEnt.v).Nodup := by
    rw [Bool.or_eq_false_iff, twins_iff l 2, twins_iff r 3]
    constructor
    · rintro ⟨x1, x2⟩ j es (⟨rfl, -⟩ | h | h) j1
      exacts [absurd rfl j1, x1 j es h, x2 j es h]
    · refine fun x => ⟨fun j es h => x j es (.inr (.inl h)) ?_, fun j es h => x j es (.inr (.inr h)) ?_⟩
      · have := (AtE.nd fl la.2.2.2.2.2.1 h).1; omega
      · have := (AtE.nd fr la.2.2.2.2.2.2 h).1; omega
  refine hstep.conseq (by omega) fun u _ ch ⟨c0, c', _, hc0, hb0, hcl0, ⟨cg, ⟨hcy, hbl, hcl, E2, la2, g2, ⟨o2, km⟩, res⟩, hok⟩, _, hceq⟩ _ => ?_
  subst hceq
  have o2' : MemEqOutside (RetryWr T) s1 u := out_sub o2 (by
    have : RETRY_END = 0x610000 := rfl
    have : MS_SA = 0x146000 := rfl
    have : MS_HN = 0x172000 := rfl
    have : MS_SB = 0x58c000 := rfl
    simp only [Top.twWr, RetryWr, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]
    omega)
  have hch_bl : c'.blocks = 0 := hok.2.2.2.2.2.1.trans hbl
  have hch_cl : c'.calls = 0 := hok.2.2.2.2.2.2.trans hcl
  have hch_cy : c'.cycles ≤ 21 * (twCOf sCHyb T (2 * T.tip0 - 2) 2 + 6 * T.tip0) := by
    have := hok.2.2.2.2.1
    omega
  refine ⟨by simp [ExecCost.add]; omega, by simp [ExecCost.add, hb0, hch_bl], by simp [ExecCost.add, hcl0, hch_cl],
    E2, la2, h1.regs.trans g2 (by decide) (by decide),
    fun a ha => (o2' a ha).trans (m1 a), fun a x1 x2 => (km a x1 x2).trans (m1 _), ?_⟩
  rcases res with ⟨pu, nd⟩ | ⟨pu, j, es, j1, hj, nd⟩
  · exact .inl ⟨pu, tw.2 fun j es hj j1 => by obtain ⟨x1, x2, -⟩ := AtE.nd f la hj; exact nd j (by omega) x2 es hj⟩
  · refine .inr ⟨pu, ?_⟩
    by_contra h
    exact nd (tw.1 (by simpa using h) j es hj j1)

/-- Cold tree selection for HT Trees 0..2 (word 82 to 346, state 1). -/
theorem pickU_cold (J : GJ T U c β N k tl tr) (hfew : T.few = false) (hM : TabM M_vm T)
    (hF_safe : T.F + 144 ≤ VM_LO ∨ VM_HI ≤ T.F) (htb_safe : T.tb + 32 ≤ VM_LO ∨ VM_HI ≤ T.tb)
    {l r : PSt} {x1 x2 : Nat} {a : BitVec 256} {ds : List Nat} {s : MachineState}
    (hpc : s.pc = ad bS 82) (f : Flg T s) (w : ub s 144 = 1#64)
    (P : PSrc T c tl tr (k - 1) l r x1 x2 s)
    (w1 : gm s (T.hp + 88) = BitVec.ofNat 64 x1) (w2 : gm s (T.hp + 120) = BitVec.ofNat 64 x2)
    (hd : decodeHWotsTarget U.y U.cr a = some ds) (hw : WDigs s ds (htL U.y)) :
    ∃ u n' k', n' ≤ k' ∧ k' ≤ 80 * T.tip0 ∧ ColdSteps s n' k' u ∧
      FinU T U tl tr s u (some ((l.pick x1, r.pick x2), a)) := by
  have h1 := J.g.nums; have h2 := J.g.hp; have h4 := J.h4
  have hB : UB = 0x4900 := rfl
  obtain ⟨t, m, e9⟩ := mvClean_cold J.g.ok f hpc hF_safe htb_safe w
  obtain ⟨k0, hk0, q0⟩ := m.run
  have E := mvCold_env J.g m f.env
  obtain ⟨u, n', k', b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ :=
    Top.pickS1M (srCold_sign.walkCold hfew) J.g.ok hM J.g.tb
      (PSrc.out J.g.ok P m.mem (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; omega))
      E e9 ((mv_keep m.mem _ (by omega)).trans w1) ((mv_keep m.mem _ (by omega)).trans w2) m.pc
  refine ⟨u, _, _, ?_, ?_, q0.trans (msteps_coldSignImage_to_coldSteps b3),
    b4, b5.trans E.sp, (mvCold_all m).trans b7 (fun _ h => h) (fun _ h => h),
    (mv_RU m.mem).trans (pk_RU b8), b6, ⟨P.wl.pick P.h1, P.wr.pick P.h2⟩, b9, b10, ds, hd, ?_⟩
  · omega
  · omega
  · exact digs_keep J.g.up.y.2 b8 (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; omega)
      (digs_keep J.g.up.y.2 m.mem (by simp) hw)

/-- Hybrid acceptance for HT Trees 0..2 (word 69 to 346, state 1) in `SG_CB_REGS`. -/
theorem accS_hyb (J : GJ T U c β N k tl tr) (hfew : T.few = false) (hM : TabM M_vm T)
    (hF_safe : T.F + 144 ≤ VM_LO ∨ VM_HI ≤ T.F) (htb_safe : T.tb + 32 ≤ VM_LO ∨ VM_HI ≤ T.tb)
    {l r : PSt} {st : Nat} {q : List (Nat × Nat)} {p : Nat × Nat} {a : BitVec 256} {ds : List Nat}
    {s : MachineState} (hpc : s.pc = ad bS 69) (f : Flg T s)
    (e9 : s.getReg .x9 = BitVec.ofNat 64 T.tb)
    (la : LazyAt T s (.join β N tl tr) 1 0 (.join [] l r st q))
    (el : Even tl l) (er : Even tr r) (wl : Wf tl l) (wr : Wf tr r) (hp : p ∈ q)
    (w : ub s 144 = 1#64) (w1 : gm s (T.hp + 88) = BitVec.ofNat 64 p.1)
    (w2 : gm s (T.hp + 120) = BitVec.ofNat 64 p.2)
    (hd : decodeHWotsTarget U.y U.cr a = some ds) (hw : WDigs s ds (htL U.y)) :
    HybRunAt SG_CB_REGS s (pure ())
      ((42 + 24 * (twCOf sCHyb T (2 * T.tip0 - 2) 2 + 6 * T.tip0)) + 21 * (80 * T.tip0))
      (fun u _ ch =>
        ch.cycles ≤ 42 + 21 * (twCOf sCHyb T (2 * T.tip0 - 2) 2 + 86 * T.tip0) ∧
        ch.blocks = 0 ∧ ch.calls = 0 ∧
        FinU T U tl tr s u (if l.twins || r.twins then none else some ((l.pick p.1, r.pick p.2), a))) := by
  have h1 := J.g.nums; have h2 := J.g.hp; have h3 := J.g.F; have h4 := J.h4
  have hB : UB = 0x4900 := rfl
  refine (chkS_hyb J hfew hM hpc f.env e9 la el er).then_steps_var (Or.inr rfl) (M := 80 * T.tip0) ?_
  rintro t _ c ⟨hcy, hbl, hcl, E, la2, g, o, -, res⟩ _
  have F : Flg T t := ⟨E, (wr_keep J o _ (by omega)).trans f.tb, f.fl⟩
  have w' : ub t 144 = 1#64 := (wr_keep J o _ (by omega)).trans w
  rcases res with ⟨pc, tw⟩ | ⟨pc, tw⟩
  · obtain ⟨-, -, -, -, l5, l6, l7⟩ := la2
    obtain ⟨p1, p2⟩ := l5 p hp
    obtain ⟨u, n', k', c1, c2, c3, c4⟩ := pickU_cold J hfew hM hF_safe htb_safe pc F w'
      ⟨J.f.2.2.2.2.2.1, J.f.2.2.2.2.2.2, wl, wr, p1, p2, LazyAt.ent l6, LazyAt.ent l7⟩
      ((wr_keep J o _ (by omega)).trans w1) ((wr_keep J o _ (by omega)).trans w2) hd
      (digs_keep J.g.up.y.2 o (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega) hw)
    rw [tw]
    exact ⟨n', k', u, by omega, c3, fun hk hc hkle hcle =>
      ⟨by simp [ExecCost.add]; omega, by simp [ExecCost.add, hbl], by simp [ExecCost.add, hcl], c4.of g (wr_RU o)⟩⟩
  · obtain ⟨u, m, e, -, -⟩ := mvStop_cold J.g.ok F pc hF_safe htb_safe
    obtain ⟨k0, hk0, q0⟩ := m.run
    rw [tw]
    exact ⟨k0, k0, u, by omega, q0, fun hk hc hkle hcle =>
      ⟨by simp [ExecCost.add]; omega, by simp [ExecCost.add, hbl], by simp [ExecCost.add, hcl],
       (⟨m.pc, (mvCold_env J.g m E).sp, mvCold_all m, mv_RU m.mem, e⟩ : FinU T U tl tr t u none).of g (wr_RU o)⟩⟩

/-- Hybrid acceptance + epilogue for HT Trees 0..2 (word 69 → `*(T.F) &&& ~~~1#64`, e.g. `SG_CB_EXIT_PC`). -/
theorem accExit_ht_hyb (J : GJ T U c β N k tl tr) (hfew : T.few = false) (hM : TabM M_vm T)
    (hF_safe : T.F + 144 ≤ VM_LO ∨ VM_HI ≤ T.F) (htb_safe : T.tb + 32 ≤ VM_LO ∨ VM_HI ≤ T.tb)
    {l r : PSt} {st : Nat} {q : List (Nat × Nat)} {p : Nat × Nat} {a : BitVec 256} {ds : List Nat}
    {s : MachineState} (hpc : s.pc = ad bS 69) (f : Flg T s)
    (e9 : s.getReg .x9 = BitVec.ofNat 64 T.tb)
    (la : LazyAt T s (.join β N tl tr) 1 0 (.join [] l r st q))
    (el : Even tl l) (er : Even tr r) (wl : Wf tl l) (wr : Wf tr r) (hp : p ∈ q)
    (w : ub s 144 = 1#64) (w1 : gm s (T.hp + 88) = BitVec.ofNat 64 p.1)
    (w2 : gm s (T.hp + 120) = BitVec.ofNat 64 p.2)
    (hd : decodeHWotsTarget U.y U.cr a = some ds) (hw : WDigs s ds (htL U.y)) :
    let y := if l.twins || r.twins then none else some ((l.pick p.1, r.pick p.2), a)
    HybRunAt SG_CB_REGS s (pure ())
      (((42 + 24 * (twCOf sCHyb T (2 * T.tip0 - 2) 2 + 6 * T.tip0)) + 21 * (80 * T.tip0)) + 21 * 15)
      (fun v _ ch =>
        ch.cycles ≤ 357 + 21 * (twCOf sCHyb T (2 * T.tip0 - 2) 2 + 86 * T.tip0) ∧
        ch.blocks = 0 ∧ ch.calls = 0 ∧
        v.pc = s.getMem (BitVec.ofNat 64 T.F) &&& ~~~1#64 ∧
        v.getReg .x2 = BitVec.ofNat 64 (T.F + 144) ∧
        MemEqOutside (RU T) s v ∧
        match y with
        | none => v.getReg .x10 = 0#64
        | some ((t1, t2), ans) => v.getReg .x10 = 1#64 ∧ FitPair (.join 0 0 tl tr) (t1, t2) ∧
            VTAt v (BitVec.ofNat 64 T.hp) t1 2 ∧ VTAt v (BitVec.ofNat 64 T.hp) t2 3 ∧
            ∃ ds', decodeHWotsTarget U.y U.cr ans = some ds' ∧ WDigs v ds' (htL U.y)) := by
  intro y
  have h1 := J.g.nums; have h2 := J.g.hp; have hF := J.g.ok.F
  have hB : UB = 0x4900 := rfl; have hR : RETRY_END = 0x610000 := rfl
  have hMem : MEMORY_BYTES = 2 ^ 24 := rfl
  refine (accS_hyb J hfew hM hF_safe htb_safe hpc f e9 la el er wl wr hp w w1 w2 hd hw).then_steps_var (Or.inr rfl) (M := 15) ?_
  rintro u _ c ⟨hcy, hbl, hcl, fin⟩ _
  obtain ⟨v, qv, pv, spv, x10v, mv⟩ := epilogue_cold hF.1 (by omega) hF_safe fin.pc fin.sp
  have hmemF : u.getMem (BitVec.ofNat 64 T.F) = s.getMem (BitVec.ofNat 64 T.F) := by
    apply fin.mem
    intro r hr
    rw [tn (by omega)]
    simp only [RU, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  refine ⟨15, 15, v, le_rfl, qv, fun hk hc hkle hcle => ?_⟩
  refine ⟨by simp [ExecCost.add]; omega, by simp [ExecCost.add, hbl], by simp [ExecCost.add, hcl],
    pv.trans (by rw [hmemF]), spv, fun a ha => (mv a).trans (fin.mem a ha), ?_⟩
  have hvt : ∀ {x : VT} {i : Nat}, VTAt u (BitVec.ofNat 64 T.hp) x i → VTAt v (BitVec.ofNat 64 T.hp) x i := by
    intro x; induction x with
    | low _ _ _ => intro i h; simpa only [VTAt, NodeAt, mv] using h
    | up _ _ _ _ ih1 ih2 => intro i h; exact ⟨by simpa only [NodeAt, mv] using h.1, ih1 h.2.1, ih2 h.2.2⟩
  have hres := fin.res
  dsimp only [y]
  cases htw : (l.twins || r.twins) with
  | true =>
    rw [htw] at hres
    exact x10v.trans hres
  | false =>
    rw [htw] at hres
    obtain ⟨r10, hfp, vt1, vt2, ds', hds', hw'⟩ := hres
    exact ⟨x10v.trans r10, hfp, hvt vt1, hvt vt2, ds', hds', fun j hj => by simpa only [WDigs, mv] using hw' j hj⟩

/-! #### FTS Tree F Cold Acceptance (`ftsScan_check_cold`, `ftsSelect_clean_cold`, `ftsAccept_cold`, `accExit_fts_cold`) -/

section FtsCold

open ShrincsGolfCandidate.S2769.Machine.Sr.UO.Guard
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

private theorem coldSearch101 : CodeAt1 coldSignImage bS (CODE_ms_search.take 101) := by
  have h := srCold_sign.search.take 101
  rwa [show CODE_SG_ms_search.take 101 = CODE_ms_search.take 101 by decide] at h

private theorem ftsGeo_entry_safe {eb i m j : Nat} (g : Scan.Geo eb i m) (hj : j < m) :
    safeAccessValid (W (eb + 24 * j)) 8 = true ∧
    safeAccessValid (W (eb + 24 * j) + 8#64) 8 = true ∧
    safeAccessValid (W (eb + 24 * j) + 16#64) 8 = true ∧
    safeAccessValid (W (Guard.slot i j) + 24#64) 8 = true := by
  obtain ⟨a, b, c, d⟩ := g
  have hvm : VM_LO = 0xfd0000 := rfl
  simp only [W, ad8, Guard.slot]
  refine ⟨avSafe_lo (by omega) (by omega), avSafe_lo (by omega) (by omega),
    avSafe_lo (by omega) (by omega), avSafe_lo (by omega) (by omega)⟩

private theorem ftsScan_test_cold {s : MachineState} {eb i j k m : Nat}
    (g : Scan.Geo eb i m) (hj : j < m) (hk : k < m) (lt : j < k)
    (p : s.pc = Scan.pc 147) (x11 : s.getReg .x11 = W (Guard.slot i k))
    (x13 : s.getReg .x13 = W (eb + 24 * j)) (x14 : s.getReg .x14 = W (eb + 24 * k)) :
    ∃ t n, n ≤ 13 ∧ ColdSteps s n n t ∧ t.pc = Scan.pc 160 ∧
      RegsPreserved [.x5, .x17] s t ∧ MemEqOutside (Scan.area eb m) s t ∧
      Scan.Check s t (¬ Scan.Match s) := by
  obtain ⟨o1, o2, o3, o4⟩ := ftsGeo_entry_safe g hk
  have o5 := (ftsGeo_entry_safe g hj).2.2.1
  rw [← x14] at o1 o2 o3
  rw [← x11] at o4
  rw [← x13] at o5
  have a := symRun_cold_sound Scan.b147 (CodeAt.sub codeAt_SG_ms_f 147 2 (by decide)) s p (by
    simp only [Result.obligsSafe, Scan.b147.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact o1)
  let t := Scan.b147.res.toState s
  have p1 : t.pc = if s.getMem (s.getReg .x14) = s.getReg .x28 then Scan.pc 149 else Scan.pc 160 := by
    simp [t, Result.toState_pc, Scan.b147.res, E.eval, CmpOp.eval, Scan.pc, ad]; rfl
  by_cases a1 : s.getMem (s.getReg .x14) = s.getReg .x28
  case neg =>
    exact ⟨t, 2, by decide, a, by rw [p1, if_neg a1], by intro r hr; cases r <;> first | rfl | simp at hr,
      fun _ _ => rfl, ⟨by simp [Scan.Match, a1]; rfl, fun _ _ => rfl⟩⟩
  rw [if_pos a1] at p1
  have b := symRun_cold_sound Scan.b149 (CodeAt.sub codeAt_SG_ms_f 149 2 (by decide)) t p1 (by
    simp only [Result.obligsSafe, Scan.b149.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval]; exact o2)
  let u := Scan.b149.res.toState t
  have p2 : u.pc = if s.getMem (s.getReg .x14 + 8#64) = s.getReg .x29 then Scan.pc 151 else Scan.pc 160 := by
    simp [u, Result.toState_pc, Scan.b149.res, E.eval, CmpOp.eval, Scan.pc, ad]; rfl
  by_cases a2 : s.getMem (s.getReg .x14 + 8#64) = s.getReg .x29
  case neg =>
    exact ⟨u, 4, by decide, a.trans b, by rw [p2, if_neg a2], by intro r hr; cases r <;> first | rfl | simp at hr,
      fun _ _ => rfl, ⟨by simp [Scan.Match, a2]; rfl, fun _ _ => rfl⟩⟩
  rw [if_pos a2] at p2
  have c := symRun_cold_sound Scan.b151 (CodeAt.sub codeAt_SG_ms_f 151 2 (by decide)) u p2 (by
    simp only [Result.obligsSafe, Scan.b151.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval]; exact o4)
  let v := Scan.b151.res.toState u
  have p3 : v.pc = if s.getMem (s.getReg .x11 + 24#64) = s.getReg .x30 then Scan.pc 153 else Scan.pc 160 := by
    simp [v, Result.toState_pc, Scan.b151.res, E.eval, CmpOp.eval, Scan.pc, ad]; rfl
  by_cases a3 : s.getMem (s.getReg .x11 + 24#64) = s.getReg .x30
  case neg =>
    exact ⟨v, 6, by decide, (a.trans b).trans c, by rw [p3, if_neg a3], by intro r hr; cases r <;> first | rfl | simp at hr,
      fun _ _ => rfl, ⟨by simp [Scan.Match, a3]; rfl, fun _ _ => rfl⟩⟩
  rw [if_pos a3] at p3
  have d := symRun_cold_sound Scan.b153 (CodeAt.sub codeAt_SG_ms_f 153 7 (by decide)) v p3 (by
    simp only [Result.obligsSafe, Scan.b153.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval]
    refine ⟨?_, o3, o5⟩
    change s.getReg .x14 + 16#64 ≠ s.getReg .x13 + 16#64
    have := g.hi
    rw [x14, x13, W, ad8, ad8]
    exact ofN_ne (by omega) (by omega) (by omega))
  have e : (Scan.b153.res.toState v).getReg .x17 = 1#64 := rfl
  refine ⟨_, 13, le_rfl, ((a.trans b).trans c).trans d, rfl, ?_, ?_, ⟨?_, fun h => absurd (e.symm.trans h) (by decide)⟩⟩
  · intro r hr; cases r <;> first | rfl | simp at hr
  · intro z hz
    have ne := hz (eb, eb + 24 * m) (by simp [Scan.area])
    dsimp only at ne
    have := g.hi
    have v14 : v.getReg .x14 = W (eb + 24 * k) := x14
    have v13 : v.getReg .x13 = W (eb + 24 * j) := x13
    have n1 : z ≠ W (eb + 24 * k + 16) := by intro h; rw [h, tn (by unfold MEMORY_BYTES; omega)] at ne; omega
    have n2 : z ≠ W (eb + 24 * j + 16) := by intro h; rw [h, tn (by unfold MEMORY_BYTES; omega)] at ne; omega
    simp only [Result.toState_getMem, Scan.b153.res, memEval, Addr.eval, E.eval, v14, v13, W, ad8, if_neg n1, if_neg n2]
    rfl
  · rw [e]; simp [Scan.Match, a1, a2, a3]

private theorem ftsScan_bump_cold {s : MachineState} {eb i k m : Nat}
    (g : Scan.Geo eb i m) (hk : k < m) (p : s.pc = Scan.pc 160)
    (x11 : s.getReg .x11 = W (Guard.slot i k)) (x12 : s.getReg .x12 = W (Guard.slot i m))
    (x14 : s.getReg .x14 = W (eb + 24 * k)) :
    ∃ t, ColdSteps s 3 3 t ∧ t.pc = (if k + 1 < m then Scan.pc 147 else Scan.pc 163) ∧
      t.getReg .x11 = W (Guard.slot i (k + 1)) ∧ t.getReg .x14 = W (eb + 24 * (k + 1)) ∧
      RegsPreserved [.x11, .x14] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨_, _, hi, hm⟩ := g
  have add : s.getReg .x11 + 32#64 = W (Guard.slot i (k + 1)) := by rw [x11, W, ad8]; congr 1
  have lt : (s.getReg .x11 + 32#64).ult (s.getReg .x12) = true ↔ k + 1 < m := by
    rw [add, x12, BitVec.ult, tn (by unfold Guard.slot MEMORY_BYTES; omega), tn (by unfold Guard.slot MEMORY_BYTES; omega),
      decide_eq_true_eq]
    unfold Guard.slot; omega
  refine ⟨_, symRun_cold_sound Scan.b160 (CodeAt.sub codeAt_SG_ms_f 160 3 (by decide)) s p trivial,
    ?_, ?_, ?_, SymState.regsPreserved rfl s _, fun _ => rfl⟩
  · simp only [Result.toState_pc, Scan.b160.res, E.eval, BinOp.eval, CmpOp.eval, lt]; rfl
  · exact add
  · change s.getReg .x14 + 24#64 = _; rw [x14, W, ad8]; congr 1

private theorem ftsScan_one_cold {s : MachineState} {eb i j k : Nat} {es : List PEnt}
    (g : Scan.Geo eb i es.length) (h : Scan.Inner s eb i j k es)
    (lt : j < k) (hk : k < es.length) (p : s.pc = Scan.pc 147) :
    ∃ t n, n ≤ 16 ∧ ColdSteps s n n t ∧ t.pc = (if k + 1 < es.length then Scan.pc 147 else Scan.pc 163) ∧
      Scan.Inner t eb i j (k + 1) es ∧ RegsPreserved Scan.loopRegs s t ∧ MemEqOutside (Scan.area eb es.length) s t ∧
      Scan.Check s t ((es.getD k default).v ≠ (es.getD j default).v) := by
  obtain ⟨v, n, hn, ra, pa, regsa, out, ch⟩ := ftsScan_test_cold g (by omega : j < es.length) hk lt p h.cur h.ptr h.other
  obtain ⟨t, b, pt, x11, x14, r, m⟩ := ftsScan_bump_cold g hk pa
    ((regsa .x11 (by decide)).trans h.cur) ((regsa .x12 (by decide)).trans h.stop)
    ((regsa .x14 (by decide)).trans h.other)
  have regs : RegsPreserved Scan.loopRegs s t := regsa.trans r (by decide) (by decide)
  have flag : t.getReg .x17 = 0#64 ↔ s.getReg .x17 = 0#64 ∧ ¬ Scan.Match s := by
    rw [r _ (by decide), ch.iff]
  have keep : ∀ z, t.getReg .x17 = 0#64 → t.getMem z = s.getMem z := fun z hz =>
    (m z).trans (ch.same ((r _ (by decide)).symm.trans hz) z)
  have rd : Scan.Read t eb i es := ⟨fun ht =>
    (h.toRead.keep (fun z => keep z ht) (fun _ => (flag.mp ht).1)).entries ht⟩
  refine ⟨t, _, by omega, ra.trans b, pt, ⟨rd, (regs _ (by decide)).trans h.ptr,
    (regs _ (by decide)).trans h.pos, (regs _ (by decide)).trans h.stop, x11, x14, ?_⟩, regs,
    fun z hz => (m z).trans (out z hz), ⟨flag.trans (and_congr_right ?_), fun h z => keep z h⟩⟩
  · intro ht
    rw [regs .x28 (by decide), regs .x29 (by decide), regs .x30 (by decide), keep _ ht, keep _ ht, keep _ ht]
    exact h.val (flag.mp ht).1
  · intro hs
    obtain ⟨a, b, c⟩ := h.val hs
    rw [Scan.Match, h.other, h.cur, a, b, c, W, ad8, ad8]
    exact not_congr (twin_iff (h.entries hs k hk) (h.entries hs j (by omega)))

private theorem ftsScan_inner_cold {eb i : Nat} {es : List PEnt} (g : Scan.Geo eb i es.length) :
    ∀ (n : Nat) {s : MachineState} {j k : Nat},
    k + n + 1 = es.length → j < k → Scan.Inner s eb i j k es → s.pc = Scan.pc 147 →
    ∃ t c, c ≤ 16 * (n + 1) ∧ ColdSteps s c c t ∧ t.pc = Scan.pc 163 ∧
      Scan.Inner t eb i j es.length es ∧ RegsPreserved Scan.loopRegs s t ∧ MemEqOutside (Scan.area eb es.length) s t ∧
      Scan.Check s t (Scan.NoPair es j k)
  | 0, s, j, k, h, lt, H, p => by
    obtain ⟨t, c, hc, r, q, I, R, M, C⟩ := ftsScan_one_cold g H lt (by omega) p
    rw [if_neg (by omega)] at q
    rw [show k + 1 = es.length by omega] at I
    refine ⟨t, c, hc, r, q, I, R, M, C.imp ⟨fun ne y lo hi => ?_, fun f => f k le_rfl (by omega)⟩⟩
    rwa [show y = k by omega]
  | n + 1, s, j, k, h, lt, H, p => by
    obtain ⟨t, c, hc, r, q, I, R, M, C⟩ := ftsScan_one_cold g H lt (by omega) p
    rw [if_pos (by omega)] at q
    obtain ⟨v, d, hd, r', q', I', R', M', C'⟩ := ftsScan_inner_cold g n (by omega) (by omega) I q
    refine ⟨v, _, by omega, r.trans r', q', I', R.trans R' (fun _ h => h) (fun _ h => h), M.trans M',
      (C.trans C').imp ⟨?_, fun f => ⟨f k le_rfl (by omega), fun y l r => f y (by omega) r⟩⟩⟩
    rintro ⟨ne, f⟩ y l r
    by_cases eq : y = k
    · rwa [eq]
    exact f y (by omega) r

private theorem ftsScan_first_cold {s : MachineState} {eb i j : Nat} {es : List PEnt}
    (g : Scan.Geo eb i es.length) (hj : j ≤ es.length) (H : Scan.Outer s eb i j es)
    (p : s.pc = Scan.pc 141) :
    ∃ t, ColdSteps s 2 2 t ∧ t.pc = (if j + 1 < es.length then Scan.pc 143 else Scan.pc 166) ∧
      t.getReg .x11 = W (Guard.slot i (j + 1)) ∧ RegsPreserved [.x11] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hi := g.node
  have hm := g.len
  have add : s.getReg .x10 + 32#64 = W (Guard.slot i (j + 1)) := by rw [H.pos, W, ad8]; congr 1
  have lt : (s.getReg .x10 + 32#64).ult (s.getReg .x12) = true ↔ j + 1 < es.length := by
    rw [add, H.stop, BitVec.ult, tn (by unfold Guard.slot MEMORY_BYTES; omega), tn (by unfold Guard.slot MEMORY_BYTES; omega),
      decide_eq_true_eq]
    unfold Guard.slot; omega
  refine ⟨_, symRun_cold_sound Scan.b141 (CodeAt.sub codeAt_SG_ms_f 141 2 (by decide)) s p trivial,
    ?_, add, SymState.regsPreserved rfl s _, fun _ => rfl⟩
  simp only [Result.toState_pc, Scan.b141.res, E.eval, BinOp.eval, CmpOp.eval, Bool.not_eq_true', Bool.eq_false_iff, lt, ite_not]
  rfl

private theorem ftsScan_outerStep_cold {s : MachineState} {eb i j : Nat} {es : List PEnt}
    (g : Scan.Geo eb i es.length) (hj : j + 1 < es.length) (H : Scan.Outer s eb i j es)
    (p : s.pc = Scan.pc 141) :
    ∃ t c, c ≤ 9 + 16 * (es.length - (j + 1)) ∧ ColdSteps s c c t ∧ t.pc = Scan.pc 141 ∧
      Scan.Outer t eb i (j + 1) es ∧ RegsPreserved leafClob s t ∧ MemEqOutside (Scan.area eb es.length) s t ∧
      Scan.Check s t (Scan.NoPair es j (j + 1)) := by
  obtain ⟨v, a, q, x, r, m⟩ := ftsScan_first_cold g (by omega) H p
  rw [if_pos hj] at q
  have ptr := (r _ (by decide)).trans H.ptr
  have pos := (r _ (by decide)).trans H.pos
  have z := ftsGeo_entry_safe g (by omega : j < es.length)
  have b := symRun_cold_sound Scan.b143 (CodeAt.sub codeAt_SG_ms_f 143 4 (by decide)) v q (by
    simp only [Result.obligsSafe, Scan.b143.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, ptr, pos, BitVec.add_zero]
    exact ⟨z.2.2.2, z.2.1, z.1⟩)
  let w := Scan.b143.res.toState v
  have pw : w.pc = Scan.pc 147 := rfl
  have rw' : RegsPreserved [.x11, .x14, .x28, .x29, .x30] s w :=
    r.trans (SymState.regsPreserved (clob := [.x14, .x28, .x29, .x30]) (st := Scan.b143.res.st) rfl v _) (by decide) (by decide)
  have fw : w.getReg .x17 = s.getReg .x17 := rw' _ (by decide)
  have mw : ∀ a, w.getMem a = s.getMem a := m
  have I : Scan.Inner w eb i j (j + 1) es := by
    refine ⟨H.toRead.keep mw (fun h => fw.symm.trans h), ptr, pos, (rw' _ (by decide)).trans H.stop, x, ?_, ?_⟩
    · change v.getReg .x13 + 24#64 = _; rw [ptr, W, ad8]; congr 1
    intro _
    simp only [w, Result.toState_getReg, Result.toState_getMem, Scan.b143.res, E.eval, memEval,
      RegFile.get, ptr, pos, W, ad8, BinOp.eval]
    exact ⟨trivial, trivial, trivial⟩
  obtain ⟨t, c, hc, run, pt, J, rt, mt, ct⟩ := ftsScan_inner_cold g (es.length - (j + 2)) (by omega) (by omega) I pw
  have d := symRun_cold_sound Scan.b163 (CodeAt.sub codeAt_SG_ms_f 163 3 (by decide)) t pt trivial
  have rd : RegsPreserved [.x10, .x13] t (Scan.b163.res.toState t) := SymState.regsPreserved rfl t _
  have x13 : t.getReg .x13 + 24#64 = W (eb + 24 * (j + 1)) := by rw [J.ptr, W, ad8]; congr 1
  have x10 : t.getReg .x10 + 32#64 = W (Guard.slot i (j + 1)) := by rw [J.pos, W, ad8]; congr 1
  refine ⟨_, 6 + c + 3, by omega, ((a.trans b).trans run).trans d, rfl,
    ⟨J.toRead.keep (fun _ => rfl) (fun h => h), x13, x10, J.stop⟩,
    (rw'.trans (c := leafClob) rt (by decide) (by decide)).trans rd (fun _ h => h) (by decide),
    fun z hz => (mt z hz).trans (mw z), ⟨?_, ?_⟩⟩
  · rw [← fw]; exact ct.iff
  · exact fun h z => (ct.same h z).trans (mw z)

private theorem ftsScan_outer_cold {eb i : Nat} {es : List PEnt} (g : Scan.Geo eb i es.length) :
    ∀ (n : Nat) {s : MachineState} {j : Nat},
    j + n = es.length → Scan.Outer s eb i j es → s.pc = Scan.pc 141 →
    ∃ t c, c ≤ 2 + 9 * n + 8 * n * (n - 1) ∧ ColdSteps s c c t ∧ t.pc = Scan.pc 166 ∧
      RegsPreserved leafClob s t ∧ MemEqOutside (Scan.area eb es.length) s t ∧ Scan.Check s t (Scan.Unique es j) := by
  intro n
  induction n with
  | zero =>
    intro s j h H p
    obtain ⟨t, a, q, _, r, m⟩ := ftsScan_first_cold g (by omega) H p
    rw [if_neg (by omega)] at q
    exact ⟨_, 2, by decide, a, q, r.mono (by decide), fun a _ => m a,
      ⟨by rw [r _ (by decide), and_iff_left (show Scan.Unique es j from fun x l u => by omega)], fun _ => m⟩⟩
  | succ n ih =>
    intro s j h H p
    by_cases hn : n = 0
    · obtain ⟨t, a, q, _, r, m⟩ := ftsScan_first_cold g (by omega) H p
      rw [if_neg (by omega)] at q
      have uniq : Scan.Unique es j := fun x l u y a b => by omega
      exact ⟨_, 2, by omega, a, q, r.mono (by decide), fun a _ => m a,
        ⟨by rw [r _ (by decide), and_iff_left uniq], fun _ => m⟩⟩
    obtain ⟨t, c, hc, r, q, I, R, M, C⟩ := ftsScan_outerStep_cold g (by omega) H p
    obtain ⟨v, d, hd, r', q', R', M', C'⟩ := ih (by omega) I q
    have bill : 8 * (n + 1) * (n + 1 - 1) = 8 * n * (n - 1) + 16 * n := by
      obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]; ring
    refine ⟨v, _, by omega, r.trans r', q', R.trans R' (fun _ h => h) (fun _ h => h), M.trans M',
      (C.trans C').imp ⟨?_, fun f => ⟨f j le_rfl (by omega), fun y l r => f y (by omega) r⟩⟩⟩
    rintro ⟨ne, f⟩ y l r
    by_cases eq : y = j
    · rwa [eq]
    exact f y (by omega) r

/-- Exact quadratic scan bound for FTS small-node twin scan (`8 * m^2 + 9 * m + 10`). -/
def scanC (m : Nat) : Nat := 8 * m * m + 9 * m + 10

theorem scanC_mono {m₁ m₂ : Nat} (h : m₁ ≤ m₂) : scanC m₁ ≤ scanC m₂ := by
  unfold scanC
  have := Nat.mul_le_mul h h
  simp only [Nat.mul_assoc]
  omega

/-- Host step/cycle bound for one FTS twin-check node in `SG_CB_REGS` (`NAT_CODE_sort` for `i < tip0/2`). -/
def ftsStepHostC (T : Tab) (i : Nat) : Nat :=
  if i < T.tip0 / 2 then sCStd (cc T i) + 696 else 21 * scanC (cc T i) + 567

/-- Host step/cycle bound for FTS twin-check sweep over `N` nodes starting at `i`. -/
def ftsTwHostC (T : Tab) : Nat → Nat → Nat
  | 0, _ => 0
  | N + 1, i => ftsStepHostC T i + ftsTwHostC T N (i + 1)

private theorem ftsScan_run_cold {s : MachineState} {eb i : Nat} {es : List PEnt}
    (g : Scan.Geo eb i es.length) (data : Scan.Read s eb i es) (p : s.pc = Scan.pc 134)
    (x8 : s.getReg .x8 = W i) (x13 : s.getReg .x13 = W eb)
    (x25 : s.getReg .x25 = W es.length) (zero : s.getReg .x17 = 0#64) :
    ∃ t c, c ≤ scanC es.length ∧ ColdSteps s c c t ∧ Ret s t leafClob (Scan.area eb es.length) ∧
      (t.getReg .x17 = 0#64 ↔ (es.map PEnt.v).Nodup) ∧
      (t.getReg .x17 = 0#64 → ∀ a, t.getMem a = s.getMem a) := by
  have a := symRun_cold_sound Scan.b134 (CodeAt.sub codeAt_SG_ms_f 134 7 (by decide)) s p trivial
  let v := Scan.b134.res.toState s
  have rv : RegsPreserved leafClob s v := SymState.regsPreserved rfl s _
  have mv : ∀ a, v.getMem a = s.getMem a := fun _ => rfl
  have sc : ∀ a n : Nat, W a <<< n = W (a * 2 ^ n) := by
    intro a n
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]
  have x10 : v.getReg .x10 = W (Guard.slot i 0) := by
    change (s.getReg .x8 <<< 10) + 0x640000#64 = _
    rw [x8, sc, ad8]; apply congrArg W; unfold Guard.slot; omega
  have x12 : v.getReg .x12 = W (Guard.slot i es.length) := by
    change (s.getReg .x8 <<< 10) + 0x640000#64 + (s.getReg .x25 <<< 5) = _
    rw [x8, x25, sc, sc, ad8, ad8]; apply congrArg W; unfold Guard.slot; omega
  have O : Scan.Outer v eb i 0 es := ⟨data.keep mv (fun h => h), x13, x10, x12⟩
  obtain ⟨t, c, hc, r, q, R, M, C⟩ := ftsScan_outer_cold g es.length (by omega) O rfl
  have z := symRun_cold_sound Scan.b166 (CodeAt.sub codeAt_SG_ms_f 166 1 (by decide)) t q trivial
  have hsub : 8 * es.length * (es.length - 1) ≤ 8 * es.length * es.length :=
    Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have reg := rv.trans (c := leafClob) R (fun _ h => h) (fun _ h => h)
  refine ⟨_, 7 + c + 1, by unfold scanC; omega, (a.trans r).trans z, ⟨?_, ?_, fun x hx => (M x hx).trans (mv x)⟩,
    ?_, fun h x => (C.same h x).trans (mv x)⟩
  · simp only [Result.toState_pc, Scan.b166.res, E.eval, BinOp.eval, reg .x1 (by decide)]; rfl
  · exact reg.trans (SymState.regsPreserved (clob := []) (st := Scan.b166.res.st) rfl t _) (fun _ h => h) (by decide)
  · change t.getReg .x17 = 0#64 ↔ _
    rw [C.iff, Scan.unique_iff, show v.getReg .x17 = 0#64 from zero, and_iff_right rfl]

private theorem ftsScan_sorted_hyb {T : Tab} {s : MachineState} {i : Nat} {es : List PEnt}
    (ht : TabOK T) (lim : Lim T) (h : Scan.ListAt T s i es) (hi : i < T.tip0 / 2)
    (p : s.pc = ad (ad bS 495) 6)
    (x10 : s.getReg .x10 = W MS_SA) (x11 : s.getReg .x11 = W MS_SB)
    (x13 : s.getReg .x13 = W (T.eb i)) (x17 : s.getReg .x17 = 0#64)
    (x25 : s.getReg .x25 = W es.length) :
    HybRunAt SG_CB_REGS s (pure ()) (sCStd (cc T i) + 66) (fun t _ ch =>
      ch.cycles ≤ sCStd (cc T i) + 48 ∧ ch.blocks = 0 ∧ ch.calls = 0 ∧
      Ret s t leafClob ((T.eb i, T.eb i + 24 * es.length) :: Scan.arrays) ∧
      (t.getReg .x17 = 0#64 ↔ (es.map PEnt.v).Nodup) ∧ (t.getReg .x17 = 0#64 → Scan.Stable s t)) := by
  classical
  have size := h.small.trans (cc_le ht lim h.nd).2
  have hi' := h.room
  obtain ⟨al, lo, up⟩ := (ht.eb _ h.nd).2
  have gM : GeoM M_vm MS_SA MS_SB (T.eb i) es.length :=
    geoM_of_lo loM_vm (by unfold MS_SA; omega) (by unfold MS_SB; omega) (by have : srEntHi = 5816320 := rfl; omega)
  have hrun := hyb_sort_at (Or.inr rfl) s (sort_geo ht h.nd h.room size).1 gM p x25 x10 x11 x13 x17
  have hmono := sCStd_mono h.small
  refine hrun.conseq (by omega) fun t _ ch ⟨_, hcy, hbl, hcl, t17, tE, tp, tr, tm⟩ _ => ?_
  have iff : t.getReg .x17 = 0#64 ↔ (es.map PEnt.v).Nodup := by
    rw [t17, nodup_iff]
    split_ifs with d
    · obtain ⟨j, hj, y⟩ := d
      exact iff_of_false (by decide) (fun f => f j hj ((dup_iff (h.entries hi) hj).mp y))
    · exact iff_of_true rfl fun j hj tj => d ⟨j, hj, (dup_iff (h.entries hi) hj).mpr tj⟩
  refine ⟨by omega, hbl, hcl, ⟨tp, tr, ?_⟩, iff, ?_⟩
  · apply out_sub tm
    simp only [Scan.arrays, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      exists_eq_or_imp, exists_eq_left, MS_SA, MS_SB, MS_HN]
    omega
  intro z a ha rg
  by_cases mid : T.eb i ≤ a ∧ a < T.eb i + 24 * es.length
  · let j := (a - T.eb i) / 24
    have hj : j < es.length := by unfold j; omega
    obtain ⟨l, r, w⟩ := tE j hj
    rw [if_neg (fun d => (nodup_iff es).mp (iff.mp z) j hj ((dup_iff (h.entries hi) hj).mp d))] at w
    have cases' : a = T.eb i + 24 * j ∨ a = T.eb i + 24 * j + 8 ∨ a = T.eb i + 24 * j + 16 := by unfold j; omega
    rcases cases' with eq | eq | eq <;> rw [eq] <;> assumption
  exact out_at tm (by unfold MEMORY_BYTES; omega)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, MS_SA, MS_SB]; omega)

private theorem ftsScan_dispatch_cold {s : MachineState} {i tips : Nat}
    (hi : i < 512) (ht : tips ≤ 256)
    (p : s.pc = ad (ad bS 495) 2) (sp : safeAccessValid (s.getReg .x2 + 120#64) 8 = true)
    (flag : s.getReg .x23 = 127#64) (x8 : s.getReg .x8 = W i) (x20 : s.getReg .x20 = W tips) :
    ∃ t, ColdSteps s 6 6 t ∧ t.pc = (if i < tips / 2 then Scan.pc 167 else Scan.pc 134) ∧
      t.getReg .x1 = s.getMem (s.getReg .x2 + 120#64) ∧ t.getReg .x17 = 0#64 ∧
      RegsPreserved [.x1, .x5, .x17] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have a := symRun_cold_sound Scan.restore (CodeAt.sub srAtU.twins 2 1 (by decide)) s p (by
    simp only [Result.obligsSafe, Scan.restore.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval]; exact sp)
  let t := Scan.restore.res.toState s
  have b := symRun_cold_sound Scan.jump498 (CodeAt.sub srAtU.twins 3 1 (by decide)) t rfl trivial
  let v := Scan.jump498.res.toState t
  have c := symRun_cold_sound Scan.b130 (CodeAt.sub codeAt_SG_ms_f 130 2 (by decide)) v rfl trivial
  let w := Scan.b130.res.toState v
  have pw : w.pc = Scan.pc 132 := by
    have := show v.getReg .x23 = 127#64 from flag
    simp only [w, Result.toState_pc, Scan.b130.res, E.eval, CmpOp.eval, this]; rfl
  have d := symRun_cold_sound Scan.b132 (CodeAt.sub codeAt_SG_ms_f 132 2 (by decide)) w pw trivial
  refine ⟨_, ((a.trans b).trans c).trans d, ?_, rfl, rfl, ?_, fun _ => rfl⟩
  · have x : w.getReg .x8 = W i := x8
    have y : w.getReg .x20 = W tips := x20
    simp only [Result.toState_pc, Scan.b132.res, E.eval, BinOp.eval, CmpOp.eval, x, y, BitVec.ult,
      BitVec.toNat_ushiftRight, BitVec.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow, W,
      bv_ofNat_toNat_of_lt (show i < 2 ^ 64 by omega),
      bv_ofNat_toNat_of_lt (show tips < 2 ^ 64 by omega), decide_eq_true_eq]
    rfl
  · intro r hr; cases r <;> first | rfl | simp at hr

private theorem ftsScan_checked_hyb {T : Tab} {u pos i : Nat} {s : MachineState} {es : List PEnt}
    (tbl : Table T u pos) (ht : TabOK T) (lim : Lim T) (h : Scan.ListAt T s i es)
    (p : s.pc = if i < T.tip0 / 2 then Scan.pc 167 else Scan.pc 134)
    (x8 : s.getReg .x8 = W i) (x13 : s.getReg .x13 = W (T.eb i)) (x17 : s.getReg .x17 = 0#64)
    (x25 : s.getReg .x25 = W es.length) :
    HybRunAt SG_CB_REGS s (pure ())
      (if i < T.tip0 / 2 then sCStd (cc T i) + 129 else 21 * scanC (cc T i))
      (fun t _ ch =>
        ch.cycles ≤ (if i < T.tip0 / 2 then sCStd (cc T i) + 111 else 21 * scanC (cc T i)) ∧
        ch.blocks = 0 ∧ ch.calls = 0 ∧
        Ret s t leafClob ((T.eb i, T.eb i + 24 * es.length) :: Scan.arrays) ∧
        (t.getReg .x17 = 0#64 ↔ (es.map PEnt.v).Nodup) ∧ (t.getReg .x17 = 0#64 → Scan.Stable s t)) := by
  by_cases cond : i < T.tip0 / 2
  · simp only [if_pos cond] at p ⊢
    have a := symRun_cold_sound Scan.b167 (CodeAt.sub codeAt_SG_ms_f 167 1 (by decide)) s p trivial
    let v := Scan.b167.res.toState s
    have b := symRun_cold_sound Scan.setup (CodeAt.sub srAtU.twins 4 2 (by decide)) v rfl trivial
    let w := Scan.setup.res.toState v
    have regs : RegsPreserved [.x10, .x11] s w := by intro r hr; cases r <;> first | rfl | simp at hr
    have mem : ∀ a, w.getMem a = s.getMem a := fun _ => rfl
    have hsort := ftsScan_sorted_hyb ht lim (h.move ht tbl.small.2.1 (Scan.stableEq mem)) cond rfl
      rfl rfl x13 x17 x25
    have hs1 : Scan.b167.res.steps = 1 ∧ Scan.b167.res.cycles = 1 := by decide
    have hs2 : Scan.setup.res.steps = 2 ∧ Scan.setup.res.cycles = 2 := by decide
    refine (HybRunAt.steps_then (Or.inr rfl) (a.trans b) hsort).conseq (by omega) ?_
    rintro t _ ch ⟨c0, c', _, hc0, hb0, hcl0, ⟨hcy', hbl', hcl', ret, iff, mem'⟩, _, hceq⟩ _
    subst hceq
    exact ⟨by simp [ExecCost.add]; omega, by simp [ExecCost.add, hb0, hbl'], by simp [ExecCost.add, hcl0, hcl'],
      ⟨ret.1, regs.trans ret.2.1 (by decide) (fun _ h => h), fun z hz => (ret.2.2 z hz).trans (mem z)⟩,
      iff, fun z => (Scan.stableEq mem).trans (mem' z)⟩
  · simp only [if_neg cond] at p ⊢
    have cap : es.length ≤ 24 := by
      have x := h.small
      unfold cc at x
      split at x <;> rename_i hi
      · exact x.trans (tbl.half _ (by omega) hi)
      rw [tbl.nonces] at x; omega
    have hi := h.nd.2
    have bd := tbl.small
    obtain ⟨al, lo, up⟩ := (ht.eb _ h.nd).2
    have room := h.room
    have data : Scan.Read s (T.eb i) i es := ⟨fun _ j hj => (h.slots (by omega) j hj).entry (h.ent hj)⟩
    obtain ⟨t, c, hc, r, ret, iff, mem⟩ := ftsScan_run_cold ⟨al, by omega, by omega, cap⟩ data p x8 x13 x25 x17
    have hmono := scanC_mono h.small
    refine (HybRunAt.of_cold_steps (Or.inr rfl) r).conseq (by omega) fun t' _ ch ⟨ht', _, hcy, hbl, hcl⟩ _ => ?_
    subst ht'
    exact ⟨by omega, hbl, hcl, ⟨ret.1, ret.2.1, out_sub ret.2.2 (fun z hz =>
      ⟨z, (by simp [Scan.area] at hz; simp [Scan.arrays, hz]), le_rfl, le_rfl⟩)⟩,
      iff, fun z => Scan.stableEq (mem z)⟩

private theorem ftsScan_call_hyb {T : Tab} {u pos i : Nat} {s : MachineState} {es : List PEnt}
    (tbl : Table T u pos) (h : TabOK T) (hM : TabM M_vm T)
    (hF_safe : T.F + 144 ≤ VM_LO ∨ VM_HI ≤ T.F)
    (lim : Lim T) (l : Scan.ListAt T s i es)
    (e : Env T s) (hA : AtN T s i) (hpc : s.pc = ad bS 495) (r25 : s.getReg .x25 = W es.length) :
    HybRunAt SG_CB_REGS s (pure ())
      (if i < T.tip0 / 2 then sCStd (cc T i) + 465 else 21 * scanC (cc T i) + 336)
      (fun t _ ch =>
        ch.cycles ≤ (if i < T.tip0 / 2 then sCStd (cc T i) + 447 else 21 * scanC (cc T i) + 336) ∧
        ch.blocks = 0 ∧ ch.calls = 0 ∧
        Ret s t leafClob (RetryWr T) ∧ (t.getReg .x17 = 0#64 ↔ (es.map PEnt.v).Nodup) ∧
        (t.getReg .x17 = 0#64 → Scan.Stable s t)) := by
  have hi := l.nd
  have start : CodeAt coldSignImage (ad bS 495) (CODE_ms_twins.take 3) := by
    have H := CodeAt.sub srCold_sign.twinsPre 0 3 (by decide)
    rw [Nat.mul_zero, BitVec.add_zero] at H
    rwa [show ((CODE_SG_ms_twins.take 6).drop 0).take 3 = CODE_ms_twins.take 3 by decide] at H
  have hMem : MEMORY_BYTES = 2 ^ 24 := rfl
  have hSA : MS_SA = 0x146000 := rfl
  have hSB : MS_SB = 0x58c000 := rfl
  have hHN : MS_HN = 0x172000 := rfl
  obtain ⟨F8, F0, F1⟩ := h.F
  obtain ⟨-, e8, e0, e1⟩ := h.eb i hi
  have r0 := symRun_msteps_reloc (M := M_vm) tw0 rfl (CodeAt.sub start 0 1 (by decide)) s (hpc.trans (BitVec.add_zero _).symm)
    (by simp only [Result.obligsM, tw0.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval]
        rw [e.sp, ad8]
        exact okM (by omega) (by omega) (hF_safe.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))))
  have p0 : tw0.res.pc.eval s + (ad bS 495 + BitVec.ofNat 64 (4 * 0) - 0x1000#64) = ad (ad bS 495) 1 := by
    dsimp only [tw0.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  rw [p0] at r0
  have g0 : RegsPreserved [] s (tw0.res.st.toState s (ad (ad bS 495) 1)) := SymState.regsPreserved rfl s _
  have m0 : ∀ a, (tw0.res.st.toState s (ad (ad bS 495) 1)).getMem a = if a = BitVec.ofNat 64 (T.F + 120) then s.getReg .x1 else s.getMem a := fun a => by
    rw [← ad8, ← e.sp]; rfl
  have q0 : (tw0.res.st.toState s (ad (ad bS 495) 1)).pc = ad (ad bS 495) 1 := rfl
  generalize tw0.res.st.toState s (ad (ad bS 495) 1) = s0 at *
  have o0 : MemEqOutside [(T.F + 120, T.F + 128)] s s0 := memOut m0 (by omega) (by omega)
  obtain ⟨s1, r1, q1, ra1, g1, m1⟩ := callSM (M := M_vm) (i := 1) start rfl rfl s0 q0
  have k1 : ∀ r, r ≠ .x1 → s1.getReg r = s.getReg r := fun r hr => (g1 r (by simpa using hr)).trans (g0 r (by simp))
  have o1 : MemEqOutside [(T.F + 120, T.F + 128)] s s1 := fun a ha => (m1 a).trans (o0 a ha)
  have e1' : ∀ k < 8, s1.getMem (BitVec.ofNat 64 (T.row i + 8 * k)) = T.w i.log2 k := fun k hk => by
    have h1 := log2_lt h hi
    have h2 := h.tb
    have h3 := (h.tbo (T.row i + 8 * k) (by unfold Tab.row; omega) (by unfold Tab.row; omega)).1
    unfold Scr at h3
    rw [o1 _ (fun r hr => by rw [List.mem_singleton.mp hr, tn (by unfold Tab.row; omega)]; dsimp only; omega)]
    exact rowW h e hi hk
  have q1' : s1.pc = ad bS 361 := by
    rw [q1]; unfold ad; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  obtain ⟨s2, r2, x13, q2, g2, m2⟩ := sharedBaseM (M := M_vm) srCold_sign.toSrCold h hM hi (e1' 0 (by omega)) (e1' 1 (by omega))
    ⟨(k1 _ (by decide)).trans hA.1, (k1 _ (by decide)).trans hA.2⟩ q1'
  rw [ra1, adEven start] at q2
  have k2 : ∀ r ∉ [Reg.x1, .x5, .x6, .x13], s2.getReg r = s.getReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact (g2 r (by simp [hr])).trans (k1 r hr.1)
  have o2 : MemEqOutside [(T.F + 120, T.F + 128)] s s2 := fun a ha => (m2 a).trans (o1 a ha)
  have l2 : s2.getMem (s2.getReg .x2 + 120#64) = s.getReg .x1 := by
    rw [k2 _ (by decide), e.sp]; exact (congrArg s2.getMem (ad8 T.F 120)).trans (by rw [m2, m1, m0, if_pos rfl])
  have bd := tbl.small.2.1
  have up := hi.2
  obtain ⟨s3, r3, q3, x1, x17, g3, m3⟩ := ftsScan_dispatch_cold (by omega : i < 512) bd q2
    (by rw [k2 _ (by decide), e.sp, ad8]; exact avSafe_F (by omega) (by omega) (hF_safe.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))))
    ((k2 _ (by decide)).trans (e.s7.trans (by rw [tbl.few]; rfl)))
    ((k2 _ (by decide)).trans hA.1) ((k2 _ (by decide)).trans e.s4)
  rw [l2] at x1
  have o3 : MemEqOutside [(T.F + 120, T.F + 128)] s s3 := fun a ha => (m3 a).trans (o2 a ha)
  have st := Scan.stableSave h o3
  have hchk := ftsScan_checked_hyb tbl h lim (l.move h bd st) q3
    ((g3 _ (by decide)).trans ((k2 _ (by decide)).trans hA.1)) ((g3 _ (by decide)).trans x13) x17
    ((g3 _ (by decide)).trans ((k2 _ (by decide)).trans r25))
  have hpre : ColdSteps s (tw0.res.steps + 1 + 5 + 6) (tw0.res.cycles + 1 + 8 + 6) s3 :=
    (msteps_coldSignImage_to_coldSteps ((r0.trans r1).trans r2)).trans r3
  have htw0_s : tw0.res.steps = 1 := rfl
  have htw0_c : tw0.res.cycles = 1 := rfl
  refine (HybRunAt.steps_then (Or.inr rfl) hpre hchk).conseq (by split <;> omega) ?_
  rintro t _ ch ⟨c0, c', _, hc0, hb0, hcl0, ⟨hcy', hbl', hcl', ⟨tp, tr, tm⟩, iff, mem⟩, _, hceq⟩ _
  subst hceq
  refine ⟨by simp [ExecCost.add]; by_cases hlt : i < T.tip0 / 2 <;> simp only [hlt, ite_true, ite_false] at hcy' ⊢ <;> omega,
    by simp [ExecCost.add, hb0, hbl'], by simp [ExecCost.add, hcl0, hcl'],
    ⟨by rw [tp, x1], ?_, ?_⟩, iff, fun z => st.trans (mem z)⟩
  · intro r hr
    rw [tr r hr]
    by_cases c : r = .x1
    · rw [c, x1]
    simp only [leafClob, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [g3 r (by simp [hr, c]), k2 r (by simp [hr, c])]
  · have x := l.room
    have : RETRY_END = 0x610000 := rfl
    exact (out_sub o3 (by simp [RetryWr])).trans
      (out_sub tm (by
        simp only [Scan.arrays, RetryWr, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
          exists_eq_or_imp, exists_eq_left]; omega))

private theorem ftsScan_row_hyb {T : Tab} {u pos i : Nat} {s : MachineState} {es : List PEnt}
    (tbl : Table T u pos) (hT : TabOK T) (hM : TabM M_vm T)
    (hF_safe : T.F + 144 ≤ VM_LO ∨ VM_HI ≤ T.F)
    (hL : Lim T) (E : Env T s)
    (l : Scan.ListAt T s i es) (hA : AtN T s i) (hpc : s.pc = ad bS 74) :
    HybRunAt SG_CB_REGS s (pure ())
      (if i < T.tip0 / 2 then sCStd (cc T i) + 570 else 21 * scanC (cc T i) + 441)
      (fun v _ ch =>
        ch.cycles ≤ (if i < T.tip0 / 2 then sCStd (cc T i) + 552 else 21 * scanC (cc T i) + 441) ∧
        ch.blocks = 0 ∧ ch.calls = 0 ∧
        Env T v ∧ RegsPreserved twCl s v ∧ MemEqOutside (RetryWr T) s v ∧
        v.getReg .x8 = s.getReg .x8 ∧ v.getReg .x9 = s.getReg .x9 ∧ v.getReg .x27 = s.getReg .x27 ∧
        (v.pc = ad bS 79 ∧ Scan.Stable s v ∧ (es.map PEnt.v).Nodup ∨
         v.pc = ad bS 116 ∧ ¬ (es.map PEnt.v).Nodup)) := by
  have nd := l.nd
  classical
  obtain ⟨t8, t512⟩ := hT.tip0
  obtain ⟨F8, F0, F1⟩ := hT.F
  have i2 := nd.1
  have i3 := nd.2
  have hMem : MEMORY_BYTES = 2 ^ 24 := rfl
  have sh : s.getReg .x22 + s.getReg .x8 <<< 5 = BitVec.ofNat 64 (Tab.sa i) := by
    rw [E.s6, hA.1]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Tab.sa]
    omega
  obtain ⟨s1, h1, e25, m1⟩ := Top.tRM (M := M_vm) coldSearch101 s hpc
    (by rw [sh]; exact okM_lo loM_vm (by unfold Tab.sa; omega) (by unfold Tab.sa; omega))
  rw [sh] at e25
  have e25 := e25.trans l.cnt
  obtain ⟨s2, r2, q2, ra2, g2, m2⟩ := callSM1 (M := M_vm) (i := 77) coldSearch101 (by decide) rfl rfl s1 h1.pc
  have q2' : s2.pc = ad bS 495 := by rw [q2]; unfold ad; rw [BitVec.add_assoc]; rfl
  have k2 : ∀ r ∉ [Reg.x1, .x5, .x25], s2.getReg r = s.getReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [g2 r (by simp [hr]), h1.regs r (by simp [hr])]
  have mm : ∀ a, s2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  have E2 : Env T s2 := Env.out (rs := []) E hT (fun r hr => k2 r (by revert r; decide)) (fun a _ => mm a) (by simp) (by simp)
  have hcall := ftsScan_call_hyb tbl hT hM hF_safe hL
    (l.move hT tbl.small.2.1 (Scan.stableEq mm)) E2
    ⟨(k2 _ (by decide)).trans hA.1, (k2 _ (by decide)).trans hA.2⟩ q2' ((g2 _ (by decide)).trans e25)
  have h12 := HybRunAt.steps_then (Or.inr rfl) (msteps_coldSignImage_to_coldSteps (h1.run.trans r2)) hcall
  refine (h12.then_steps_var (Or.inr rfl) (M := 1) ?_).conseq (by split <;> omega) (fun _ _ _ h _ => h)
  rintro u _ c ⟨c0, c', _, hc0, hb0, hcl0, ⟨hcy', hbl', hcl', ⟨pu, ru, ou⟩, iff, clean⟩, _, hceq⟩ _
  subst hceq
  rw [ra2, adEven1 coldSearch101] at pu
  have oW : MemEqOutside (RetryWr T) s u := fun a ha => (ou a ha).trans (mm a)
  have ku : ∀ r ∉ twCl, u.getReg r = s.getReg r := fun r hr => by
    rw [ru r (fun h => hr (tw_sub.1 r h)), k2 r (fun h => hr (tw_sub.2 r h))]
  have keep : ∀ r ∈ [Reg.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x27], u.getReg r = s.getReg r := fun r hr => by
    rw [ru r (by revert r; decide), k2 r (by revert r; decide)]
  have tb := hT.tbo
  have Eu : Env T u := Env.out E hT (fun r hr => keep r (by revert r; decide)) (twWr_sub oW)
    (by
      have h1 := hT.tb
      have a1 := tb T.tb le_rfl (by omega)
      have a2 := tb (T.tb + 64 * T.extra + 127) (by omega) (by omega)
      have a3 := tb (max T.tb 0x1000)
      have a4 := tb (max T.tb (T.F + 112))
      have a5 := tb (max T.tb 0x110000)
      unfold Scr at a1 a2 a3 a4 a5
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      omega)
    (by have := hT.hp; have := hT.hpo; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega)
  obtain ⟨v, h4, m4⟩ := Top.tR2M (M := M_vm) coldSearch101 u pu
  have kv : ∀ r, v.getReg r = u.getReg r := fun r => h4.regs r (by simp)
  refine ⟨1, 1, v, le_rfl, msteps_coldSignImage_to_coldSteps h4.run, fun hk hc hkle hcle => ?_⟩
  refine ⟨by simp [ExecCost.add]; by_cases hlt : i < T.tip0 / 2 <;> simp only [hlt, ite_true, ite_false] at hcy' ⊢ <;> omega,
    by simp [ExecCost.add, hb0, hbl'], by simp [ExecCost.add, hcl0, hcl'],
    Env.out (rs := []) Eu hT (fun r _ => kv r) (fun a _ => m4 a) (by simp) (by simp),
    fun r hr => (kv r).trans (ku r hr), fun a ha => (m4 a).trans (oW a ha),
    (kv _).trans (keep _ (by simp)), (kv _).trans (keep _ (by simp)), (kv _).trans (keep _ (by simp)), ?_⟩
  have pv := h4.pc
  by_cases z : u.getReg .x17 = 0#64
  · rw [if_pos z] at pv
    exact .inl ⟨pv, ((Scan.stableEq mm).trans (clean z)).trans (Scan.stableEq m4), iff.mp z⟩
  · rw [if_neg z] at pv
    exact .inr ⟨pv, fun h => z (iff.mpr h)⟩

private theorem ftsScan_step_hyb {T : Tab} {u pos i : Nat} {s : MachineState} {st : PSt}
    (tbl : Table T u pos) (hT : TabOK T) (hM : TabM M_vm T)
    (hF_safe : T.F + 144 ≤ VM_LO ∨ VM_HI ≤ T.F) (hL : Lim T)
    (i2 : 2 ≤ i) (i3 : i < 2 * T.tip0) (E : Env T s) (la : Scan.Rows T s st) (L : Lvl T s i) (hpc : s.pc = ad bS 71) :
    HybRunAt SG_CB_REGS s (pure ()) (ftsStepHostC T i) (fun u _ ch =>
      ch.cycles ≤ ftsStepHostC T i ∧ ch.blocks = 0 ∧ ch.calls = 0 ∧
      Env T u ∧ RegsPreserved twCl s u ∧ MemEqOutside (RetryWr T) s u ∧
      (u.pc = ad bS (if i + 1 < 2 * T.tip0 then 71 else 82) ∧ Lvl T u (i + 1) ∧ Scan.Stable s u ∧
        (∀ es, AtE st 1 i es → (es.map PEnt.v).Nodup) ∨
       u.pc = ad bS 116 ∧ ∃ es, AtE st 1 i es ∧ ¬ (es.map PEnt.v).Nodup)) := by
  have h0 := hT.tip0
  obtain ⟨s1, k1, hk1, h1, A1, e27, m1⟩ := Top.lvlSM (M := M_vm) (p := 71)
    (fun s h => Top.tVM (M := M_vm) coldSearch101 s h) (fun s h => Top.tV2M (M := M_vm) coldSearch101 s h) hpc L i2 (by omega)
  have E1 : Env T s1 := Env.out (rs := []) E hT (fun r hr => h1.regs r (by revert r; decide)) (fun a _ => m1 a) (by simp) (by simp)
  obtain ⟨es, he⟩ := la.ex i ⟨i2, i3⟩
  have l := la.row i es he (by omega)
  have hrow := ftsScan_row_hyb tbl hT hM hF_safe hL E1 (l.move hT tbl.small.2.1 (Scan.stableEq m1)) A1 h1.pc
  have h12 := HybRunAt.steps_then (Or.inr rfl) (msteps_coldSignImage_to_coldSteps h1.run) hrow
  refine (h12.then_steps_var (Or.inr rfl) (M := 3) ?_).conseq (by unfold ftsStepHostC; split <;> omega) (fun _ _ _ h _ => h)
  rintro u _ c ⟨c0, c', _, hc0, hb0, hcl0, ⟨hcy', hbl', hcl', E2, g2, o2, x8, x9, x27, res⟩, _, hceq⟩ _
  subst hceq
  have g : RegsPreserved twCl s u := h1.regs.trans g2 (by decide) (by decide)
  have o : MemEqOutside (RetryWr T) s u := fun a ha => (o2 a ha).trans (m1 a)
  rcases res with ⟨pu, stbl, nd⟩ | ⟨pu, tw⟩
  · obtain ⟨v, h3, e8, m3⟩ := Top.tNM (M := M_vm) coldSearch101 u pu
    have u8 : u.getReg .x8 = BitVec.ofNat 64 i := x8.trans A1.1
    obtain ⟨c1, c2⟩ := endC hT E2 i3 u8
    refine ⟨3, 3, v, le_rfl, msteps_coldSignImage_to_coldSteps h3.run, fun hk hc hkle hcle => ?_⟩
    refine ⟨by unfold ftsStepHostC; simp [ExecCost.add]; by_cases hlt : i < T.tip0 / 2 <;> simp only [hlt, ite_true, ite_false] at hcy' ⊢ <;> omega,
      by simp [ExecCost.add, hb0, hbl'], by simp [ExecCost.add, hcl0, hcl'],
      Env.out (rs := []) E2 hT (fun r hr => h3.regs r (by revert r; decide)) (fun a _ => m3 a) (by simp) (by simp),
      g.trans h3.regs (by decide) (by decide), fun a ha => (m3 a).trans (o a ha),
      .inl ⟨?_, ⟨e8.trans c2, ?_, ?_⟩, ((Scan.stableEq m1).trans stbl).trans (Scan.stableEq m3),
        fun es' he' => by rw [Scan.unique (by decide) he' he]; exact nd⟩⟩
    · rw [h3.pc]
      by_cases c : i + 1 < 2 * T.tip0
      · rw [if_pos c, if_pos (c1.2 c)]
      · rw [if_neg c, if_neg fun h => c (c1.1 h)]
    · rw [h3.keep .x9, x9, A1.2, Nat.add_sub_cancel]; rfl
    · rw [h3.keep .x27, x27, e27, Nat.add_sub_cancel]
  · refine ⟨0, 0, u, Nat.zero_le _, PSteps.refl u, fun hk hc hkle hcle => ?_⟩
    exact ⟨by unfold ftsStepHostC; simp [ExecCost.add]; by_cases hlt : i < T.tip0 / 2 <;> simp only [hlt, ite_true, ite_false] at hcy' ⊢ <;> omega,
      by simp [ExecCost.add, hb0, hbl'], by simp [ExecCost.add, hcl0, hcl'],
      E2, g, o, .inr ⟨pu, es, he, tw⟩⟩

private theorem ftsScan_sweep_hyb {T : Tab} {u pos : Nat} (tbl : Table T u pos)
    (hT : TabOK T) (hM : TabM M_vm T) (hF_safe : T.F + 144 ≤ VM_LO ∨ VM_HI ≤ T.F) (hL : Lim T) {st : PSt} :
    ∀ (N : Nat) {s : MachineState} {i : Nat},
    i + (N + 1) = 2 * T.tip0 → 2 ≤ i → Env T s → Scan.Rows T s st → Lvl T s i → s.pc = ad bS 71 →
    HybRunAt SG_CB_REGS s (pure ()) (ftsTwHostC T (N + 1) i) (fun u _ ch =>
      ch.cycles ≤ ftsTwHostC T (N + 1) i ∧ ch.blocks = 0 ∧ ch.calls = 0 ∧
      Env T u ∧ RegsPreserved twCl s u ∧ MemEqOutside (RetryWr T) s u ∧
      (u.pc = ad bS 82 ∧ Scan.Stable s u ∧ (∀ j, i ≤ j → j < 2 * T.tip0 → ∀ es, AtE st 1 j es → (es.map PEnt.v).Nodup) ∨
       u.pc = ad bS 116 ∧ ∃ j es, j ≠ 1 ∧ AtE st 1 j es ∧ ¬ (es.map PEnt.v).Nodup)) := by
  intro N
  induction N with
  | zero =>
    intro s i hN i2 E la L hpc
    have h1 := ftsScan_step_hyb tbl hT hM hF_safe hL i2 (by omega) E la L hpc
    refine h1.conseq (by simp [ftsTwHostC]) fun u _ ch ⟨hcy, hbl, hcl, E', g', o', res⟩ _ => ?_
    refine ⟨by simp [ftsTwHostC]; omega, hbl, hcl, E', g', o', ?_⟩
    rcases res with ⟨p, -, m, d⟩ | ⟨p, es, d⟩
    · rw [if_neg (by omega)] at p
      refine .inl ⟨p, m, fun j j1 j2 => ?_⟩
      obtain rfl : j = i := by omega
      exact d
    · exact .inr ⟨p, i, es, by omega, d⟩
  | succ N ih =>
    intro s i hN i2 E la L hpc
    have h1 := ftsScan_step_hyb tbl hT hM hF_safe hL i2 (by omega) E la L hpc
    rw [← pure_bind () (fun _ => (pure () : OracleComp HashSpec Unit))]
    refine (h1.bind_flat (m₂ := ftsTwHostC T (N + 1) (i + 1)) ?_).conseq (by simp [ftsTwHostC]) (fun _ _ _ h _ => h)
    rintro u _ c1 ⟨hcy1, hbl1, hcl1, E2, g2, o2, res⟩ _
    rcases res with ⟨p, L', m, d⟩ | ⟨p, es, d⟩
    · rw [if_pos (by omega)] at p
      refine (ih (by omega) (by omega) E2 (la.move tbl hT m) L' p).conseq le_rfl ?_
      rintro v _ c2 ⟨hcy2, hbl2, hcl2, E3, g3, o3, a8⟩ _
      refine ⟨by rw [ftsTwHostC]; simp only [ExecCost.add]; omega, by simp [ExecCost.add, hbl1, hbl2],
        by simp [ExecCost.add, hcl1, hcl2], E3, g2.trans g3 (by simp) (by simp), o2.trans o3, ?_⟩
      rcases a8 with ⟨q, m', d'⟩ | h
      · refine .inl ⟨q, m.trans m', fun j j1 j2 => ?_⟩
        rcases Nat.eq_or_lt_of_le j1 with rfl | l
        · exact d
        · exact d' j l j2
      · exact .inr h
    · refine (HybRunAt.ret ()).conseq (Nat.zero_le _) fun v _ c2 ⟨hv, _, hc2⟩ _ => ?_
      subst hv hc2
      exact ⟨by simp [ftsTwHostC, ExecCost.add]; omega, by simp [ExecCost.add, hbl1],
        by simp [ExecCost.add, hcl1], E2, g2, o2, .inr ⟨p, i, es, by omega, d⟩⟩

/-- Hybrid twin check for FTS Tree F (word 69 to 82 or 116) in `SG_CB_REGS`. -/
theorem ftsScan_check_hyb {T : Tab} {u pos : Nat} (tbl : Table T u pos) (hT : TabOK T)
    (hM : TabM M_vm T) (hF_safe : T.F + 144 ≤ VM_LO ∨ VM_HI ≤ T.F) (hL : Lim T)
    {l r : PSt} {st : Nat} {q : List (Nat × Nat)} {s : MachineState} (hpc : s.pc = ad bS 69)
    (E : Env T s) (e9 : s.getReg .x9 = W T.tb) (la : Scan.Rows T s (.join [] l r st q)) :
    HybRunAt SG_CB_REGS s (pure ()) (42 + ftsTwHostC T (2 * T.tip0 - 2) 2) (fun v _ ch =>
      ch.cycles ≤ 42 + ftsTwHostC T (2 * T.tip0 - 2) 2 ∧ ch.blocks = 0 ∧ ch.calls = 0 ∧
      Env T v ∧ RegsPreserved allClob s v ∧ MemEqOutside (RetryWr T) s v ∧
      (v.pc = ad bS 82 ∧ Scan.Stable s v ∧ (l.twins || r.twins) = false ∨
       v.pc = ad bS 116 ∧ (l.twins || r.twins) = true)) := by
  have h4 := tbl.small
  obtain ⟨s1, h1, a8, a27, m1⟩ := signF2_cold s hpc
  have E1 : Env T s1 := Env.out (rs := []) E hT (fun q hq => h1.regs q (by revert q; decide)) (fun a _ => m1 a) (by simp) (by simp)
  have hsw := ftsScan_sweep_hyb tbl hT hM hF_safe hL (2 * T.tip0 - 3) (i := 2) (by omega) le_rfl E1
    (la.move tbl hT (Scan.stableEq m1)) ⟨a8, (h1.keep .x9).trans e9, a27⟩ h1.pc
  rw [show 2 * T.tip0 - 3 + 1 = 2 * T.tip0 - 2 by omega] at hsw
  have tw : (l.twins || r.twins) = false ↔ ∀ j es, AtE (.join [] l r st q) 1 j es → j ≠ 1 → (es.map PEnt.v).Nodup := by
    rw [Bool.or_eq_false_iff, twins_iff l 2, twins_iff r 3]
    constructor
    · rintro ⟨x1, x2⟩ j es (⟨rfl, -⟩ | h | h) j1
      exacts [absurd rfl j1, x1 j es h, x2 j es h]
    · refine fun x => ⟨fun j es h => x j es (.inr (.inl h)) ?_, fun j es h => x j es (.inr (.inr h)) ?_⟩
      · have := (Scan.subtree h).geZ; omega
      · have := (Scan.subtree h).geZ; omega
  refine (HybRunAt.steps_then (Or.inr rfl) (msteps_coldSignImage_to_coldSteps h1.run) hsw).conseq (by omega) ?_
  rintro u _ ch ⟨c0, c', _, hc0, hb0, hcl0, ⟨hcy', hbl', hcl', E2, g2, o2, res⟩, _, hceq⟩ _
  subst hceq
  refine ⟨by simp [ExecCost.add]; omega, by simp [ExecCost.add, hb0, hbl'], by simp [ExecCost.add, hcl0, hcl'],
    E2, h1.regs.trans g2 (by decide) (by decide), fun a ha => (o2 a ha).trans (m1 a), ?_⟩
  rcases res with ⟨pu, m, nd⟩ | ⟨pu, j, es, j1, hj, nd⟩
  · exact .inl ⟨pu, (Scan.stableEq m1).trans m, tw.2 fun j es hj j1 => by obtain ⟨x1, x2⟩ := (la.row j es hj j1).nd; exact nd j (by omega) x2 es hj⟩
  · refine .inr ⟨pu, ?_⟩
    by_contra h
    exact nd (tw.1 (by simpa using h) j es hj j1)

private theorem ftsSelect_runP1_cold (s : MachineState) (hpc : s.pc = ad bS 89)
    (h0 : OkM M_vm ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64))
    (h1 : OkM M_vm ((s.getReg .x13 + (s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64) <<< 1 + s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64)) <<< 3)))
    (h2 : OkM M_vm ((s.getReg .x13 + (s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64) <<< 1 + s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64)) <<< 3) + 8#64))
    (h3 : OkM M_vm ((s.getReg .x13 + (s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64) <<< 1 + s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64)) <<< 3) + 16#64)) :
    ∃ t, StpM M_vm coldSignImage bS 10 99 [.x5, .x7, .x14, .x15, .x16, .x28, .x31] s t ∧
      t.getReg .x31 = (s.getReg .x19 + s.getReg .x8 <<< 5) ∧
      t.getReg .x14 = s.getMem (s.getReg .x13 + (s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64) <<< 1 + s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64)) <<< 3) ∧
      t.getReg .x15 = s.getMem ((s.getReg .x13 + (s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64) <<< 1 + s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64)) <<< 3) + 8#64) ∧
      t.getReg .x16 = s.getMem ((s.getReg .x13 + (s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64) <<< 1 + s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64)) <<< 3) + 16#64) ∧
      t.getReg .x7 = s.getMem (s.getReg .x19 + s.getReg .x8 <<< 5 + 24#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc (M := M_vm) Top.kP1 rfl (coldSearch101.sub 89 10 (by decide) (by decide)) s hpc
    (by simp only [Result.obligsM, Top.kP1.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h3, h2, h1, h0⟩),
    ?_, SymState.regsPreserved rfl s _⟩, rfl, rfl, rfl, rfl, rfl, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [Top.kP1.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

private theorem ftsSelect_low_cold (s : MachineState) (hpc : s.pc = ad bS 99)
    (h0 : OkM M_vm (s.getReg .x31)) (h1 : OkM M_vm (s.getReg .x31 + 8#64)) :
    ∃ t, StpM M_vm coldSignImage bS 2 101 [] s t ∧
      ∀ a, t.getMem a = if a = s.getReg .x31 + 8#64 then s.getReg .x15 else
        if a = s.getReg .x31 then s.getReg .x14 else s.getMem a := by
  refine ⟨_, ⟨symRun_msteps_reloc (M := M_vm) Top.kP2 rfl (coldSearch101.sub 99 2 (by decide) (by decide)) s hpc
    (by simp only [Result.obligsM, Top.kP2.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h1, h0⟩),
    ?_, SymState.regsPreserved rfl s _⟩,
    fun a => by simp only [SymState.toState_getMem, Top.kP2.res, memEval, Addr.eval, E.eval, BitVec.add_zero]⟩
  rw [SymState.toState_pc]; dsimp only [Top.kP2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

private theorem ftsSelect_branch_cold (s : MachineState) (hpc : s.pc = ad bS 102) :
    ∃ t, StpM M_vm coldSignImage bS 1 (if (s.getReg .x8).toNat < (s.getReg .x20).toNat then 103 else 111)
      [] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hsub : CodeAt coldSignImage (ad bS 102) (Top.bS 102 1) := by
    have h := srCold_sign.search.sub 102 1 (by decide) (by decide)
    rwa [show (CODE_SG_ms_search.drop 102).take 1 = Top.bS 102 1 by decide] at h
  refine ⟨_, ⟨symRun_msteps_reloc (M := M_vm) Top.kP2end rfl hsub s hpc trivial, ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [Top.kP2end.res, E.eval]; exact pcF (by sr_c) rfl rfl

private theorem ftsSelect_runP3_cold (s : MachineState) (hpc : s.pc = ad bS 103)
    (h0 : OkM M_vm (s.getReg .x19 + s.getReg .x8 <<< 6 + 24#64))
    (h1 : OkM M_vm (s.getReg .x19 + s.getReg .x8 <<< 6 + 56#64)) :
    ∃ t, StpM M_vm coldSignImage bS 8 111 [.x5, .x6] s t ∧
      ∀ a, t.getMem a = if a = s.getReg .x19 + s.getReg .x8 <<< 6 + 56#64 then (s.getReg .x16 <<< 32) >>> 48
        else if a = s.getReg .x19 + s.getReg .x8 <<< 6 + 24#64 then (s.getReg .x16 <<< 48) >>> 48 else s.getMem a := by
  have hsub : CodeAt coldSignImage (ad bS 103) (Top.bS 103 8) := by
    have h := srCold_sign.search.sub 103 8 (by decide) (by decide)
    rwa [show (CODE_SG_ms_search.drop 103).take 8 = Top.bS 103 8 by decide] at h
  refine ⟨_, ⟨symRun_msteps_reloc (M := M_vm) Top.kP3 rfl hsub s hpc
    (by simp only [Result.obligsM, Top.kP3.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval]; exact ⟨h1, h0⟩),
    ?_, SymState.regsPreserved rfl s _⟩,
    fun a => by simp only [SymState.toState_getMem, Top.kP3.res, memEval, Addr.eval, E.eval]; rfl⟩
  rw [SymState.toState_pc]; dsimp only [Top.kP3.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

private theorem ftsSelect_runPN_cold (s : MachineState) (hpc : s.pc = ad bS 111) :
    ∃ t, StpM M_vm coldSignImage bS 3 (if (s.getReg .x8 + 1#64).toNat < (s.getReg .x20 <<< 1).toNat then 85 else 114) [.x5, .x8] s t ∧
      t.getReg .x8 = s.getReg .x8 + 1#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  have hsub : CodeAt coldSignImage (ad bS 111) (Top.bS 111 3) := by
    have h := srCold_sign.search.sub 111 3 (by decide) (by decide)
    rwa [show (CODE_SG_ms_search.drop 111).take 3 = Top.bS 111 3 by decide] at h
  refine ⟨_, ⟨symRun_msteps_reloc (M := M_vm) Top.kPN rfl hsub s hpc trivial, ?_, SymState.regsPreserved rfl s _⟩,
    rfl, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [Top.kPN.res, E.eval]; exact pcT (by sr_c) rfl rfl

private theorem ftsSelect_runPE_cold (s : MachineState) (hpc : s.pc = ad bS 114) :
    ∃ t, StpM M_vm coldSignImage bS 2 346 [.x10] s t ∧
      t.getReg .x10 = 1#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  have hsub : CodeAt coldSignImage (ad bS 114) (Top.bS 114 2) := by
    have h := srCold_sign.search.sub 114 2 (by decide) (by decide)
    rwa [show (CODE_SG_ms_search.drop 114).take 2 = Top.bS 114 2 by decide] at h
  refine ⟨_, ⟨symRun_msteps_reloc (M := M_vm) Top.kPE rfl hsub s hpc trivial, ?_, SymState.regsPreserved rfl s _⟩,
    rfl, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [Top.kPE.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

private theorem ftsSelect_store_cold {T : Tab} {u pos i y : Nat} {s : MachineState} {e : PEnt}
    (tbl : Table T u pos) (ht : TabOK T) (E : Env T s) (nd : T.Nd i)
    (pc : s.pc = ad bS 99) (a : s.getReg .x31 = W (T.hp + 32 * i))
    (x7 : s.getReg .x7 = W y) (x8 : s.getReg .x8 = W i)
    (x14 : s.getReg .x14 = nodeLo0 e.v) (x15 : s.getReg .x15 = nodeLo1 e.v)
    (z : i < T.tip0 / 2 → nodeHiBit e.v = 0)
    (en : T.tip0 / 2 ≤ i → y < 32 ∧ Entry s (T.eb i) i y e) :
    ∃ t k, k ≤ 24 ∧ ColdSteps s k k t ∧
      t.pc = ad bS (if (s.getReg .x8).toNat < (s.getReg .x20).toNat then 103 else 111) ∧
      RegsPreserved pickRegs s t ∧
      MemEqOutside ((opening i, opening i + 24) :: pkW T) s t ∧
      (T.tip0 / 2 ≤ i → NodeAt t (W (opening i)) e.mid) ∧
      ∀ b < 0x110000, b % 8 = 0 → gm t b = if b = T.hp + 32 * i + 16 then W (nodeHiBit e.v) else
        if b = T.hp + 32 * i + 8 then nodeLo1 e.v else if b = T.hp + 32 * i then nodeLo0 e.v else gm s b := by
  have hp := ht.hp
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have bd := tbl.small
  obtain ⟨il, ih⟩ := nd
  obtain ⟨t, st, mt⟩ := ftsSelect_low_cold s pc
    (by rw [a]; exact okM_lo loM_vm (by omega) (by omega))
    (by rw [a, ad8]; exact okM_lo loM_vm (by omega) (by omega))
  rw [a, ad8, x14, x15] at mt
  have out : MemEqOutside (pkW T) s t := out_of (ws := [T.hp + 32 * i + 8, T.hp + 32 * i])
    (fun b hb => by rw [mt, if_neg (hb _ (by simp)), if_neg (hb _ (by simp))])
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_left]; omega)
  have et : T.tip0 / 2 ≤ i → y < 32 ∧ Entry t (T.eb i) i y e := by
    intro hi
    obtain ⟨hy, a, b, c, d, f, g⟩ := en hi
    have := (ht.eb i ⟨il, ih⟩).2
    have := slot_room (by omega : i < 512) hy
    have keep : ∀ b, 0x110000 ≤ b → b ≤ MEMORY_BYTES → gm t b = gm s b :=
      fun b h k => out_at out k (by simp; omega)
    rw [ad8] at f g
    exact ⟨hy, (keep _ (by omega) (by omega)).trans a, (keep _ (by omega) (by omega)).trans b,
      (keep _ (by omega) (by omega)).trans c, (keep _ (by omega) (by omega)).trans d,
      by rw [ad8]; exact (keep _ (by omega) (by omega)).trans f,
      by rw [ad8]; exact (keep _ (by omega) (by omega)).trans g⟩
  obtain ⟨v, rv, pv, rregs, mv, mid, ov⟩ := pickRun_cold st.pc (by rw [st.keep .x23, E.s7, tbl.few]; rfl)
    (by omega) bd.2.1 (by omega) (by omega) ((st.keep .x7).trans x7)
    ((st.keep .x8).trans x8) ((st.keep .x20).trans E.s4) ((st.keep .x31).trans a) et
  obtain ⟨w, sw, mw⟩ := ftsSelect_branch_cold v pv
  have hv8 : v.getReg .x8 = s.getReg .x8 := (rregs .x8 (by decide)).trans (st.keep .x8)
  have hv20 : v.getReg .x20 = s.getReg .x20 := (rregs .x20 (by decide)).trans (st.keep .x20)
  have pw : w.pc = ad bS (if (s.getReg .x8).toNat < (s.getReg .x20).toNat then 103 else 111) := by
    rw [sw.pc, hv8, hv20]
  refine ⟨w, 2 + ((if i < T.tip0 / 2 then 6 else 21) + 1), ?_,
    (msteps_coldSignImage_to_coldSteps st.run).trans (rv.trans (msteps_coldSignImage_to_coldSteps sw.run)),
    pw, (st.regs.trans rregs (c := pickRegs) (by decide) (fun _ h => h)).trans sw.regs (fun _ h => h) (by decide), ?_, ?_, ?_⟩
  · split <;> decide
  · intro b hb
    rw [mw, out_sub ov ?_ b hb, out b (fun r hr => hb r (.tail _ hr))]
    simp only [pkW, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]
    omega
  · intro h; unfold NodeAt; simp only [mw]; exact mid h
  intro b hb al
  unfold gm; rw [mw]
  split_ifs with h
  · rw [h, mv]; split <;> first | rfl | rw [z (by omega)]
  all_goals
    have b1 := out_at ov (a := b) (by omega) (by simp [opening]; omega)
    unfold gm at b1
    rw [b1, mt]
    have q : ∀ z, z < 0x110000 → ((W b = W z) = (b = z)) := fun z hz => by
      rw [eq_iff_iff]; exact ⟨fun h => by have := congrArg BitVec.toNat h; rwa [tn (by omega), tn (by omega)] at this, fun h => by rw [h]⟩
    simp only [W] at *
    simp only [q _ (by omega : T.hp + 32 * i + 8 < 0x110000), q _ (by omega : T.hp + 32 * i < 0x110000)]
    split_ifs; rfl

private theorem ftsSelect_round_cold {T : Tab} {u pos i x1 x2 : Nat} {tl tr : Tr} {l r : PSt} {s : MachineState}
    (tbl : Table T u pos) (hT : TabOK T) (hM : TabM M_vm T) (hb : T.F + 144 ≤ T.tb)
    (P : Select.Source T u tl tr l r x1 x2 s) (i2 : 2 ≤ i) (i3 : i < 2 * T.tip0)
    (E : Env T s) (L : Lvl T s i) (I : Select.Inv T l r x1 x2 s i) (hpc : s.pc = ad bS 85) :
    ∃ v n' k', n' ≤ k' ∧ k' ≤ 60 ∧ ColdSteps s n' k' v ∧ Env T v ∧ Select.Source T u tl tr l r x1 x2 v ∧
      Select.Inv T l r x1 x2 v (i + 1) ∧ Lvl T v (i + 1) ∧ RegsPreserved pkCl s v ∧ MemEqOutside (Select.area T) s v ∧
      v.pc = ad bS (if i + 1 < 2 * T.tip0 then 85 else 114) := by
  have hMem : MEMORY_BYTES = 2 ^ 24 := rfl
  have h0 := hT.tip0
  have hF := hT.F
  have stageSep := hT.stageSep
  obtain ⟨hp8, hp1⟩ := hT.hp
  have bd := tbl.small
  obtain ⟨y, e, hy⟩ := P.ex ⟨i2, i3⟩
  obtain ⟨nd, en, yr, z, ent⟩ := P.at hy
  obtain ⟨b8, b0, b1⟩ := (hT.eb i nd).2
  have hSrEnt : srEntHi = 0x58c000 := rfl
  obtain ⟨s1, k1, hk1, h1, A1, e27, m1⟩ := Top.lvlSM (M := M_vm) (p := 85)
    (fun s h => Top.tPVM (M := M_vm) coldSearch101 s h) (fun s h => Top.tPV2M (M := M_vm) coldSearch101 s h) hpc L i2 (by omega)
  have E1 : Env T s1 := Env.out (rs := []) E hT (fun r hr => h1.regs r (by revert r; decide)) (fun a _ => m1 a) (by simp) (by simp)
  obtain ⟨s2, r2, q2, ra2, g2, m2⟩ := callSM1 (M := M_vm) (i := 88) coldSearch101 (by decide) rfl rfl s1 h1.pc
  have q2' : s2.pc = ad bS 361 := by rw [q2]; unfold ad; rw [BitVec.add_assoc]; rfl
  have E2 : Env T s2 := Env.out (rs := []) E1 hT (fun r hr => g2 r (by revert r; decide)) (fun a _ => m2 a) (by simp) (by simp)
  obtain ⟨s3, r3, e13, q3, g3, m3⟩ := sharedBaseM (M := M_vm) srCold_sign.toSrCold hT hM nd (rowW hT E2 nd (by decide)) (rowW hT E2 nd (by decide))
    ⟨(g2 _ (by decide)).trans A1.1, (g2 _ (by decide)).trans A1.2⟩ q2'
  rw [ra2, adEven1 coldSearch101] at q3
  have mm : ∀ a, s3.getMem a = s.getMem a := fun a => (m3 a).trans ((m2 a).trans (m1 a))
  have k3 : ∀ q ∈ [Reg.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x27], s3.getReg q = s1.getReg q := fun q hq => by
    rw [g3 q (by revert q; decide), g2 q (by revert q; decide)]
  have E3 : Env T s3 := Env.out (rs := []) E1 hT (fun q hq => k3 q (by revert q; decide)) (fun a _ => (m3 a).trans (m2 a)) (by simp) (by simp)
  have r8 : s3.getReg .x8 = BitVec.ofNat 64 i := (k3 _ (by simp)).trans A1.1
  have ah : s3.getReg .x19 + s3.getReg .x8 <<< 5 = BitVec.ofNat 64 (T.hp + 32 * i) := by rw [E3.s3, r8]; exact aSh _ _ 5
  have ah' : s3.getReg .x19 + s3.getReg .x8 <<< 6 = BitVec.ofNat 64 (T.hp + 64 * i) := by rw [E3.s3, r8]; exact aSh _ _ 6
  have wy : s3.getMem (s3.getReg .x19 + s3.getReg .x8 <<< 5 + 24#64) = BitVec.ofNat 64 y := by rw [ah, ad8, mm]; exact I.ix i y e hy (by omega)
  have ae : s3.getReg .x13 + (s3.getMem (s3.getReg .x19 + s3.getReg .x8 <<< 5 + 24#64) <<< 1 + s3.getMem (s3.getReg .x19 + s3.getReg .x8 <<< 5 + 24#64)) <<< 3 = BitVec.ofNat 64 (T.eb i + 24 * y) := by
    rw [wy, e13, a24]
  obtain ⟨s4, h4, e31, e14, e15, e16, e7, m4⟩ := ftsSelect_runP1_cold s3 q3
    (by rw [ah, ad8]; exact okM_lo loM_vm (by omega) (by omega))
    (by rw [ae]; exact okM_lo loM_vm (by omega) (by omega))
    (by rw [ae, ad8]; exact okM_lo loM_vm (by omega) (by omega))
    (by rw [ae, ad8]; exact okM_lo loM_vm (by omega) (by omega))
  rw [ah] at e31
  rw [ae] at e14
  rw [ae, ad8] at e15 e16
  obtain ⟨⟨v0, v1, v2⟩, v3, v4, v5⟩ := en
  rw [mm, v0] at e14
  rw [mm, v1] at e15
  rw [mm] at e16
  have r58 : s4.getReg .x8 = BitVec.ofNat 64 i := (h4.keep .x8).trans r8
  have r520 : s4.getReg .x20 = BitVec.ofNat 64 T.tip0 := (h4.keep .x20).trans E3.s4
  have c5 : (s4.getReg .x8).toNat < (s4.getReg .x20).toNat ↔ i < T.tip0 := by rw [r58, r520, tn (by omega), tn (by omega)]
  have E4 : Env T s4 := Env.out (rs := []) E3 hT (fun q hq => h4.regs q (by revert q; decide)) (fun a _ => m4 a) (by simp) (by simp)
  obtain ⟨li, ri⟩ := li_of v3 v4 v5
  rw [wy] at e7
  have en4 := ((P.move tbl hT ((Scan.stableEq mm).trans (Scan.stableEq m4))).at hy).2.2.2.2
  obtain ⟨s5, k5, hk5, run5, p5, r5, o5, mid, m5⟩ := ftsSelect_store_cold tbl hT E4 nd h4.pc e31 e7 r58
    (e14.trans (low_limb _).1) (e15.trans (low_limb _).2) z en4
  obtain ⟨s6, k6, hk6, run6, p6, r6, o6, m6⟩ : ∃ s6 k6, k6 ≤ 8 ∧ ColdSteps s5 k6 k6 s6 ∧ s6.pc = ad bS 111 ∧
      RegsPreserved [.x5, .x6] s5 s6 ∧ MemEqOutside (pkW T) s5 s6 ∧
      ∀ a ≤ MEMORY_BYTES, gm s6 a = if i < T.tip0 ∧ a = T.hp + 64 * i + 56 then BitVec.ofNat 64 e.ri
        else if i < T.tip0 ∧ a = T.hp + 64 * i + 24 then BitVec.ofNat 64 e.li else gm s5 a := by
    by_cases ct : i < T.tip0
    · rw [if_pos (c5.2 ct)] at p5
      have k19 : s5.getReg .x19 = s3.getReg .x19 := (r5 .x19 (by decide)).trans (h4.keep .x19)
      have k8 : s5.getReg .x8 = s3.getReg .x8 := (r5 .x8 (by decide)).trans (h4.keep .x8)
      obtain ⟨s6, h6, m6⟩ := ftsSelect_runP3_cold s5 p5
        (by rw [k19, k8, ah', ad8]; exact okM_lo loM_vm (by omega) (by omega))
        (by rw [k19, k8, ah', ad8]; exact okM_lo loM_vm (by omega) (by omega))
      rw [k19, k8, ah', ad8, ad8, r5 .x16 (by decide), e16, li, ri] at m6
      refine ⟨s6, 8, le_rfl, msteps_coldSignImage_to_coldSteps h6.run, h6.pc, h6.regs,
        out_of (ws := [T.hp + 64 * i + 56, T.hp + 64 * i + 24]) (fun a ha => ?_) ?_, fun a ha => ?_⟩
      · rw [m6, if_neg (ha _ (by simp)), if_neg (ha _ (by simp))]
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_left]; omega
      change s6.getMem _ = _
      rw [m6]
      simp only [ct, true_and]
      congr 1
      · rw [eq_iff_iff]; exact ⟨fun h => by have := congrArg BitVec.toNat h; rwa [tn ha, tn (by omega)] at this, fun h => by rw [h]⟩
      · congr 1
        rw [eq_iff_iff]; exact ⟨fun h => by have := congrArg BitVec.toNat h; rwa [tn ha, tn (by omega)] at this, fun h => by rw [h]⟩
    · rw [if_neg fun h => ct (c5.1 h)] at p5
      exact ⟨s5, 0, by decide, PSteps.refl s5, p5, fun _ _ => rfl, fun _ _ => rfl, fun a _ => by simp [ct]⟩
  obtain ⟨s7, h7, e8, m7⟩ := ftsSelect_runPN_cold s6 p6
  have keep : MemEqOutside ((opening i, opening i + 24) :: pkW T) s s7 :=
    fun a ha => (m7 a).trans ((o6 a (fun r hr => ha r (.tail _ hr))).trans
      ((o5 a ha).trans ((m4 a).trans (mm a))))
  have o7 : MemEqOutside (Select.area T) s s7 := out_sub keep (by
    simp only [Select.area, pkW, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left, opening]
    omega)
  have g7 : RegsPreserved [.x5, .x6, .x7, .x8, .x14, .x15, .x16, .x28, .x31] s3 s7 :=
    ((h4.regs.trans r5 (c := [.x5, .x6, .x7, .x8, .x14, .x15, .x16, .x28, .x31]) (by decide) (by decide)).trans
      r6 (c := [.x5, .x6, .x7, .x8, .x14, .x15, .x16, .x28, .x31]) (by decide) (by decide)).trans h7.regs (by decide) (by decide)
  have g13 : RegsPreserved pkCl s s3 := (h1.regs.trans g2 (c := pkCl) (by decide) (by decide)).trans g3 (c := pkCl) (by decide) (by decide)
  have E7 : Env T s7 := Env.out E hT (fun q hq => by rw [g7 q (by revert q; decide), g13 q (by revert q; decide)]) o7
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega)
  have r68 : s6.getReg .x8 = BitVec.ofNat 64 i := by rw [r6 .x8 (by decide), r5 .x8 (by decide), r58]
  have E6 : s6.getReg .x20 = BitVec.ofNat 64 T.tip0 := by rw [r6 .x20 (by decide), r5 .x20 (by decide), r520]
  have c7 : (s6.getReg .x8 + 1#64).toNat < (s6.getReg .x20 <<< 1).toNat ↔ i + 1 < 2 * T.tip0 := by
    rw [r68, E6, BitVec.toNat_shiftLeft, ad8 i 1, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  have stable : Scan.Stable s s7 := fun a _ h => out_at o7 (by omega) (by simp [Select.area, pkW]; omega)
  have old : ∀ j < i, ∀ b, opening j ≤ b → b < opening j + 24 → gm s7 b = gm s b := by
    intro j hj b l r
    unfold opening at l r
    exact out_at keep (by omega) (by simp [opening, pkW]; omega)
  have mv : T.tip0 / 2 ≤ i → NodeAt s7 (W (opening i)) e.mid := by
    intro h
    obtain ⟨a, b, c⟩ := mid h
    have eq : ∀ z, opening i ≤ z → z < opening i + 24 → gm s7 z = gm s5 z := by
      intro z l r
      unfold opening at l r
      exact (m7 _).trans (out_at o6 (by omega) (by simp; omega))
    rw [ad8] at b c
    exact ⟨(eq _ le_rfl (by omega)).trans a, by rw [ad8]; exact (eq _ (by omega) (by omega)).trans b,
      by rw [ad8]; exact (eq _ (by omega) (by omega)).trans c⟩
  refine ⟨s7, (k1 + (1 + (5 + 10))) + (k5 + (k6 + 3)), (k1 + (1 + (8 + 10))) + (k5 + (k6 + 3)),
    by omega, by omega,
    (msteps_coldSignImage_to_coldSteps (h1.run.trans (r2.trans (r3.trans h4.run)))).trans
      (run5.trans (run6.trans (msteps_coldSignImage_to_coldSteps h7.run))),
    E7, P.move tbl hT stable, Select.update hT P I hy mv old ?_, ⟨?_, ?_, ?_⟩,
    g13.trans g7 (by decide) (by decide), o7, ?_⟩
  · intro a ha al
    have q := m5 a ha al
    simp only [gm, m4, mm] at q
    have w := m6 a (by omega)
    simp only [gm] at w ⊢
    rw [m7, w, q]
  · rw [e8, r68]; exact ad8 _ _
  · rw [g7 _ (by decide), k3 _ (by simp), A1.2, Nat.add_sub_cancel]; rfl
  · rw [g7 _ (by decide), k3 _ (by simp), e27, Nat.add_sub_cancel]
  · rw [h7.pc]
    by_cases c : i + 1 < 2 * T.tip0
    · rw [if_pos c, if_pos (c7.2 c)]
    · rw [if_neg c, if_neg fun h => c (c7.1 h)]

private theorem ftsSelect_loop_cold {T : Tab} {u pos : Nat} (tbl : Table T u pos)
    (hT : TabOK T) (hM : TabM M_vm T) (hb : T.F + 144 ≤ T.tb)
    {tl tr : Tr} {l r : PSt} {x1 x2 : Nat} : ∀ (N : Nat) {s : MachineState} {i : Nat},
    i + (N + 1) = 2 * T.tip0 → 2 ≤ i →
    Select.Source T u tl tr l r x1 x2 s → Env T s → Lvl T s i → Select.Inv T l r x1 x2 s i → s.pc = ad bS 85 →
    ∃ w n' k', n' ≤ k' ∧ k' ≤ 60 * (N + 1) ∧ ColdSteps s n' k' w ∧ Env T w ∧ Select.Inv T l r x1 x2 w (2 * T.tip0) ∧
      Select.Source T u tl tr l r x1 x2 w ∧ RegsPreserved pkCl s w ∧ MemEqOutside (Select.area T) s w ∧ w.pc = ad bS 114 := by
  intro N
  induction N with
  | zero =>
    intro s i hN i2 P E L I hpc
    obtain ⟨w, n', k', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := ftsSelect_round_cold tbl hT hM hb P i2 (by omega) E L I hpc
    rw [if_neg (by omega)] at h10
    rw [show i + 1 = 2 * T.tip0 by omega] at h6
    exact ⟨w, n', k', h1, by omega, h3, h4, h6, h5, h8, h9, h10⟩
  | succ N ih =>
    intro s i hN i2 P E L I hpc
    obtain ⟨w, n', k', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := ftsSelect_round_cold tbl hT hM hb P i2 (by omega) E L I hpc
    rw [if_pos (by omega)] at h10
    obtain ⟨v, n2, k2, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := ih (by omega) (by omega) h5 h4 h7 h6 h10
    exact ⟨v, n' + n2, k' + k2, by omega, by rw [Nat.mul_succ]; omega, h3.trans a3, a4, a5, a6, h8.trans a7 (by simp) (by simp), h9.trans a8, a9⟩

private theorem ftsSelect_run_cold {T : Tab} {u pos β x1 x2 : Nat} {tl tr : Tr} {l r : PSt} {s : MachineState}
    (tbl : Table T u pos) (hT : TabOK T) (hM : TabM M_vm T) (hb : T.F + 144 ≤ T.tb)
    (shape : ftsShape u = .join β (mTop 4) tl tr)
    (P : Select.Source T u tl tr l r x1 x2 s) (E : Env T s)
    (r9 : s.getReg .x9 = W T.tb) (w1 : gm s (T.hp + 88) = W x1) (w2 : gm s (T.hp + 120) = W x2)
    (hpc : s.pc = ad bS 83) :
    ∃ v n' k', n' ≤ k' ∧ k' + 60 ≤ 120 * T.tip0 ∧ ColdSteps s n' k' v ∧
      v.pc = ad bS 346 ∧ v.getReg .x2 = s.getReg .x2 ∧ v.getReg .x10 = 1#64 ∧
      RegsPreserved allClob s v ∧ MemEqOutside (Select.area T) s v ∧
      PairFAt v (W T.hp) u (l.pick x1, r.pick x2) := by
  have h0 := hT.tip0
  have hF := hT.F
  obtain ⟨s1, h1, e8, e27, m1⟩ := Top.tP0M (M := M_vm) coldSearch101 s hpc
  have e9 := (h1.keep .x9).trans r9
  have E1 : Env T s1 := Env.out (rs := []) E hT (fun q hq => h1.regs q (by revert q; decide)) (fun a _ => m1 a) (by simp) (by simp)
  have rt : ∀ j y e, Sel2 l r x1 x2 j y e → j / 2 < 2 → gm s (T.hp + 32 * j + 24) = BitVec.ofNat 64 y := fun j y e hj lt => by
    have nd := (P.at hj).1.1
    rcases hj with h | h
    · rcases Sel.up h with ⟨rfl, rfl⟩ | ⟨y', e', h1, -⟩
      · exact w1
      · have := (P.at (.inl h1)).1.1; omega
    · rcases Sel.up h with ⟨rfl, rfl⟩ | ⟨y', e', h1, -⟩
      · exact w2
      · have := (P.at (.inr h1)).1.1; omega
  obtain ⟨w, n', k', a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := ftsSelect_loop_cold tbl hT hM hb (2 * T.tip0 - 3) (i := 2) (by omega) le_rfl
    (P.move tbl hT (Scan.stableEq m1)) E1 ⟨e8, e9, e27⟩
    ⟨⟨fun j y e hj lt => (m1 _).trans (rt j y e hj lt), fun j y e hj lt => by have := (P.at hj).1.1; omega⟩,
      fun j y e hj lt => by have := (P.at hj).1.1; omega⟩ h1.pc
  obtain ⟨v, h2, e10, m2⟩ := ftsSelect_runPE_cold w a9
  have fin : ∀ j y e, Sel2 l r x1 x2 j y e → gm v (T.hp + 32 * j + 24) = BitVec.ofNat 64 y ∧ NodeAt v (BitVec.ofNat 64 (T.hp + 32 * j)) e.v := fun j y e hj => by
    have nd := (P.at hj).1.2
    refine ⟨(m2 _).trans (a5.ix j y e hj (by omega)), ?_⟩
    have := a5.nv j y e hj nd
    unfold NodeAt at this ⊢
    simpa only [m2] using this
  have fm : ∀ j y e, Sel2 l r x1 x2 j y e → T.tip0 / 2 ≤ j → NodeAt v (W (opening j)) e.mid := by
    intro j y e hj hi
    have := a5.mid j y e hj (P.at hj).1.2 hi
    unfold NodeAt at this ⊢
    simpa only [m2] using this
  refine ⟨v, 2 + (n' + 2), 2 + (k' + 2), by omega, by omega,
    (msteps_coldSignImage_to_coldSteps h1.run).trans (a3.trans (msteps_coldSignImage_to_coldSteps h2.run)),
    h2.pc, ?_, e10, ?_, fun a ha => (m2 a).trans ((a8 a ha).trans (m1 a)), ?_,
    vt_of fun j y e hj => fin j y e (.inl hj), vt_of fun j y e hj => fin j y e (.inr hj),
    Select.mids tbl P.wl (by decide) (by change 1 + (u + 1) = u + 2; omega) fun j y e hj => fm j y e (.inl hj),
    Select.mids tbl P.wr (by decide) (by change 1 + (u + 1) = u + 2; omega) fun j y e hj => fm j y e (.inr hj)⟩
  · rw [h2.keep .x2, a7 _ (by decide), h1.keep .x2]
  · exact (h1.regs.trans a7 (c := allClob) (by decide) (by decide)).trans h2.regs (by decide) (by decide)
  · rw [shape]; exact ⟨pick P.wl P.h1, pick P.wr P.h2⟩

/-- Cold tree selection for FTS Tree F (word 82 to 346, state 1). -/
theorem ftsSelect_clean_cold {T : Tab} {u pos β treeNo lf cr rowAddr x1 x2 : Nat}
    {tl tr : Tr} {l r : PSt} {a : BitVec 256} {ds : List Nat} {s : MachineState}
    (tbl : Table T u pos) (g : GU T ⟨0, treeNo, lf, cr, rowAddr⟩)
    (hM : TabM M_vm T) (hF_safe : T.F + 144 ≤ VM_LO ∨ VM_HI ≤ T.F) (htb_safe : T.tb + 32 ≤ VM_LO ∨ VM_HI ≤ T.tb)
    (shape : ftsShape u = .join β (mTop 4) tl tr) (hpc : s.pc = ad bS 82)
    (f : Flg T s) (w : ub s 144 = 1#64) (P : Select.Source T u tl tr l r x1 x2 s)
    (w1 : gm s (T.hp + 88) = W x1) (w2 : gm s (T.hp + 120) = W x2)
    (hd : decodeHWotsTarget 0 cr a = some ds) (hw : WDigs s ds (htL 0)) :
    ∃ v n k, n ≤ k ∧ k ≤ 120 * T.tip0 ∧ ColdSteps s n k v ∧
      FinF T u cr s v (some ((l.pick x1, r.pick x2), a)) := by
  have h1 := g.nums; have h2 := g.hp; have h4 := tbl.small
  have hB : UB = 0x4900 := rfl
  obtain ⟨t, m, e9⟩ := mvClean_cold g.ok f hpc hF_safe htb_safe w
  obtain ⟨k0, hk0, q0⟩ := m.run
  have E := mvCold_env g m f.env
  have st : Scan.Stable s t := fun a _ h => mv_keep m.mem a (by omega)
  obtain ⟨v, n, k, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := ftsSelect_run_cold tbl g.ok hM g.tb shape
    (P.move tbl g.ok st) E e9 ((mv_keep m.mem _ (by omega)).trans w1)
    ((mv_keep m.mem _ (by omega)).trans w2) m.pc
  have mem : MemEqOutside (writes T) t v := out_sub b8 (by
    simp only [Select.area, pkW, writes, RU, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      exists_eq_or_imp, exists_eq_left]; omega)
  refine ⟨v, _, _, ?_, ?_, q0.trans b3, b4, b5.trans E.sp, (mvCold_all m).trans b7 (fun _ h => h) (fun _ h => h),
    (ru (mv_RU m.mem)).trans mem, b6, b9, ?_⟩
  · omega
  · omega
  rw [hd]; exact digs_keep (y := 0) (by decide) b8
    (by simp only [Select.area, pkW, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega)
    (digs_keep (y := 0) (by decide) m.mem (by simp) hw)

/-- Hybrid acceptance for FTS Tree F (word 69 to 346, state 1) in `SG_CB_REGS`. -/
theorem ftsAccept_hyb {T : Tab} {u pos β cr tree lf rowAddr : Nat} {tl tr : Tr}
    {s : MachineState} {h : HalfP} {p : Nat × Nat} {a : BitVec 256} {wd : List Nat}
    (tbl : Table T u pos) (g : GU T ⟨0, tree, lf, cr, rowAddr⟩)
    (hM : TabM M_vm T) (hF_safe : T.F + 144 ≤ VM_LO ∨ VM_HI ≤ T.F) (htb_safe : T.tb + 32 ≤ VM_LO ∨ VM_HI ≤ T.tb)
    (lim : Lim T) (shape : ftsShape u = .join β (mTop 4) tl tr)
    (pc : s.pc = ad bS 69) (f : Flg T s) (e9 : s.getReg .x9 = W T.tb)
    (H : HalfF T β (mTop 4) tl tr 1 (u + 2) 0 [] h s)
    (vl : Valid (u + 1) tl h.l) (vr : Valid (u + 1) tr h.r)
    (hp : p ∈ h.q) (w : ub s 144 = 1#64)
    (w1 : gm s (T.hp + 88) = W p.1) (w2 : gm s (T.hp + 120) = W p.2)
    (hd : decodeHWotsTarget 0 cr a = some wd) (hw : WDigs s wd (htL 0)) :
    HybRunAt SG_CB_REGS s (pure ())
      ((42 + ftsTwHostC T (2 * T.tip0 - 2) 2) + 21 * (120 * T.tip0))
      (fun v _ ch =>
        ch.cycles ≤ 42 + ftsTwHostC T (2 * T.tip0 - 2) 2 + 2520 * T.tip0 ∧
        ch.blocks = 0 ∧ ch.calls = 0 ∧
        FinF T u cr s v (if h.l.twins || h.r.twins then none else some ((h.l.pick p.1, h.r.pick p.2), a))) := by
  have fits := tbl.sits
  rw [shape] at fits
  have ev : Even (.join β (mTop 4) tl tr) (.join [] h.l h.r h.s h.q) :=
    ⟨Nat.zero_le _, H.ll, H.lr, H.el, H.er⟩
  have rows : Scan.Rows T s (.join [] h.l h.r h.s h.q) :=
    ⟨fun i nd => Scan.existsAt fits ev (sub_one i (by have := nd.1; omega)) nd.2,
     fun _ _ => Scan.lists tbl fits le_rfl (by simp; decide) H.stored ev⟩
  have h1 := g.nums; have h2 := g.hp; have h3 := g.F; have h4 := tbl.small
  have hB : UB = 0x4900 := rfl
  refine (ftsScan_check_hyb tbl g.ok hM hF_safe lim pc f.env e9 rows).then_steps_var (Or.inr rfl) (M := 120 * T.tip0) ?_
  rintro t _ c ⟨hcy, hbl, hcl, E, r, o, res⟩ _
  have F : Flg T t := ⟨E, (keepRetry g.ok o _ (by omega)).trans f.tb, f.fl⟩
  have w' : ub t 144 = 1#64 := (keepRetry g.ok o _ (by omega)).trans w
  rcases res with ⟨pu, m, tw⟩ | ⟨pu, tw⟩
  · have pa := H.stored.lazy.2.2.2.2.1 p hp
    simp only [low_es, List.length_map] at pa
    have src : Select.Source T u tl tr h.l h.r p.1 p.2 t :=
      ⟨vl, vr, pa.1, pa.2, by
        have R := rows.move tbl g.ok m
        exact ⟨fun i nd => by simpa only [Select.tree, AtE] using R.ex i nd,
          fun i es a => R.row i es (by simpa only [Select.tree, AtE] using a)⟩⟩
    obtain ⟨v, n, k, c1, c2, c3, c4⟩ := ftsSelect_clean_cold tbl g hM hF_safe htb_safe shape pu F w' src
      ((keepRetry g.ok o _ (by omega)).trans w1) ((keepRetry g.ok o _ (by omega)).trans w2) hd
      (digs_keep (y := 0) (by decide) o (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega) hw)
    rw [tw]
    exact ⟨n, k, v, by omega, c3, fun hk hc hkle hcle =>
      ⟨by simp [ExecCost.add]; omega, by simp [ExecCost.add, hbl], by simp [ExecCost.add, hcl], c4.of r (ru (wr_RU o))⟩⟩
  · obtain ⟨v, m, e, -, -⟩ := mvStop_cold g.ok F pu hF_safe htb_safe
    obtain ⟨k0, hk0, q0⟩ := m.run
    rw [tw]
    exact ⟨k0, k0, v, by omega, q0, fun hk hc hkle hcle =>
      ⟨by simp [ExecCost.add]; omega, by simp [ExecCost.add, hbl], by simp [ExecCost.add, hcl],
       (⟨m.pc, (mvCold_env g m E).sp, mvCold_all m, ru (mv_RU m.mem), e⟩ : FinF T u cr t v none).of r (ru (wr_RU o))⟩⟩

/-- Hybrid acceptance + epilogue for FTS Tree F (word 69 → `*(T.F) &&& ~~~1#64`, e.g. `SG_CB_EXIT_PC`). -/
theorem accExit_fts_hyb {T : Tab} {u pos β cr tree lf rowAddr : Nat} {tl tr : Tr}
    {s : MachineState} {h : HalfP} {p : Nat × Nat} {a : BitVec 256} {wd : List Nat}
    (tbl : Table T u pos) (g : GU T ⟨0, tree, lf, cr, rowAddr⟩)
    (hM : TabM M_vm T) (hF_safe : T.F + 144 ≤ VM_LO ∨ VM_HI ≤ T.F) (htb_safe : T.tb + 32 ≤ VM_LO ∨ VM_HI ≤ T.tb)
    (lim : Lim T) (shape : ftsShape u = .join β (mTop 4) tl tr)
    (pc : s.pc = ad bS 69) (f : Flg T s) (e9 : s.getReg .x9 = W T.tb)
    (H : HalfF T β (mTop 4) tl tr 1 (u + 2) 0 [] h s)
    (vl : Valid (u + 1) tl h.l) (vr : Valid (u + 1) tr h.r)
    (hp : p ∈ h.q) (w : ub s 144 = 1#64)
    (w1 : gm s (T.hp + 88) = W p.1) (w2 : gm s (T.hp + 120) = W p.2)
    (hd : decodeHWotsTarget 0 cr a = some wd) (hw : WDigs s wd (htL 0)) :
    let y := if h.l.twins || h.r.twins then none else some ((h.l.pick p.1, h.r.pick p.2), a)
    HybRunAt SG_CB_REGS s (pure ())
      (((42 + ftsTwHostC T (2 * T.tip0 - 2) 2) + 21 * (120 * T.tip0)) + 21 * 15)
      (fun v _ ch =>
        ch.cycles ≤ 357 + ftsTwHostC T (2 * T.tip0 - 2) 2 + 2520 * T.tip0 ∧
        ch.blocks = 0 ∧ ch.calls = 0 ∧
        v.pc = s.getMem (BitVec.ofNat 64 T.F) &&& ~~~1#64 ∧
        v.getReg .x2 = BitVec.ofNat 64 (T.F + 144) ∧
        MemEqOutside (writes T) s v ∧
        result v (W T.hp) u cr y) := by
  intro y
  have h1 := g.nums; have h2 := g.hp; have hF := g.ok.F
  have hB : UB = 0x4900 := rfl; have hR : RETRY_END = 0x610000 := rfl
  have hMem : MEMORY_BYTES = 2 ^ 24 := rfl
  refine (ftsAccept_hyb tbl g hM hF_safe htb_safe lim shape pc f e9 H vl vr hp w w1 w2 hd hw).then_steps_var (Or.inr rfl) (M := 15) ?_
  rintro u _ c ⟨hcy, hbl, hcl, fin⟩ _
  obtain ⟨v, qv, pv, spv, x10v, mv⟩ := epilogue_cold hF.1 (by omega) hF_safe fin.pc fin.sp
  have hmemF : u.getMem (BitVec.ofNat 64 T.F) = s.getMem (BitVec.ofNat 64 T.F) := by
    apply fin.mem
    intro r hr
    rw [tn (by omega)]
    simp only [writes, RU, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  exact ⟨15, 15, v, le_rfl, qv, fun hk hc hkle hcle =>
    ⟨by simp [ExecCost.add]; omega, by simp [ExecCost.add, hbl], by simp [ExecCost.add, hcl],
     pv.trans (by rw [hmemF]), spv, fun a ha => (mv a).trans (fin.mem a ha), result.keep mv x10v fin.res⟩⟩

end FtsCold

/-! ### Part D: Piece 3 — HT Tip Callback (`ms_htip_ht_cb`) -/

/-- Cold+native HT tip callback (`SG_PC_ms_htip` for `T.few = false`), polymorphic over `rb ∈ {SG_VM_REGS, SG_CB_REGS}`. -/
theorem ms_htip_ht_cb {rb : Word} (hrb : validRegBase rb) {T : Tab}
    (hT : TabOK T) (hM : TabM M_vm T)
    (s : MachineState) (hpc : s.pc = SG_PC_ms_htip) (hE : Env T s) {i n : Nat}
    (hi : T.tip0 ≤ i) (hi2 : i < 2 * T.tip0) (hd : i.log2 < 2 + T.extra)
    (hat : AtN T s i) (h25 : s.getReg .x25 = BitVec.ofNat 64 n)
    {q : Node → Node → Query} (hq : TipAsk T i n q) :
    HybRunAt rb s (hQuery (q (T.inp i).1 (T.inp i).2)) 1584 (fun t a c =>
      c.cycles ≤ 1409 + ORACLE_QUERY_RISCV_CYCLES ∧ c.blocks = 1 ∧ c.calls ≤ 1 ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = nodeLo0 (merkleNodeOf a) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf a) ∧
      t.getReg .x12 = 0#64 ∧
      RegsPreserved hCl s t ∧
      MemEqOutside [(0x1000, 0x1060), (T.F + 120, T.F + 128)] s t) := by
  have hrun := Z.sharedTipI (I := SimImpl.hybAt rb hrb) srCold_sign.toSrCold
    (srHashOps_hybAt rb hrb) hT hM s (hpc.trans (by decide)) hE hi hi2 hd hat h25 hq rfl
  refine hrun.conseq (by decide) ?_
  rintro t a ch ⟨cg, ⟨k, hk, _, hcy, hbl, hpc', r10, r11, r12, hregs, hmem⟩, hok⟩ _
  have hch_bl : ch.blocks = 1 := hok.2.2.2.2.2.1.trans hbl
  have hch_cl : ch.calls ≤ 1 := by
    have h1 := hok.2.2.1
    have h2 := hok.2.2.2.2.2.2
    omega
  exact ⟨by have := hok.2.2.2.2.1; unfold ORACLE_QUERY_RISCV_CYCLES at hcy this ⊢; omega,
         hch_bl, hch_cl, hpc', r10, r11, r12, hregs, hmem⟩

end HybridWave2A

end ShrincsGolfCandidate.S2769.Machine.Sr.UO
