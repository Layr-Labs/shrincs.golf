import ShrincsGolfCandidate.Match.Machine.WotsDpRows
import ShrincsGolfCandidate.Match.Machine.WotsDpUnrank

/-! # Lane W: counting tables and word decoding (sign and verify) -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2769.Machine.HybridSafe

set_option maxRecDepth 8000

/-- `build_dp0_only` with 11 rows, for the table of layer `l` (even layers: w = 54, odd layers: w = 43). -/
theorem buildDp_spec {image : Image} {b : Word} (hc : CodeAt image b CODE_build_dp0_only) (s : MachineState) (hpc : s.pc = b) (l : Nat) (hl : l < 4)
    (hz : ∀ a : Word, dpA l ≤ a.toNat → a.toNat < dpA l + 0x18000 → s.getMem a = 0) (ha0 : s.getReg .x10 = BitVec.ofNat 64 (dpA l))
    (ha1 : s.getReg .x11 = 11#64) (ha2 : s.getReg .x12 = BitVec.ofNat 64 (htW l)) :
    ∃ t k cyc, k ≤ 32000 ∧ cyc ≤ 32000 ∧ Steps image s k cyc t ∧ Ret s t leafClob [(dpA l, dpA l + 0x18000)] ∧ DpInMem t (dpA l) (htW l) (htV l) :=
  let ⟨t, k, cyc, hk, hcyc, st, rt, dp, _⟩ := WDp.build_run hc s hpc l hl hz ha0 ha1 ha2 32000 (by interval_cases l <;> decide)
  ⟨t, k, cyc, hk, hcyc, st, rt, dp⟩

/-- The same with the bound of one layer: the odd layers (w = 43, sum 400) take at most 19,300 steps, the even ones 23,100. -/
theorem buildDp_specD {image : Image} {b : Word} (hc : CodeAt image b CODE_build_dp0_only) (s : MachineState) (hpc : s.pc = b) (l : Nat) (hl : l < 4)
    (D : Nat) (hD : WDp.rowsCost (htW l) 11 0 + 8 ≤ D)
    (hz : ∀ a : Word, dpA l ≤ a.toNat → a.toNat < dpA l + 0x18000 → s.getMem a = 0) (ha0 : s.getReg .x10 = BitVec.ofNat 64 (dpA l))
    (ha1 : s.getReg .x11 = 11#64) (ha2 : s.getReg .x12 = BitVec.ofNat 64 (htW l)) :
    ∃ t k cyc, k ≤ D ∧ cyc ≤ D ∧ Steps image s k cyc t ∧ Ret s t leafClob [(dpA l, dpA l + 0x18000)] ∧ DpInMem t (dpA l) (htW l) (htV l) :=
  let ⟨t, k, cyc, hk, hcyc, st, rt, dp, _⟩ := WDp.build_run hc s hpc l hl hz ha0 ha1 ha2 D hD
  ⟨t, k, cyc, hk, hcyc, st, rt, dp⟩

/-- `build_dp0_only` never writes `a1`: the row count is still in it on return. -/
theorem buildDp_spec11 {image : Image} {b : Word} (hc : CodeAt image b CODE_build_dp0_only) (s : MachineState) (hpc : s.pc = b) (l : Nat) (hl : l < 4)
    (hz : ∀ a : Word, dpA l ≤ a.toNat → a.toNat < dpA l + 0x18000 → s.getMem a = 0) (ha0 : s.getReg .x10 = BitVec.ofNat 64 (dpA l))
    (ha1 : s.getReg .x11 = 11#64) (ha2 : s.getReg .x12 = BitVec.ofNat 64 (htW l)) :
    ∃ t k cyc, k ≤ 32000 ∧ cyc ≤ 32000 ∧ Steps image s k cyc t ∧ Ret s t leafClob [(dpA l, dpA l + 0x18000)] ∧ DpInMem t (dpA l) (htW l) (htV l) ∧
      t.getReg .x11 = 11#64 :=
  WDp.build_run hc s hpc l hl hz ha0 ha1 ha2 32000 (by interval_cases l <;> decide)

/-- A table for larger sums serves smaller ones: layers 0 and 2 (sum 444) share one table. -/
theorem dpInMem_mono {s : MachineState} {b w V V' : Nat} (h : DpInMem s b w V) (hV : V' ≤ V) : DpInMem s b w V' :=
  fun k hk x hx => h k hk x (hx.trans hV)

/-- `unrank_wots` (with `unrank_half` and `divmod_128_64`): the word of number `rk`. -/
theorem unrankWots_spec_cost {image : Image} {b : Word} (hW : WotsAt image b) (s : MachineState) (hpc : s.pc = b + WOTS_unrank_wots) (l rk : Nat) (m : Word)
    (hl : l < 4) (hrk : rk < N_HTX l) (hm : MetaAt s m l) (hm8 : m.toNat % 8 = 0) (hmlo : (s.getReg .x2).toNat ≤ m.toNat)
    (hmhi : m.toNat + 128 ≤ MEMORY_BYTES) (hdp : DpInMem s (dpA l) (htW l) (htV l)) (hsp : StackOK s 48)
    (hgp : s.getReg .x3 = 0x1000#64)
    (ha0 : s.getReg .x10 = m) (ha1 : s.getReg .x11 = BitVec.ofNat 64 rk) (ha2 : s.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64)) :
    ∃ t k cyc, k ≤ 11500 ∧ cyc ≤ WDp.unrankCycles l ∧ Steps image s k cyc t ∧ Ret s t callerClob [(0x1260, 0x1260 + 8 * htL l), stk s 48] ∧
      WDigs t (unrankWots l rk) (htL l) :=
  WDp.unrank_run hW s hpc hgp l rk m hl hrk hm hm8 hmlo hmhi hdp hsp ha0 ha1 ha2

theorem unrankWots_spec_costV {image : Image} {b : Word} (hW : WotsAtV image b) (s : MachineState) (hpc : s.pc = b + WOTS_unrank_wotsV) (l rk : Nat) (m : Word)
    (hl : l < 4) (hrk : rk < N_HTX l) (hm : MetaAt s m l) (hm8 : m.toNat % 8 = 0) (hmlo : (s.getReg .x2).toNat ≤ m.toNat)
    (hmhi : m.toNat + 128 ≤ MEMORY_BYTES) (hdp : DpInMem s (dpA l) (htW l) (htV l)) (hsp : StackOK s 48)
    (hgp : s.getReg .x3 = 0x1000#64)
    (ha0 : s.getReg .x10 = m) (ha1 : s.getReg .x11 = BitVec.ofNat 64 rk) (ha2 : s.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64)) :
    ∃ t k cyc, k ≤ 11500 ∧ cyc ≤ WDp.unrankCycles l ∧ Steps image s k cyc t ∧ Ret s t callerClob [(0x1260, 0x1260 + 8 * htL l), stk s 48] ∧
      WDigs t (unrankWots l rk) (htL l) :=
  WDp.unrank_runV hW s hpc hgp l rk m hl hrk hm hm8 hmlo hmhi hdp hsp ha0 ha1 ha2

theorem unrankWots_spec {image : Image} {b : Word} (hW : WotsAt image b) (s : MachineState) (hpc : s.pc = b + WOTS_unrank_wots) (l rk : Nat) (m : Word)
    (hl : l < 4) (hrk : rk < N_HTX l) (hm : MetaAt s m l) (hm8 : m.toNat % 8 = 0) (hmlo : (s.getReg .x2).toNat ≤ m.toNat)
    (hmhi : m.toNat + 128 ≤ MEMORY_BYTES) (hdp : DpInMem s (dpA l) (htW l) (htV l)) (hsp : StackOK s 48)
    (hgp : s.getReg .x3 = 0x1000#64)
    (ha0 : s.getReg .x10 = m) (ha1 : s.getReg .x11 = BitVec.ofNat 64 rk) (ha2 : s.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64)) :
    ∃ t k cyc, k ≤ 11500 ∧ cyc ≤ 12350 ∧ Steps image s k cyc t ∧ Ret s t callerClob [(0x1260, 0x1260 + 8 * htL l), stk s 48] ∧
      WDigs t (unrankWots l rk) (htL l) := by
  obtain ⟨t, k, cyc, hk, hc, st, ret, digs⟩ :=
    unrankWots_spec_cost hW s hpc l rk m hl hrk hm hm8 hmlo hmhi hdp hsp hgp ha0 ha1 ha2
  have hb : WDp.unrankCycles l ≤ 12350 := by interval_cases l <;> decide
  exact ⟨t, k, cyc, hk, hc.trans hb, st, ret, digs⟩

theorem buildDp_spec11_psteps {image : Image} {P : Word → Prop} {b : Word} (hc : CodeAt image b CODE_build_dp0_only)
    (hP : ∀ i < CODE_build_dp0_only.length, P (b + BitVec.ofNat 64 (4 * i))) (s : MachineState) (hpc : s.pc = b) (l : Nat) (hl : l < 4)
    (hz : ∀ a : Word, dpA l ≤ a.toNat → a.toNat < dpA l + 0x18000 → s.getMem a = 0) (ha0 : s.getReg .x10 = BitVec.ofNat 64 (dpA l))
    (ha1 : s.getReg .x11 = 11#64) (ha2 : s.getReg .x12 = BitVec.ofNat 64 (htW l)) :
    ∃ t k cyc, k ≤ 32000 ∧ cyc ≤ 32000 ∧ PSteps image P s k cyc t ∧ Ret s t leafClob [(dpA l, dpA l + 0x18000)] ∧ DpInMem t (dpA l) (htW l) (htV l) ∧
      t.getReg .x11 = 11#64 :=
  WDp.build_run_psteps hc hP s hpc l hl hz ha0 ha1 ha2 32000 (by interval_cases l <;> decide)

theorem buildDp_spec_psteps {image : Image} {P : Word → Prop} {b : Word} (hc : CodeAt image b CODE_build_dp0_only)
    (hP : ∀ i < CODE_build_dp0_only.length, P (b + BitVec.ofNat 64 (4 * i))) (s : MachineState) (hpc : s.pc = b) (l : Nat) (hl : l < 4)
    (hz : ∀ a : Word, dpA l ≤ a.toNat → a.toNat < dpA l + 0x18000 → s.getMem a = 0) (ha0 : s.getReg .x10 = BitVec.ofNat 64 (dpA l))
    (ha1 : s.getReg .x11 = 11#64) (ha2 : s.getReg .x12 = BitVec.ofNat 64 (htW l)) :
    ∃ t k cyc, k ≤ 32000 ∧ cyc ≤ 32000 ∧ PSteps image P s k cyc t ∧ Ret s t leafClob [(dpA l, dpA l + 0x18000)] ∧ DpInMem t (dpA l) (htW l) (htV l) :=
  let ⟨t, k, cyc, hk, hcyc, st, rt, dp, _⟩ := buildDp_spec11_psteps hc hP s hpc l hl hz ha0 ha1 ha2
  ⟨t, k, cyc, hk, hcyc, st, rt, dp⟩

end ShrincsGolfCandidate.S2769.Machine
