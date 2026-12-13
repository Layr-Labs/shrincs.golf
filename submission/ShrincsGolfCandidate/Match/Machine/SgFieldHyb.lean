import ShrincsGolfCandidate.Match.Machine.SgNatWrap
import ShrincsGolfCandidate.Match.Machine.TreeLeafFieldCoef
import ShrincsGolfCandidate.Match.Machine.HtVerDbl
import ShrincsGolfCandidate.Match.Machine.TreeAllAt

/-!
# Native `coefs_hyb` (`210,150` cycles!) + Hybrid `dbl_hyb` (`SgFieldHyb.lean`)

Runs `NAT_CODE_coefs` natively on `emuSignImage` via `HybRun.of_nat_sim` (saving `2.39B` cycles!)
and keeps `dbl_hyb` cold on `signImage`.
-/

namespace ShrincsGolfCandidate.S2769.Machine.SgFieldHyb

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgNat
open ShrincsGolfCandidate.S2769.Machine.SgNatWrap
open ShrincsGolfCandidate.S2769.Machine.FieldRun
open ShrincsGolfCandidate.S2769.Machine.TreeT
open ShrincsGolfCandidate.S2769.Scheme.Fold (leafFinM wireLeaf2)

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

private theorem dbl_cold_all : coldRangeBool SG_PC_dbl CODE_SG_dbl.length = true := by decide +kernel
private theorem dbl_cold (j : Nat) (hj : j < CODE_SG_dbl.length) :
    ColdPC (SG_PC_dbl + BitVec.ofNat 64 (4 * j)) := coldRangeBool_spec dbl_cold_all j hj

private theorem av8_low {a : Word} (h8 : a.toNat % 8 = 0) (hhi : a.toNat + 8 ≤ VM_LO) : safeAccessValid a 8 = true := by
  unfold safeAccessValid; have hmb : VM_LO ≤ MEMORY_BYTES := by decide
  rw [accessValid_of_nat a 8 (by omega) h8, Bool.true_and, safeWordBool_iff]; exact Or.inl (by omega)

private theorem av8_hi {a : Word} (h8 : a.toNat % 8 = 0) (hlo : VM_HI ≤ a.toNat) (hhi : a.toNat + 8 ≤ MEMORY_BYTES) : safeAccessValid a 8 = true := by
  unfold safeAccessValid
  rw [accessValid_of_nat a 8 hhi h8, Bool.true_and, safeWordBool_iff]; exact Or.inr hlo

private theorem av8_nat_low {n : Nat} (h8 : n % 8 = 0) (hhi : n + 8 ≤ VM_LO) : safeAccessValid (BitVec.ofNat 64 n) 8 = true := by
  have hmb : VM_LO < 2 ^ 64 := by decide
  have hlt : n < 2 ^ 64 := by omega
  exact av8_low (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact h8) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; exact hhi)

/-! ### Part 1: Native `NAT_CODE_coefs` (57w, no stack saves, 32-bit `DivBodyKg` loop!) on `emuSignImage` -/

private def n_cfP1 : List (BitVec 32) := (NAT_CODE_coefs.drop 29).take 1
private def n_cfP2 : List (BitVec 32) := (NAT_CODE_coefs.drop 31).take 4
shrincs_block n_cfSymP1 := symRun {} n_cfP1 0x1000#64 30
shrincs_block n_cfSymP2 := symRun {} n_cfP2 0x1000#64 30
private theorem n_cfIndP1 : allPcIndep n_cfP1 = true := by decide
private theorem n_cfIndP2 : allPcIndep n_cfP2 = true := by decide

/-- The hash input block without its header word. -/
def PrfBuf (s : MachineState) (seed : BitVec 128) (tree : Nat) : Prop :=
  s.getMem 0x1008#64 = BitVec.ofNat 64 tree ∧ s.getMem 0x1010#64 = seed.extractLsb' 0 64 ∧ s.getMem 0x1018#64 = seed.extractLsb' 64 64 ∧
    s.getMem 0x1020#64 = 0#64 ∧ s.getMem 0x1028#64 = 0#64 ∧ s.getMem 0x1030#64 = 0#64 ∧ s.getMem 0x1038#64 = 0#64

/-- Registers that stay fixed in the PRF loop. -/
def PrfRegs (s : MachineState) : Prop := s.getReg .x5 = 0#64 ∧ s.getReg .x7 = 0x10000000#64 ∧ s.getReg .x10 = 0x1000#64 ∧ s.getReg .x11 = 64#64

def prfClob : List Reg := [.x6, .x12, .x13]

theorem hdr_succ (l g c : Nat) (hc : c < 31) : packHdr0 TAG_PRF 0 l g c 0 0 + 0x10000000#64 = packHdr0 TAG_PRF 0 l g (c + 1) 0 0 := by
  unfold packHdr0
  rw [show (0x10000000#64 : Word) = BitVec.ofNat 64 (2 ^ 28) from rfl, bv_ofNat_add]
  refine congrArg (BitVec.ofNat 64) ?_; omega

theorem ge_dec (r : Nat) (hr : r < 13) : CmpOp.eval .ge (BitVec.ofNat 64 r + 18446744073709551615#64) 0#64 = decide (r ≠ 0) ∧
    ∀ r', r = r' + 1 → BitVec.ofNat 64 r + 18446744073709551615#64 = BitVec.ofNat 64 r' := by
  constructor
  · interval_cases r <;> rfl
  · rintro r' rfl
    apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega

theorem n_cf_turn {image : Image} {p : Word} (hc : CodeAt image p NAT_CODE_coefs) (seed : BitVec 128) (l tree g c r : Nat) (hcr : c + r < 13)
    (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 29)) (h6 : s.getReg .x6 = packHdr0 TAG_PRF 0 l g c 0 0) (hR : PrfRegs s)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 (0x4000 + 32 * c)) (h13 : s.getReg .x13 = BitVec.ofNat 64 r) (hB : PrfBuf s seed tree) :
    SimRun image s (hQuery (wirePrfHt l tree g c seed)) 6 (fun t a k =>
      t.pc = p + BitVec.ofNat 64 (4 * if r = 0 then 35 else 29) ∧ RegsPreserved prfClob s t ∧ t.getReg .x6 = packHdr0 TAG_PRF 0 l g (c + 1) 0 0 ∧
      t.getReg .x12 = BitVec.ofNat 64 (0x4000 + 32 * (c + 1)) ∧
      (∀ r', r = r' + 1 → t.getReg .x13 = BitVec.ofNat 64 r') ∧ (∀ i < 4, t.getMem (BitVec.ofNat 64 (0x4000 + 32 * c + 8 * i)) = a.extractLsb' (64 * i) 64) ∧
      MemEqOutside [(0x1000, 0x1008), (0x4000 + 32 * c, 0x4000 + 32 * (c + 1))] s t ∧ k = ⟨6, 5 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  obtain ⟨h5, h7, h10, h11⟩ := hR
  have s1 := symRun_reloc n_cfSymP1 n_cfIndP1 (CodeAt.sub hc 29 1 (by decide)) s hpc (by
    simp only [Result.obligs, n_cfSymP1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h10]; decide)
  generalize hq1 : n_cfSymP1.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 29) - 0x1000#64) = q1 at *
  have r1 : ∀ r, (n_cfSymP1.res.st.toState s q1).getReg r = s.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp)
  have a1 : (n_cfSymP1.res.st.toState s q1).getMem 0x1000#64 = packHdr0 TAG_PRF 0 l g c 0 0 := by
    have := read_reg n_cfSymP1.res.st s q1 .x10 0#64 (v := .reg .x6) rfl
    rw [h10] at this; exact this.trans h6
  have m1 : ∀ m, m ≠ 0x1000#64 → (n_cfSymP1.res.st.toState s q1).getMem m = s.getMem m := fun m hm => by
    rw [SymState.toState_getMem, memEval_eq_of_ne]
    intro kv hkv
    simp only [n_cfSymP1.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    subst hkv
    simpa only [Addr.eval, E.eval, h10, BitVec.add_zero] using hm
  have p1 : (n_cfSymP1.res.st.toState s q1).pc = p + BitVec.ofNat 64 (4 * 30) := hq1.symm.trans (bv_reloc_off p _ _ _ (by simp [n_cfSymP1.res, E.eval]))
  generalize n_cfSymP1.res.st.toState s q1 = t1 at *
  have hf : fetch image t1 = some (.base .ECALL) := (CodeAt.fetch_at hc 30 0x00000073#32 rfl t1 p1).trans decode_ecall
  have hMB : 0x200000 ≤ MEMORY_BYTES := by decide
  have hva : hashArgumentsValid t1 = true := hashArgumentsValid_of t1 0x1000#64 (BitVec.ofNat 64 (0x4000 + 32 * c)) 1 ((r1 _).trans h10) ((r1 _).trans h11) ((r1 _).trans h12)
    le_rfl (by decide) (by decide) (by rw [wof]; omega) (by rw [wof]; omega)
  have hq : hashInput t1 = wirePrfHt l tree g c seed := by
    unfold wirePrfHt wirePrf
    apply hashInput_eq_mkQuery t1 0x1000#64 1 le_rfl _ ((r1 _).trans h10) ((r1 _).trans h11) (by decide) (by decide)
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hB
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact a1
    · exact (m1 _ (by decide)).trans b1
    · exact (m1 _ (by decide)).trans b2
    · exact (m1 _ (by decide)).trans b3
    · exact (m1 _ (by decide)).trans b4
    · exact (m1 _ (by decide)).trans b5
    · exact (m1 _ (by decide)).trans b6
    · exact (m1 _ (by decide)).trans b7
  refine ((SimRun.steps_then s1 (SimRun.of_hash hf (by rw [r1, h5]) hva hq)).then_steps_var (M := 4) ?_).conseq (by simp [n_cfSymP1.res]) (fun _ _ _ h _ => h)
  rintro t a k ⟨k', ⟨rfl, rfl⟩, -, rfl⟩ -
  have hwo := writeHash_getMem_words t1 a
  have hwn := writeHash_getMem_ne t1 a
  have e12 := (r1 .x12).trans h12
  rw [e12] at hwo hwn
  have rz : ∀ r, (writeHash t1 a).getReg r = s.getReg r := fun r => (writeHash_getReg t1 a r).trans (r1 r)
  have pz : (writeHash t1 a).pc = p + BitVec.ofNat 64 (4 * 31) := by rw [writeHash_pc, p1, BitVec.add_assoc]; rfl
  generalize writeHash t1 a = z at *
  have s3 := symRun_reloc n_cfSymP2 n_cfIndP2 (CodeAt.sub hc 31 4 (by decide)) z pz (by simp [Result.obligs, n_cfSymP2.res, Oblig.all])
  obtain ⟨g1, g2⟩ := ge_dec r (by omega)
  have m3 := SymState.memEq_of_nil (st := n_cfSymP2.res.st) rfl z (n_cfSymP2.res.pc.eval z + (p + BitVec.ofNat 64 (4 * 31) - 0x1000#64))
  refine ⟨_, _, _, by simp [n_cfSymP2.res], s3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [SymState.toState_pc, n_cfSymP2.res, E.eval, BinOp.eval, rz, h13, g1, decide_eq_true_eq]
    by_cases h0 : r = 0
    · rw [if_pos h0, if_neg (by omega)]
      exact bv_reloc_off p _ _ _ (by decide)
    · rw [if_neg h0, if_pos h0]
      exact bv_reloc_off p _ _ _ (by decide)
  · intro r hr
    rw [SymState.regsPreserved (clob := prfClob) rfl z _ r hr, rz]
  · simp only [SymState.toState_getReg, n_cfSymP2.res, RegFile.get, E.eval, BinOp.eval, rz, h6, h7]
    exact hdr_succ l g c (by omega)
  · simp only [SymState.toState_getReg, n_cfSymP2.res, RegFile.get, E.eval, BinOp.eval, rz, h12]
    exact bv_ofNat_add _ 32
  · intro r' hr'
    simp only [SymState.toState_getReg, n_cfSymP2.res, RegFile.get, E.eval, BinOp.eval, rz, h13]
    exact g2 r' hr'
  · intro i hi
    rw [m3, ← bv_ofNat_add]
    interval_cases i
    · exact (congrArg z.getMem (BitVec.add_zero _)).trans hwo.1
    · exact hwo.2.1
    · exact hwo.2.2.1
    · exact hwo.2.2.2
  · intro m hm
    have h1 := hm _ (List.mem_cons_self ..)
    have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only at h1 h2
    have hk : ∀ k < 32, m ≠ BitVec.ofNat 64 (0x4000 + 32 * c) + BitVec.ofNat 64 k := by
      rintro k hk rfl
      rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)] at h2; omega
    rw [m3, hwn m (fun h => hk 0 (by omega) (h.trans (BitVec.add_zero _).symm)) (hk 8 (by omega)) (hk 16 (by omega)) (hk 24 (by omega)), m1]
    rintro rfl
    exact absurd h1 (by decide)
  · simp [ExecCost.add, n_cfSymP1.res, n_cfSymP2.res]; omega

/-! ### All calls -/

theorem n_cf_prf {image : Image} {p : Word} (hc : CodeAt image p NAT_CODE_coefs) (seed : BitVec 128) (l tree g : Nat) :
    ∀ r c, c + r < 13 → ∀ s : MachineState, s.pc = p + BitVec.ofNat 64 (4 * 29) → s.getReg .x6 = packHdr0 TAG_PRF 0 l g c 0 0 → PrfRegs s →
      s.getReg .x12 = BitVec.ofNat 64 (0x4000 + 32 * c) → s.getReg .x13 = BitVec.ofNat 64 r → PrfBuf s seed tree →
      SimRun image s (seqM (fun c => hQuery (wirePrfHt l tree g c seed)) (r + 1) c) (6 * (r + 1)) (fun t as k =>
        t.pc = p + BitVec.ofNat 64 (4 * 35) ∧ RegsPreserved prfClob s t ∧ t.getReg .x12 = BitVec.ofNat 64 (0x4000 + 32 * (c + r + 1)) ∧ as.length = r + 1 ∧
        (∀ j < r + 1, ∀ i < 4, t.getMem (BitVec.ofNat 64 (0x4000 + 32 * (c + j) + 8 * i)) = (as.getD j 0).extractLsb' (64 * i) 64) ∧
        MemEqOutside [(0x1000, 0x1008), (0x4000 + 32 * c, 0x4000 + 32 * (c + r + 1))] s t ∧
        k = ⟨6 * (r + 1), (5 + ORACLE_QUERY_RISCV_CYCLES) * (r + 1), r + 1, r + 1⟩) := by
  intro r
  induction r with
  | zero =>
    intro c hcr s hpc h6 hR h12 h13 hB
    have h := (n_cf_turn hc seed l tree g c 0 hcr s hpc h6 hR h12 h13 hB).map (fun a => [a])
    have e : seqM (fun c => hQuery (wirePrfHt l tree g c seed)) (0 + 1) c = (fun a => [a]) <$> hQuery (wirePrfHt l tree g c seed) := by
      simp [seqM]
    rw [e]
    refine h.conseq (by omega) ?_
    rintro t as k ⟨a, ⟨pt, rt, -, e12, -, wt, mt, rfl⟩, rfl⟩ -
    refine ⟨pt, rt, e12, rfl, fun j hj i hi => ?_, mt, by simp⟩
    obtain rfl : j = 0 := by omega
    exact wt i hi
  | succ r ih =>
    intro c hcr s hpc h6 hR h12 h13 hB
    have h := (n_cf_turn hc seed l tree g c (r + 1) hcr s hpc h6 hR h12 h13 hB).bind
      (ideal₂ := fun a => (fun as => a :: as) <$> seqM (fun c => hQuery (wirePrfHt l tree g c seed)) (r + 1) (c + 1)) (m₂ := 6 * (r + 1))
      (P₂ := fun t a k1 u bs k => ∃ as, (u.pc = p + BitVec.ofNat 64 (4 * 35) ∧ RegsPreserved prfClob t u ∧ u.getReg .x12 = BitVec.ofNat 64 (0x4000 + 32 * (c + 1 + r + 1)) ∧
        as.length = r + 1 ∧ (∀ j < r + 1, ∀ i < 4, u.getMem (BitVec.ofNat 64 (0x4000 + 32 * (c + 1 + j) + 8 * i)) = (as.getD j 0).extractLsb' (64 * i) 64) ∧
        MemEqOutside [(0x1000, 0x1008), (0x4000 + 32 * (c + 1), 0x4000 + 32 * (c + 1 + r + 1))] t u ∧
        k = ⟨6 * (r + 1), (5 + ORACLE_QUERY_RISCV_CYCLES) * (r + 1), r + 1, r + 1⟩) ∧ bs = a :: as)
      (by
        rintro t a k ⟨pt, rt, e6, e12, e13, wt, mt, -⟩ -
        have hM : ∀ m : Word, (m.toNat < 0x1000 ∨ 0x1008 ≤ m.toNat) → m.toNat < 0x4000 → t.getMem m = s.getMem m := fun m h1 h2 => mt m fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact h1
          · left; simp only; omega
        obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hB
        obtain ⟨h5, h7, h10, h11⟩ := hR
        exact (ih (c + 1) (by omega) t pt e6 ⟨(rt _ (by decide)).trans h5, (rt _ (by decide)).trans h7, (rt _ (by decide)).trans h10, (rt _ (by decide)).trans h11⟩
          e12 (e13 r rfl) ⟨(hM _ (by decide) (by decide)).trans b1, (hM _ (by decide) (by decide)).trans b2,
          (hM _ (by decide) (by decide)).trans b3, (hM _ (by decide) (by decide)).trans b4, (hM _ (by decide) (by decide)).trans b5,
          (hM _ (by decide) (by decide)).trans b6, (hM _ (by decide) (by decide)).trans b7⟩).map _)
    have e : seqM (fun c => hQuery (wirePrfHt l tree g c seed)) (r + 1 + 1) c = (hQuery (wirePrfHt l tree g c seed) >>= fun a =>
        (fun as => a :: as) <$> seqM (fun c => hQuery (wirePrfHt l tree g c seed)) (r + 1) (c + 1)) := by
      rw [seqM]; simp only [map_eq_bind_pure_comp]; rfl
    rw [e]
    refine h.conseq (by omega) ?_
    rintro u bs k ⟨t, a, k1, k2, ⟨pt, rt, -, -, -, wt, mt, rfl⟩, -, ⟨as, ⟨pu, ru, e12, hl, wu, mu, rfl⟩, rfl⟩, -, rfl⟩ -
    refine ⟨pu, rt.trans ru (fun _ h => h) (fun _ h => h), by rw [e12]; congr 1; omega, by simp [hl], fun j hj i hi => ?_, fun m hm => ?_, ?_⟩
    · cases j with
      | zero =>
        rw [mu, Nat.add_zero, wt i hi]; · rfl
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rw [bv_ofNat_toNat_of_lt (by omega)]
        rcases hr with rfl | rfl <;> simp only <;> omega
      | succ j =>
        have := wu j (by omega) i hi
        rw [show c + 1 + j = c + (j + 1) by omega] at this
        exact this
    · have h1 := hm _ (List.mem_cons_self ..)
      have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      simp only at h1 h2
      rw [mu, mt] <;> · intro r hr
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                        rcases hr with rfl | rfl <;> simp only <;> omega
    · simp only [ExecCost.add, ExecCost.mk.injEq]; refine ⟨by omega, by ring, by omega, by omega⟩

/-! ### Digit loop using `cf_limbs_kg_safe` (`DivBodyKg`) -/

private def n_cfS8 : List (BitVec 32) := (NAT_CODE_coefs.drop 35).take 1
private def n_cfD1 : List (BitVec 32) := (NAT_CODE_coefs.drop 36).take 8
private def n_cfD2 : List (BitVec 32) := (NAT_CODE_coefs.drop 49).take 5
private def n_cfA1 : List (BitVec 32) := NAT_CODE_coefs.take 4
private def n_cfA2 : List (BitVec 32) := (NAT_CODE_coefs.drop 4).take 1
private def n_cfA3 : List (BitVec 32) := (NAT_CODE_coefs.drop 5).take 24
private def n_cfE  : List (BitVec 32) := (NAT_CODE_coefs.drop 54).take 3
shrincs_block n_cfSymS8 := symRun {} n_cfS8 0x1000#64 30
shrincs_block n_cfSymD1 := symRun {} n_cfD1 0x1000#64 30
shrincs_block n_cfSymD2 := symRun {} n_cfD2 0x1000#64 30
shrincs_block n_cfSymA1 := symRun {} n_cfA1 0x1000#64 30
shrincs_block n_cfSymA2 := symRun {} n_cfA2 0x1000#64 30
shrincs_block n_cfSymA3 := symRun { noAlias := true } n_cfA3 0x1000#64 30
shrincs_block n_cfSymE  := symRun {} n_cfE  (NAT_PC_coefs + BitVec.ofNat 64 (4 * 54)) 30
private theorem n_cfIndS8 : allPcIndep n_cfS8 = true := by decide
private theorem n_cfIndD1 : allPcIndep n_cfD1 = true := by decide
private theorem n_cfIndD2 : allPcIndep n_cfD2 = true := by decide
private theorem n_cfIndA1 : allPcIndep n_cfA1 = true := by decide
private theorem n_cfIndA2 : allPcIndep n_cfA2 = true := by decide
private theorem n_cfIndA3 : allPcIndep n_cfA3 = true := by decide

/-- Registers changed by the digit loop. -/
def digClob : List Reg := .x19 :: .x13 :: .x15 :: .x16 :: FieldRun.limbClobKg

private theorem divBody_nat_coefs : DivBodyKg emuSignImage NAT_PC_mulmod (NAT_PC_coefs + BitVec.ofNat 64 (4 * 36)) := by
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · have h := CodeAt.sub codeAt_NAT_coefs 44 1 (by decide)
    rw [show (NAT_CODE_coefs.drop 44).take 1 = FieldRun.divL1KgC from by decide] at h
    simpa [BitVec.add_assoc] using h
  · refine ⟨NAT_CODE_coefs[45]'(by decide), BitVec.ofInt 21 (-1724), ?_, rfl, by decide⟩
    have h := CodeAt.sub codeAt_NAT_coefs 45 1 (by decide)
    have hl : (NAT_CODE_coefs.drop 45).take 1 = [NAT_CODE_coefs[45]'(by decide)] := by decide
    rw [hl] at h
    simpa [BitVec.add_assoc] using h
  · have h := CodeAt.sub codeAt_NAT_coefs 46 3 (by decide)
    rw [show (NAT_CODE_coefs.drop 46).take 3 = FieldRun.divL2KgC from by decide] at h
    simpa [BitVec.add_assoc] using h
  · have h := CodeAt.sub codeAt_NAT_coefs 49 5 (by decide)
    rw [show (NAT_CODE_coefs.drop 49).take 5 = FieldRun.divStoreKgC from by decide] at h
    simpa [BitVec.add_assoc] using h

/-- One digit using `cf_limbs_kg_safe`. -/
theorem n_cf_dig (n X A N k : Nat) (hn0 : 1 ≤ n) (hn : n ≤ 52) (hA8 : A % 8 = 0) (hA1 : 0x41a0 ≤ A) (hA2 : A + 808 ≤ 0x200000) (hN : N ≤ 25) (hk : k < N)
    (s : MachineState) (hpc : s.pc = NAT_PC_coefs + BitVec.ofNat 64 (4 * 36)) (h24 : s.getReg .x24 = BitVec.ofNat 64 (0x4000 + 8 * (n - 1) + 4)) (h18 : s.getReg .x18 = 0x4000#64)
    (h19 : s.getReg .x19 = BitVec.ofNat 64 (A + 32 * k)) (h20 : s.getReg .x20 = BitVec.ofNat 64 (A + 32 * N)) (hX : X < 2 ^ (64 * n)) (hL : FieldRun.Lims s n X) :
    ∃ t, Steps emuSignImage s (110 * n + 13) (158 * n + 13) t ∧ t.pc = NAT_PC_coefs + BitVec.ofNat 64 (4 * if k + 1 = N then 54 else 36) ∧ RegsPreserved digClob s t ∧
      t.getReg .x19 = BitVec.ofNat 64 (A + 32 * (k + 1)) ∧ FieldRun.Lims t n (X / P_F) ∧ NodeAt t (BitVec.ofNat 64 (A + 32 * k)) (BitVec.ofNat 129 (X % P_F)) ∧
      MemEqOutside [(0x4000, 0x41a0), (A + 32 * k, A + 32 * (k + 1))] s t := by
  have hP : 0 < P_F := by norm_num [P_F]
  have s1 := symRun_reloc n_cfSymD1 n_cfIndD1 (CodeAt.sub codeAt_NAT_coefs 36 8 (by decide)) s hpc (by simp [Result.obligs, n_cfSymD1.res, Oblig.all])
  generalize hq1 : n_cfSymD1.res.pc.eval s + (NAT_PC_coefs + BitVec.ofNat 64 (4 * 36) - 0x1000#64) = q1 at *
  have r1 : RegsPreserved digClob s (n_cfSymD1.res.st.toState s q1) := SymState.regsPreserved rfl s _
  have m1 := SymState.memEq_of_nil (st := n_cfSymD1.res.st) rfl s q1
  have v1 : (n_cfSymD1.res.st.toState s q1).getReg .x21 = s.getReg .x24 ∧ (n_cfSymD1.res.st.toState s q1).getReg .x13 = BitVec.ofNat 64 (2 ^ 32) ∧
      (n_cfSymD1.res.st.toState s q1).getReg .x15 = 0#64 ∧ (n_cfSymD1.res.st.toState s q1).getReg .x16 = 0#64 ∧
      NatRegs (n_cfSymD1.res.st.toState s q1) .x10 .x11 .x12 0 := by
    simp only [NatRegs, SymState.toState_getReg, n_cfSymD1.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero, Nat.zero_div, and_self, true_and]
    try decide
  have p1 : (n_cfSymD1.res.st.toState s q1).pc = (NAT_PC_coefs + BitVec.ofNat 64 (4 * 36)) + BitVec.ofNat 64 (4 * 8) := by
    rw [SymState.toState_pc, ← hq1, bv_reloc_off NAT_PC_coefs _ _ (BitVec.ofNat 64 (4 * 44)) (by simp [n_cfSymD1.res, E.eval])]; decide
  have k1 : (n_cfSymD1.res.st.toState s q1).getReg .x19 = s.getReg .x19 := rfl
  generalize n_cfSymD1.res.st.toState s q1 = t1 at *
  obtain ⟨t2, s2, p2, r2, l2, m2, v2⟩ := FieldRun.cf_limbs_kg_safe codeAt_NAT_mulmod divBody_nat_coefs n X hn (n - 1) (by omega) t1 p1
    (v1.1.trans h24) ((r1 _ (by decide)).trans h18) v1.2.1 v1.2.2.1 v1.2.2.2.1
    (by rw [Nat.sub_add_cancel hn0, Nat.div_eq_of_lt hX]; exact v1.2.2.2.2) (by rw [Nat.sub_add_cancel hn0]; intro j hj; rw [m1]; exact hL j hj)
  rw [Nat.sub_add_cancel hn0] at s2 l2 m2
  have p2' : t2.pc = NAT_PC_coefs + BitVec.ofNat 64 (4 * 49) := p2.trans (by decide)
  have e19 : t2.getReg .x19 = BitVec.ofNat 64 (A + 32 * k) := by rw [r2 _ (by decide), k1, h19]
  have e20 : t2.getReg .x20 = BitVec.ofNat 64 (A + 32 * N) := by rw [r2 _ (by decide), r1 _ (by decide), h20]
  have s3 := symRun_reloc n_cfSymD2 n_cfIndD2 (CodeAt.sub codeAt_NAT_coefs 49 5 (by decide)) t2 p2' (by
    simp only [Result.obligs, n_cfSymD2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, e19]
    have hMB : 0x200000 ≤ MEMORY_BYTES := by decide
    refine ⟨?_, ?_, ?_⟩ <;> lane_acc)
  have eg : BitVec.ofNat 64 (A + 32 * k) + 32#64 = BitVec.ofNat 64 (A + 32 * (k + 1)) := bv_ofNat_add _ 32
  have hmem : ∀ q3 m, (∀ i < 3, m ≠ BitVec.ofNat 64 (A + 32 * k + 8 * i)) → (n_cfSymD2.res.st.toState t2 q3).getMem m = t2.getMem m := by
    intro q3 m hm
    rw [SymState.toState_getMem, memEval_eq_of_ne]
    intro kv hkv
    simp only [n_cfSymD2.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, e19]
    · have := hm 2 (by omega); rwa [← bv_ofNat_add] at this
    · have := hm 1 (by omega); rwa [← bv_ofNat_add] at this
    · have := hm 0 (by omega); rwa [← bv_ofNat_add] at this
  refine ⟨_, ((s1.trans s2.toSteps).trans s3).of_eq (by simp only [n_cfSymD1.res, n_cfSymD2.res]; omega) (by simp only [n_cfSymD1.res, n_cfSymD2.res]; omega), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [SymState.toState_pc, n_cfSymD2.res, E.eval, BinOp.eval, CmpOp.eval, e19, e20, eg, bv_ult_eq, decide_eq_true_eq]
    rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    by_cases h0 : k + 1 = N
    · rw [if_pos h0, if_neg (by omega)]
      exact bv_reloc_off NAT_PC_coefs _ _ _ (by decide)
    · rw [if_neg h0, if_pos (by omega)]
      exact bv_reloc_off NAT_PC_coefs _ _ _ (by decide)
  · exact (r1.trans r2 (fun _ h => h) (by decide)).trans (SymState.regsPreserved (clob := [.x19]) rfl t2 _) (fun _ h => h) (by decide)
  · simp only [SymState.toState_getReg, n_cfSymD2.res, RegFile.get, E.eval, BinOp.eval, e19, eg]
  · intro j hj
    rw [hmem _ _ fun i hi => FieldRun.adr_ne (by omega) (by omega) (by omega)]; exact l2 j hj
  · rw [nodeAt_nat (Nat.mod_lt _ hP), ← e19]
    have a0 := read_reg n_cfSymD2.res.st t2 (n_cfSymD2.res.pc.eval t2 + (NAT_PC_coefs + BitVec.ofNat 64 (4 * 49) - 0x1000#64)) .x19 0#64 (v := .reg .x10) rfl
    rw [BitVec.add_zero] at a0
    exact ⟨a0.trans v2.1, (read_reg _ t2 _ .x19 _ (v := .reg .x11) rfl).trans v2.2.1, (read_reg _ t2 _ .x19 _ (v := .reg .x12) rfl).trans v2.2.2⟩
  · intro m hm
    have h1 := hm _ (List.mem_cons_self ..)
    have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only at h1 h2
    rw [hmem, m2, m1]
    · intro r hr; rw [List.mem_singleton.1 hr]; simp only; omega
    · rintro i hi rfl
      rw [bv_ofNat_toNat_of_lt (by omega)] at h2; omega

theorem coefsOf_length : ∀ n X, (coefsOf n X).length = n
  | 0, _ => rfl
  | n + 1, X => by rw [coefsOf, List.length_cons, coefsOf_length n]

theorem coefsOf_getD : ∀ n X i, i < n → (coefsOf n X).getD i 0 = X / P_F ^ i % P_F
  | n + 1, X, 0, _ => by simp [coefsOf]
  | n + 1, X, i + 1, h => by
    rw [coefsOf, List.getD_cons_succ, coefsOf_getD n _ i (by omega), Nat.div_div_eq_div_mul, ← pow_succ']

/-- The digits `k, ..., N - 1`. -/
theorem n_cf_digs (n A N : Nat) (hn0 : 1 ≤ n) (hn : n ≤ 52) (hA8 : A % 8 = 0) (hA1 : 0x41a0 ≤ A) (hA2 : A + 808 ≤ 0x200000) (hN : N ≤ 25) :
    ∀ d k X, k + d + 1 = N → ∀ s : MachineState, s.pc = NAT_PC_coefs + BitVec.ofNat 64 (4 * 36) → s.getReg .x24 = BitVec.ofNat 64 (0x4000 + 8 * (n - 1) + 4) →
      s.getReg .x18 = 0x4000#64 → s.getReg .x19 = BitVec.ofNat 64 (A + 32 * k) → s.getReg .x20 = BitVec.ofNat 64 (A + 32 * N) → X < 2 ^ (64 * n) → FieldRun.Lims s n X →
      ∃ t, Steps emuSignImage s ((110 * n + 13) * (d + 1)) ((158 * n + 13) * (d + 1)) t ∧ t.pc = NAT_PC_coefs + BitVec.ofNat 64 (4 * 54) ∧ RegsPreserved digClob s t ∧
        (∀ i < d + 1, NodeAt t (BitVec.ofNat 64 (A + 32 * (k + i))) (BitVec.ofNat 129 (X / P_F ^ i % P_F))) ∧
        MemEqOutside [(0x4000, 0x41a0), (A + 32 * k, A + 32 * N)] s t := by
  intro d
  induction d with
  | zero =>
    intro k X hk s hpc h24 h18 h19 h20 hX hL
    obtain ⟨t, st, pt, rt, -, -, nt, mt⟩ := n_cf_dig n X A N k hn0 hn hA8 hA1 hA2 hN (by omega) s hpc h24 h18 h19 h20 hX hL
    rw [if_pos (by omega)] at pt
    refine ⟨t, st.of_eq (by omega) (by omega), pt, rt, fun i hi => ?_, ?_⟩
    · obtain rfl : i = 0 := by omega
      simpa using nt
    · rw [show N = k + 1 by omega]; exact mt
  | succ d ih =>
    intro k X hk s hpc h24 h18 h19 h20 hX hL
    obtain ⟨t, st, pt, rt, et, lt, nt, mt⟩ := n_cf_dig n X A N k hn0 hn hA8 hA1 hA2 hN (by omega) s hpc h24 h18 h19 h20 hX hL
    rw [if_neg (by omega)] at pt
    obtain ⟨u, su, pu, ru, nu, mu⟩ := ih (k + 1) (X / P_F) (by omega) t pt ((rt _ (by decide)).trans h24) ((rt _ (by decide)).trans h18) et
      ((rt _ (by decide)).trans h20) (lt_of_le_of_lt (Nat.div_le_self _ _) hX) lt
    refine ⟨u, (st.trans su).of_eq (by ring) (by ring), pu, rt.trans ru (fun _ h => h) (fun _ h => h), fun i hi => ?_, fun m hm => ?_⟩
    · cases i with
      | zero =>
        have hf : ∀ j < 3, u.getMem (BitVec.ofNat 64 (A + 32 * k + 8 * j)) = t.getMem (BitVec.ofNat 64 (A + 32 * k + 8 * j)) := fun j hj => mu _ fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rw [bv_ofNat_toNat_of_lt (by omega)]
          rcases hr with rfl | rfl <;> simp only <;> omega
        obtain ⟨n0, n1, n2⟩ := nt
        rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add] at n1
        rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add] at n2
        rw [pow_zero, Nat.div_one]
        refine ⟨(hf 0 (by omega)).trans n0, ?_, ?_⟩
        · rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; exact (hf 1 (by omega)).trans n1
        · rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]; exact (hf 2 (by omega)).trans n2
      | succ i =>
        have h := nu i (by omega)
        rw [Nat.div_div_eq_div_mul, ← pow_succ', show k + 1 + i = k + (i + 1) by omega] at h
        exact h
    · have h1 := hm _ (List.mem_cons_self ..)
      have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      simp only at h1 h2
      rw [mu, mt] <;> · intro r hr
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                        rcases hr with rfl | rfl <;> simp only <;> omega

/-- A word that a block stored at a fixed address. -/
theorem read_abs (st : SymState) (s : MachineState) (pc : Word) (off : Word) {v : E} (h : readMem {} ⟨none, off⟩ st.mem = some (v, [])) :
    (st.toState s pc).getMem off = v.eval s := by
  rw [SymState.toState_getMem]; exact readMem_sound h s (by simp)

/-- Computes the number of leaves of the group (no stack writes!). -/
theorem n_cf_min (s : MachineState) (hpc : s.pc = NAT_PC_coefs) (g H : Nat) (hg : 12 * g < H) (hH : H ≤ 1024)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 g) (h13 : s.getReg .x13 = BitVec.ofNat 64 H) :
    ∃ t k, k ≤ 5 ∧ Steps emuSignImage s k (k + 3) t ∧ t.pc = NAT_PC_coefs + BitVec.ofNat 64 (4 * 5) ∧ RegsPreserved [.x5, .x6, .x13] s t ∧
      t.getReg .x13 = BitVec.ofNat 64 (min 12 (H - 12 * g)) ∧ ∀ a, t.getMem a = s.getMem a := by
  have s1 := symRun_reloc n_cfSymA1 n_cfIndA1 (by have h := CodeAt.sub codeAt_NAT_coefs 0 4 (by decide); rwa [show NAT_PC_coefs + BitVec.ofNat 64 (4 * 0) = NAT_PC_coefs from BitVec.add_zero _] at h) s hpc (by simp [Result.obligs, n_cfSymA1.res, Oblig.all])
  have hd : BitVec.ofNat 64 H - BitVec.ofNat 64 g * 12#64 = BitVec.ofNat 64 (H - 12 * g) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  set t1 := n_cfSymA1.res.st.toState s (n_cfSymA1.res.pc.eval s + (NAT_PC_coefs - 0x1000#64)) with ht1
  have r1 : RegsPreserved [.x5, .x6, .x13] s t1 := SymState.regsPreserved rfl s _
  have m1 : ∀ a, t1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have v1 : t1.getReg .x13 = BitVec.ofNat 64 (H - 12 * g) ∧ t1.getReg .x5 = 12#64 := by
    rw [← hd, ← h12, ← h13]; exact ⟨rfl, rfl⟩
  have p1 : t1.pc = NAT_PC_coefs + BitVec.ofNat 64 (4 * if H - 12 * g < 12 then 5 else 4) := by
    have e : (BitVec.ofNat 64 (H - 12 * g)).ult 12#64 = decide (H - 12 * g < 12) := by
      rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega)]; rfl
    simp only [ht1, SymState.toState_pc, n_cfSymA1.res, E.eval, BinOp.eval, CmpOp.eval, h12, h13]
    rw [hd, e]
    simp only [decide_eq_true_eq]
    split_ifs <;> exact bv_reloc_eq NAT_PC_coefs _ _ rfl
  by_cases h4 : H - 12 * g < 12
  · rw [if_pos h4] at p1
    exact ⟨t1, 4, by omega, s1, p1, r1, by rw [min_eq_right (by omega)]; exact v1.1, m1⟩
  · rw [if_neg h4] at p1
    have s2 := symRun_reloc n_cfSymA2 n_cfIndA2 (CodeAt.sub codeAt_NAT_coefs 4 1 (by decide)) t1 p1 (by simp [Result.obligs, n_cfSymA2.res, Oblig.all])
    generalize hq2 : n_cfSymA2.res.pc.eval t1 + (NAT_PC_coefs + BitVec.ofNat 64 (4 * 4) - 0x1000#64) = q2 at *
    have r2 : RegsPreserved [.x13] t1 (n_cfSymA2.res.st.toState t1 q2) := SymState.regsPreserved rfl t1 _
    have m2 := SymState.memEq_of_nil (st := n_cfSymA2.res.st) rfl t1 q2
    have e2 : (n_cfSymA2.res.st.toState t1 q2).getReg .x13 = t1.getReg .x5 := rfl
    have p2 : (n_cfSymA2.res.st.toState t1 q2).pc = NAT_PC_coefs + BitVec.ofNat 64 (4 * 5) := hq2.symm.trans (bv_reloc_off NAT_PC_coefs _ _ _ (by simp [n_cfSymA2.res, E.eval]))
    refine ⟨_, 5, le_rfl, s1.trans s2, p2, r1.trans r2 (fun _ h => h) (by decide), ?_, fun a => (m2 a).trans (m1 a)⟩
    rw [min_eq_left (by omega), e2, v1.2]

/-- Writes the hash input block and the address of the last coefficient. -/
theorem n_cf_init (s : MachineState) (hpc : s.pc = NAT_PC_coefs + BitVec.ofNat 64 (4 * 5)) (seed : BitVec 128)
    (l tree g m : Nat) (dst : Word) (hl : l < 4) (hg : g < 4096) (hm : m ≤ 12) (hd8 : dst.toNat % 8 = 0) (hd1 : 0x41a0 ≤ dst.toNat) (hd2 : dst.toNat + 808 ≤ 0x200000)
    (hseed : SkSeedInMem s seed) (h10 : s.getReg .x10 = BitVec.ofNat 64 l) (h11 : s.getReg .x11 = BitVec.ofNat 64 tree) (h12 : s.getReg .x12 = BitVec.ofNat 64 g)
    (h13 : s.getReg .x13 = BitVec.ofNat 64 m) (h14 : s.getReg .x14 = dst) :
    ∃ t, Steps emuSignImage s 24 24 t ∧ t.pc = NAT_PC_coefs + BitVec.ofNat 64 (4 * 29) ∧ RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x18, .x19, .x20] s t ∧
      t.getReg .x6 = packHdr0 TAG_PRF 0 l g 0 0 0 ∧ PrfRegs t ∧ t.getReg .x12 = 0x4000#64 ∧ t.getReg .x18 = 0x4000#64 ∧ t.getReg .x19 = dst ∧
      t.getReg .x20 = BitVec.ofNat 64 (dst.toNat + 32 * (2 * m + 1)) ∧ PrfBuf t seed tree ∧ t.getMem (dst + 800#64) = dst + BitVec.ofNat 64 (32 * (2 * m)) ∧
      MemEqOutside [(0x1000, 0x1040), (dst.toNat + 800, dst.toNat + 808)] s t := by
  have hMB : 0x200000 ≤ MEMORY_BYTES := by decide
  have hA : ∀ k : Nat, k < 0x41a0 → BitVec.ofNat 64 k ≠ dst + 800#64 := fun k hk h => by
    replace h := congrArg BitVec.toNat h; simp only [wadd, wof] at h; omega
  have s1 := symRun_reloc n_cfSymA3 n_cfIndA3 (CodeAt.sub codeAt_NAT_coefs 5 24 (by decide)) s hpc (by
    simp only [Result.obligs, n_cfSymA3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h14]
    exact ⟨hA 24 (by decide), hA 16 (by decide), by lane_acc⟩)
  have e6 : BitVec.ofNat 64 m <<< 6 = BitVec.ofNat 64 (32 * (2 * m)) := by
    rw [bv_shl_ofNat_eq m 6 (by decide) (by omega)]; congr 1; omega
  generalize hq1 : n_cfSymA3.res.pc.eval s + (NAT_PC_coefs + BitVec.ofNat 64 (4 * 5) - 0x1000#64) = q1 at *
  refine ⟨_, s1, hq1.symm.trans (bv_reloc_off NAT_PC_coefs _ _ _ (by simp [n_cfSymA3.res, E.eval])), SymState.regsPreserved rfl s _, ?_, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, h14, ?_, ?_, ?_, ?_⟩
  · rw [← packHdr0_prfHt l g 0 (by omega) hg (by decide), ← h10, ← h12]
    simp only [SymState.toState_getReg, n_cfSymA3.res, RegFile.get, E.eval, BinOp.eval]
    rw [show (12#64 : Word).toNat % 64 = 12 from rfl, show (16#64 : Word).toNat % 64 = 16 from rfl, show (BitVec.ofNat 64 0 : Word) <<< 28 = 0#64 from rfl, BitVec.or_zero,
      BitVec.or_comm, BitVec.or_assoc]
  · simp only [SymState.toState_getReg, n_cfSymA3.res, RegFile.get, E.eval, BinOp.eval, h13, h14]
    rw [show (6#64 : Word).toNat % 64 = 6 from rfl, e6]
    apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
  · refine ⟨(read_abs _ s _ _ (v := .reg .x11) rfl).trans h11, (read_abs _ s _ _ (v := .ld (.c 16#64)) rfl).trans hseed.1,
      (read_abs _ s _ _ (v := .ld (.c 24#64)) rfl).trans hseed.2, read_abs _ s _ _ (v := .c 0#64) rfl, read_abs _ s _ _ (v := .c 0#64) rfl,
      read_abs _ s _ _ (v := .c 0#64) rfl, read_abs _ s _ _ (v := .c 0#64) rfl⟩
  · have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.reg .x14), 800#64⟩) (ws := n_cfSymA3.res.st.mem) rfl s (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro o (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp only [Oblig.holds, Addr.eval, E.eval, h14] <;> exact (hA _ (by decide)).symm)
    simp only [Addr.eval, E.eval, BinOp.eval, h13, h14] at h
    rw [show (6#64 : Word).toNat % 64 = 6 from rfl, e6] at h
    rw [SymState.toState_getMem]; exact h
  · refine SymState.memEqOutside s _ fun kv hkv m hm => ?_
    have h1 := hm _ (List.mem_cons_self ..)
    have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only at h1 h2
    simp only [n_cfSymA3.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, h14] <;> lane_ne

theorem n_coefsOf_lt : ∀ n X, ∀ x ∈ coefsOf n X, x < P_F
  | 0, _, _, h => by simp [coefsOf] at h
  | n + 1, X, x, h => by
    rw [coefsOf, List.mem_cons] at h
    rcases h with rfl | h
    · exact Nat.mod_lt _ (by norm_num [P_F])
    · exact n_coefsOf_lt n _ x h

theorem n_coefs_run (s : MachineState) (hpc : s.pc = NAT_PC_coefs)
    (hs0 : s.getReg .x8 = 0xfce000#64) (hs1 : s.getReg .x9 = SG_VM_REGS)
    (seed : BitVec 128) (l tree g : Nat) (dst : Word) (hl : l < 4) (hg : g < nGrps l)
    (hdst : CBuf dst) (hseed : SkSeedInMem s seed)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree) (ha2 : s.getReg .x12 = BitVec.ofNat 64 g)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 (htN l)) (ha4 : s.getReg .x14 = dst) :
    SimRun emuSignImage s (coefsM seed l tree g) 210000 (fun t cs c =>
      t.pc = SG_PC_NAT_RET ∧ t.getReg .x8 = 0xfce000#64 ∧ t.getReg .x9 = SG_VM_REGS ∧ t.getReg .x20 = SG_PC_S4_BASE ∧
      MemEqOutside [(0x1000, 0x1040), (0x4000, 0x41a0), (dst.toNat, dst.toNat + 808)] s t ∧
      CoefAt t dst cs ∧ cs.length = grpCoefs l g ∧ Cost c 210000 13) := by
  have hH : htN l ≤ 1024 := by have : ∀ l < 4, htN l ≤ 1024 := by decide
                               exact this l hl
  have hA : dst.toNat % 8 = 0 ∧ 0x41a0 ≤ dst.toNat ∧ dst.toNat + 808 ≤ 0x200000 := by rcases hdst with rfl | rfl | rfl <;> decide
  have hA' : BitVec.ofNat 64 dst.toNat = dst := by simp
  have hg4 : 12 * g < htN l := by unfold nGrps at hg; omega
  have hm1 : 1 ≤ grpLeaves l g := by unfold grpLeaves; omega
  have hm4 : grpLeaves l g ≤ 12 := by unfold grpLeaves; omega
  obtain ⟨t1, k1, hk1, s1, p1, r1, e13, m1⟩ := n_cf_min s hpc g (htN l) hg4 hH ha2 ha3
  rw [show min 12 (htN l - 12 * g) = grpLeaves l g from rfl] at e13
  unfold coefsM grpCalls grpCoefs
  generalize grpLeaves l g = m at *
  have hseed1 : SkSeedInMem t1 seed := ⟨(m1 _).trans hseed.1, (m1 _).trans hseed.2⟩
  obtain ⟨t2, s2, p2, r2, f6, fR, f12, f18, f19, f20, fB, fL, m2⟩ := n_cf_init t1 p1 seed l tree g m dst hl (by omega) hm4 hA.1 hA.2.1 hA.2.2 hseed1
    ((r1 _ (by decide)).trans ha0) ((r1 _ (by decide)).trans ha1) ((r1 _ (by decide)).trans ha2) e13 ((r1 _ (by decide)).trans ha4)
  have hR := ((n_cf_prf codeAt_NAT_coefs seed l tree g m 0 (by omega) t2 p2 f6 fR f12 ((r2 _ (by decide)).trans e13) fB).map (fun as => coefsOf (2 * m + 1) (joinAns as))).then_steps_var
    (M := 150000) (Q := fun t cs c =>
      t.pc = SG_PC_NAT_RET ∧ t.getReg .x8 = 0xfce000#64 ∧ t.getReg .x9 = SG_VM_REGS ∧ t.getReg .x20 = SG_PC_S4_BASE ∧
      MemEqOutside [(0x1000, 0x1040), (0x4000, 0x41a0), (dst.toNat, dst.toNat + 808)] s t ∧
      CoefAt t dst cs ∧ cs.length = 2 * m + 1 ∧ c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * c.blocks + 209000 ∧ c.blocks ≤ 13) (by
    rintro t3 cs c ⟨as, ⟨p3, r3, g12, hlen, hw, m3, rfl⟩, rfl⟩ -
    have hL : FieldRun.Lims t3 (4 * (m + 1)) (joinAns as) := fun j hj => by
      have h := joinAns_limb as (j / 4) (j % 4) (by omega) (Nat.mod_lt _ (by decide))
      have h' := hw (j / 4) (by omega) (j % 4) (Nat.mod_lt _ (by decide))
      rw [Nat.div_add_mod] at h
      rw [h, ← h']; congr 2; omega
    have hX : joinAns as < 2 ^ (64 * (4 * (m + 1))) := by rw [← hlen]; exact joinAns_lt as
    have m3' : MemEqOutside [(0x1000, 0x1040), (0x4000, 0x41a0)] t2 t3 := m3.mono fun a ha r hr => by
      have h1 := ha _ (List.mem_cons_self ..)
      have h2 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp only at h1 h2 ⊢ <;> omega
    -- `[35]`: `addi s8, a2, -4`
    have ss8 := symRun_reloc n_cfSymS8 n_cfIndS8 (CodeAt.sub codeAt_NAT_coefs 35 1 (by decide)) t3 p3 (by simp [Result.obligs, n_cfSymS8.res, Oblig.all])
    set t3b := n_cfSymS8.res.st.toState t3 (n_cfSymS8.res.pc.eval t3 + (NAT_PC_coefs + BitVec.ofNat 64 (4 * 35) - 0x1000#64)) with ht3b
    have r3b : RegsPreserved [.x24] t3 t3b := SymState.regsPreserved rfl t3 _
    have m3b : ∀ a, t3b.getMem a = t3.getMem a := SymState.memEq_of_nil rfl t3 _
    have p3b : t3b.pc = NAT_PC_coefs + BitVec.ofNat 64 (4 * 36) := bv_reloc_off NAT_PC_coefs _ _ _ (by simp [n_cfSymS8.res, E.eval])
    have e24 : t3b.getReg .x24 = BitVec.ofNat 64 (0x4000 + 8 * (4 * (m + 1) - 1) + 4) := by
      simp only [ht3b, SymState.toState_getReg, n_cfSymS8.res, RegFile.get, E.eval, BinOp.eval, g12]
      apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
    obtain ⟨t4, s4, p4, r4, n4, m4⟩ := n_cf_digs (4 * (m + 1)) dst.toNat (2 * m + 1) (by omega) (by omega) hA.1 hA.2.1 hA.2.2 (by omega) (2 * m) 0 (joinAns as) (by omega)
      t3b p3b e24 ((r3b _ (by decide)).trans ((r3 _ (by decide)).trans f18))
      (by rw [r3b _ (by decide), r3 _ (by decide), f19]; exact hA'.symm) ((r3b _ (by decide)).trans ((r3 _ (by decide)).trans f20)) hX (fun j hj => by rw [m3b]; exact hL j hj)
    -- `[54..56]`: restore `s4` & `jal zero, SG_PC_NAT_RET`
    have se := symRun_sound n_cfSymE (CodeAt.sub codeAt_NAT_coefs 54 3 (by decide)) t4 p4 (by simp [Result.obligs, n_cfSymE.res, Oblig.all])
    set t5 := n_cfSymE.res.toState t4 with ht5
    have r5 : RegsPreserved [.x20] t4 t5 := SymState.regsPreserved rfl t4 _
    have m5 : ∀ a, t5.getMem a = t4.getMem a := fun _ => rfl
    have p5 : t5.pc = SG_PC_NAT_RET := by simp only [ht5, Result.toState_pc, n_cfSymE.res, E.eval]; decide
    have e20_5 : t5.getReg .x20 = SG_PC_S4_BASE := by simp only [ht5, Result.toState_getReg, n_cfSymE.res, RegFile.get, E.eval, BinOp.eval]; decide
    have hst := (ss8.trans s4).trans se
    refine ⟨_, _, t5, ?_, hst, p5, ?_, ?_, e20_5, ?_, ?_, coefsOf_length _ _, ?_, ?_⟩
    · simp only [n_cfSymS8.res, n_cfSymE.res]; interval_cases m <;> decide
    · rw [r5 .x8 (by decide), r4 .x8 (by decide), r3b .x8 (by decide), r3 .x8 (by decide), r2 .x8 (by decide), r1 .x8 (by decide), hs0]
    · rw [r5 .x9 (by decide), r4 .x9 (by decide), r3b .x9 (by decide), r3 .x9 (by decide), r2 .x9 (by decide), r1 .x9 (by decide), hs1]
    · intro a ha
      have h1 := ha _ (List.mem_cons_self ..)
      have h2 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have h3 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      simp only at h1 h2 h3
      rw [m5, m4 a, m3b, m3' a, m2 a, m1 a] <;> intro r hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      all_goals rcases hr with rfl | rfl <;> simp only <;> omega
    · refine ⟨by rw [coefsOf_length]; omega, by rw [coefsOf_length]; omega, n_coefsOf_lt _ _, fun i hi => ?_, ?_⟩
      · rw [coefsOf_length] at hi
        have h := n4 i (by omega)
        rw [← coefsOf_getD (2 * m + 1) _ i hi, Nat.zero_add, ← bv_ofNat_add, hA'] at h
        simpa only [NodeAt, m5] using h
      · rw [coefsOf_length, m5, m4, m3b, m3', fL]
        · rfl
        all_goals
          intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rw [show (800#64 : Word) = BitVec.ofNat 64 800 from rfl, add_nat (by omega)]
          rcases hr with rfl | rfl <;> simp only <;> omega
    · simp only [ExecCost.add, n_cfSymS8.res, n_cfSymE.res]; interval_cases m <;> simp only [ORACLE_QUERY_RISCV_CYCLES] <;> omega
    · simp only [ExecCost.add, n_cfSymS8.res, n_cfSymE.res]; omega)
  have hR2 := SimRun.steps_then (s1.trans s2) hR
  rw [map_eq_bind_pure_comp] at hR2
  refine hR2.conseq (by omega) ?_
  rintro t cs c ⟨c', ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, -, rfl⟩ -
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, ?_⟩
  · simp only [ExecCost.add]; rw [Nat.zero_add]; omega
  · simp only [ExecCost.add]; omega

def COEFS_CYC_HYB : Nat := 210150
def COEFS_STEPS_HYB : Nat := 210150

theorem coefs_hyb (s : MachineState) (hpc : s.pc = SG_PC_coefs) (seed : BitVec 128) (l tree g : Nat) (dst : Word)
    (hl : l < 4) (hg : g < nGrps l) (hdst : CBuf dst) (_hsp : StackMS s 80) (hseed : SkSeedInMem s seed)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree) (ha2 : s.getReg .x12 = BitVec.ofNat 64 g)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 (htN l)) (ha4 : s.getReg .x14 = dst) :
    HybRun s (coefsM seed l tree g) COEFS_STEPS_HYB (fun t cs c =>
      Ret s t callerClob [(0x1000, 0x1040), (0x4000, 0x41a0), (dst.toNat, dst.toNat + 808), stk s 80] ∧
      CoefAt t dst cs ∧ cs.length = grpCoefs l g ∧ Cost c COEFS_CYC_HYB 13) := by
  have hdst_lo : dst.toNat + 808 ≤ VM_LO := by unfold VM_LO; rcases hdst with rfl | rfl | rfl <;> decide
  have hrun : HybRun s (coefsM seed l tree g) (42 + 210000 + 18) (fun t cs c =>
      Ret s t callerClob [(0x1000, 0x1040), (0x4000, 0x41a0), (dst.toNat, dst.toNat + 808), stk s 80] ∧
      CoefAt t dst cs ∧ cs.length = grpCoefs l g ∧ Cost c COEFS_CYC_HYB 13) := by
    refine HybRun.of_nat_sim (idx := 1014) (npc := NAT_PC_coefs) (m := 210000)
      (by rw [hpc]; decide) (by decide) (by decide) (by decide) ?_
    intro h0 h_nat hm0 hnpc _ hs0 hs1 _ _ hregs hmem
    have hseed0 : SkSeedInMem h_nat seed :=
      ⟨by rw [hmem, hm0.memH _ (Or.inl (by decide))]; exact hseed.1,
       by rw [hmem, hm0.memH _ (Or.inl (by decide))]; exact hseed.2⟩
    refine (n_coefs_run h_nat hnpc hs0 hs1 seed l tree g dst hl hg hdst hseed0
      ((hregs .x10 (by decide)).trans ha0) ((hregs .x11 (by decide)).trans ha1)
      ((hregs .x12 (by decide)).trans ha2) ((hregs .x13 (by decide)).trans ha3)
      ((hregs .x14 (by decide)).trans ha4)).conseq le_rfl ?_
    rintro h_ret cs c ⟨hret_pc, r8, r9, r20, hret_mem, hco, hlen, hcost⟩ _
    refine ⟨hret_pc, r8, r9, r20, ?_, ?_⟩
    · intro a hns
      apply hret_mem a
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      have hns' : VM_LO ≤ a.toNat ∧ a.toNat < VM_HI := by
        unfold SafeWord at hns; push Not at hns; exact hns
      unfold VM_LO VM_HI at hns'; unfold VM_LO at hdst_lo
      rintro r (rfl | rfl | rfl) <;> simp only at * <;> omega
    · intro ke hke
      refine ⟨⟨natPostGuest_pc _ _, ?_, ?_⟩, ?_, hlen, ?_⟩
      · intro r hr
        exact natPostGuest_getReg_keep (by intro hc; exact hr (by revert hc; cases r <;> decide))
      · intro a ha
        change (if safeWordBool a = true then h_ret.getMem a else s.getMem a) = s.getMem a
        split_ifs with hsf
        · rw [hret_mem a (fun r hr => ha r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto)),
              hmem a, hm0.memH (a := a) (by unfold SafeWord; exact safeWordBool_iff.mp hsf)]
        · rfl
      · have hdst_sf : ∀ o < 808, safeWordBool (dst + BitVec.ofNat 64 o) = true := fun o ho => by
          rw [safeWordBool_iff]; left
          rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by unfold VM_LO at hdst_lo; omega)]
          omega
        refine ⟨hco.pos, hco.len, hco.lt, fun i hi => ?_, ?_⟩
        · have nd := hco.mem i hi
          have hi32 : 32 * i + 24 < 808 := by have := hco.len; omega
          refine ⟨?_, ?_, ?_⟩
          · change (if safeWordBool _ = true then h_ret.getMem _ else s.getMem _) = _
            rw [if_pos (hdst_sf (32 * i) (by omega))]; exact nd.1
          · change (if safeWordBool _ = true then h_ret.getMem _ else s.getMem _) = _
            rw [BitVec.add_assoc, ← BitVec.ofNat_add, if_pos (hdst_sf (32 * i + 8) (by omega))]
            simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using nd.2.1
          · change (if safeWordBool _ = true then h_ret.getMem _ else s.getMem _) = _
            rw [BitVec.add_assoc, ← BitVec.ofNat_add, if_pos (hdst_sf (32 * i + 16) (by omega))]
            simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using nd.2.2
        · change (if safeWordBool _ = true then h_ret.getMem _ else s.getMem _) = _
          rw [if_pos (hdst_sf 800 (by decide))]; exact hco.last
      · obtain ⟨hc1, hc2⟩ := hcost
        exact ⟨by unfold COEFS_CYC_HYB; unfold ORACLE_QUERY_RISCV_CYCLES at hc1 ⊢; simp only [ExecCost.add]; omega,
               by simp only [ExecCost.add]; omega⟩
  exact hrun.conseq (by unfold COEFS_STEPS_HYB; omega) (fun _ _ _ h _ => h)


private theorem cost_mono {c : ExecCost} {k1 b1 k2 b2 : Nat} (h : Cost c k1 b1) (hk : k1 ≤ k2) (hb : b1 ≤ b2) : Cost c k2 b2 :=
  ⟨by have := h.1; omega, le_trans h.2 hb⟩
private theorem cost_add {c1 c2 : ExecCost} {k1 b1 k2 b2 : Nat} (h1 : Cost c1 k1 b1) (h2 : Cost c2 k2 b2) : Cost (c1.add c2) (k1 + k2) (b1 + b2) :=
  ⟨by simp only [ExecCost.add, Nat.mul_add]; have := h1.1; have := h2.1; omega, by simp only [ExecCost.add]; exact Nat.add_le_add h1.2 h2.2⟩

/-! ### Part 4: `dbl_hyb` (leaf finalization stub in `signImage`) -/

private theorem dbl_blk {cfg : Config} {sub : List (BitVec 32)} {res : Result} {fuel : Nat}
    (idx len : Nat) (hs : (CODE_SG_dbl.drop idx).take len = sub) (hlen : idx + len ≤ CODE_SG_dbl.length)
    (hrun : symRun cfg sub 0x1000#64 fuel = some res) (hind : allPcIndep sub = true)
    (s : MachineState) (hpc : s.pc = SG_PC_dbl + BitVec.ofNat 64 (4 * idx))
    (ho : res.obligsSafe s)
    (hcs : symRunConstSafe cfg sub 0x1000#64 fuel SymState.init = true := by decide) :
    ColdSteps s res.steps res.cycles (res.st.toState s (res.pc.eval s + (SG_PC_dbl + BitVec.ofNat 64 (4 * idx) - 0x1000#64))) :=
  symRun_psteps_reloc hrun hind (hs ▸ CodeAt.sub codeAt_SG_dbl idx len hlen)
    (fun j hj => by
      have hl : sub.length ≤ len := by rw [← hs]; simp
      rw [BitVec.add_assoc, bv_ofNat_add, show 4 * idx + 4 * j = 4 * (idx + j) by omega]
      exact dbl_cold (idx + j) (by omega))
    s hpc ho hcs

theorem dbl_hyb (s : MachineState) (hpc : s.pc = SG_PC_dbl) {l tree lf A : Nat} {a : BitVec 256} (hl : l < 4) (hlf : lf < 4096)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 l) (h9 : s.getReg .x9 = BitVec.ofNat 64 tree) (h18 : s.getReg .x18 = BitVec.ofNat 64 lf)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 A) (hA1 : 0x1600 ≤ A) (hA2 : A + 64 ≤ 0x1780) (hA3 : A % 8 = 0) (hA : HoutAt s a) :
    HybRun s (leafFinM l tree lf a) 1000 (fun t nd c => t.pc = s.getReg .x1 &&& ~~~1#64 ∧ NodeRegs t .x10 .x11 .x12 nd ∧ InLeaf l nd ∧
      RegsPreserved dblClob s t ∧ MemEqOutside [(0x1000, 0x1060), (A, A + 64)] s t ∧ Cost c (220 + 840 * dblN l) (dblN l)) := by
  have hid : ∀ r ∈ dblClob, r ∈ dblClob := fun _ h => h
  have s1 := dbl_blk 0 4 rfl (by decide) dbAS rfl s (by rw [hpc]; exact (BitVec.add_zero _).symm)
    (by simp [Result.obligsSafe, dbAS.res, Oblig.allSafe])
  have v5 : (dbAS.res.st.toState s (dbAS.res.pc.eval s + (SG_PC_dbl + BitVec.ofNat 64 (4 * 0) - 0x1000#64))).getReg .x5 = BitVec.ofNat 64 (dblN l) := by
    simp only [SymState.toState_getReg, dbAS.res, RegFile.get, E.eval, BinOp.eval, h8]; exact mask_bit hl
  have r1 : RegsPreserved dblClob s (dbAS.res.st.toState s (dbAS.res.pc.eval s + (SG_PC_dbl + BitVec.ofNat 64 (4 * 0) - 0x1000#64))) := SymState.regsPreserved rfl s _
  have m1 : ∀ x, (dbAS.res.st.toState s (dbAS.res.pc.eval s + (SG_PC_dbl + BitVec.ofNat 64 (4 * 0) - 0x1000#64))).getMem x = s.getMem x := SymState.memEq_of_nil rfl s _
  have c1 : dbAS.res.steps = 4 ∧ dbAS.res.cycles = 4 := ⟨rfl, rfl⟩
  rw [c1.1, c1.2] at s1
  cases hd : DBL l
  · have h0 : dblN l = 0 := dblN_single hd
    have e := v5; rw [h0] at e
    simp only [SymState.toState_getReg, dbAS.res, RegFile.get, E.eval, BinOp.eval, h8] at e
    have p1 := bv_reloc_off SG_PC_dbl 0x0#64 (dbAS.res.pc.eval s) 0x10#64 (by
      simp only [dbAS.res, E.eval, BinOp.eval, CmpOp.eval, UnOp.eval, h8, e]; decide)
    generalize hu : dbAS.res.st.toState s (dbAS.res.pc.eval s + (SG_PC_dbl + BitVec.ofNat 64 (4 * 0) - 0x1000#64)) = u at *
    have pu : u.pc = SG_PC_dbl + BitVec.ofNat 64 (4 * 4) := by rw [← hu, SymState.toState_pc, p1]
    have hf2 : fetch signImage u = some (.base (.JAL .x0 0x1fdcac#21)) :=
      (CodeAt.fetch_at codeAt_SG_dbl 4 _ rfl u pu).trans rfl
    have s2 : ColdSteps u 1 1 ((u.setReg .x0 (u.pc + 4#64)).setPC (u.pc + signExtend21 0x1fdcac#21)) :=
      PSteps.of_jal (P := ColdPC) hf2 (pu ▸ dbl_cold 4 (by decide))
    have pu2 : ((u.setReg .x0 (u.pc + 4#64)).setPC (u.pc + signExtend21 0x1fdcac#21)).pc = SG_PC_hout_nodem := by
      change u.pc + signExtend21 0x1fdcac#21 = SG_PC_hout_nodem; rw [pu]; decide
    have hnr2 : ∀ r, ((u.setReg .x0 (u.pc + 4#64)).setPC (u.pc + signExtend21 0x1fdcac#21)).getReg r = u.getReg r := fun r => by
      rw [MachineState.getReg_setPC]; rfl
    have hm2 : ∀ x, ((u.setReg .x0 (u.pc + 4#64)).setPC (u.pc + signExtend21 0x1fdcac#21)).getMem x = u.getMem x := fun _ => by simp
    have h3 := hyb_hout_nodem _ pu2 a
      ((hm2 _).trans ((m1 _).trans (by simpa using hA 0 (by decide))))
      ((hm2 _).trans ((m1 _).trans (hA 1 (by decide))))
      ((hm2 _).trans ((m1 _).trans (hA 2 (by decide))))
    rw [show leafFinM l tree lf a = pure (leafNodeOf l a) by simp [leafFinM, hd]]
    refine (HybRun.steps_then (s1.trans s2) (h3.map (fun _ => leafNodeOf l a))).conseq (by decide) ?_
    rintro y _ cst ⟨c0, c3, _, hc0, hb0, _, ⟨_, ⟨hcy3, hbl3, _, y10, y11, y12, hret⟩, rfl⟩, _, rfl⟩ _
    refine ⟨hret.1.trans (by rw [hnr2 .x1, ← hu]; rfl), ?_, inLeaf_leafNodeOf l a, ?_, fun x _ => (hret.2.2 x (by simp)).trans ((hm2 x).trans (m1 x)), ?_⟩
    · rw [leafNodeOf_single hd]; exact ⟨y10, y11, y12⟩
    · exact (r1.trans (fun r _ => hnr2 r) hid hid).trans hret.2.1 hid (by decide)
    · rw [h0]; simp [Cost, ExecCost.add, hb0, hbl3] at *; omega
  · have h0 : dblN l = 1 := by simp [dblN, hd]
    have e := v5; rw [h0] at e
    simp only [SymState.toState_getReg, dbAS.res, RegFile.get, E.eval, BinOp.eval, h8] at e
    have p1 := bv_reloc_off SG_PC_dbl 0x0#64 (dbAS.res.pc.eval s) 0x14#64 (by
      simp only [dbAS.res, E.eval, BinOp.eval, CmpOp.eval, UnOp.eval, h8, e]; decide)
    have q10 : (dbAS.res.st.toState s (dbAS.res.pc.eval s + (SG_PC_dbl + BitVec.ofNat 64 (4 * 0) - 0x1000#64))).getReg .x10 = BitVec.ofNat 64 A :=
      (show _ = s.getReg .x10 from rfl).trans h10
    generalize hu : dbAS.res.st.toState s (dbAS.res.pc.eval s + (SG_PC_dbl + BitVec.ofNat 64 (4 * 0) - 0x1000#64)) = u at *
    have pu : u.pc = SG_PC_dbl + BitVec.ofNat 64 (4 * 5) := by rw [← hu, SymState.toState_pc, p1]
    have u8 := (r1 .x8 (by decide)).trans h8
    have u9 := (r1 .x9 (by decide)).trans h9
    have u18 := (r1 .x18 (by decide)).trans h18
    have u1 : u.getReg .x1 = s.getReg .x1 := by rw [← hu]; rfl
    have hAu : ∀ i < 4, u.getMem (ADDR_HOUT + BitVec.ofNat 64 (8 * i)) = a.extractLsb' (64 * i) 64 := fun i hi => (m1 _).trans (hA i hi)
    have hAneW : ∀ x y : Nat, x < 64 → y < 64 → x ≠ y → BitVec.ofNat 64 (A + x) ≠ BitVec.ofNat 64 (A + y) := fun x y hx hy hne eq => by
      have := congrArg BitVec.toNat eq; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
    have hAc : ∀ x : Nat, x < 64 → BitVec.ofNat 64 (A + x) ≠ ADDR_HOUT ∧ BitVec.ofNat 64 (A + x) ≠ ADDR_HOUT + 8#64 ∧
        BitVec.ofNat 64 (A + x) ≠ ADDR_HOUT + 16#64 ∧ BitVec.ofNat 64 (A + x) ≠ ADDR_HOUT + 24#64 := fun x hx => by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro eq; have := congrArg BitVec.toNat eq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp only [ADDR_HOUT, BitVec.toNat_add, BitVec.reduceToNat] at this; omega)
    have w0 : u.getMem 4160#64 = a.extractLsb' 0 64 := by rw [show (4160#64 : Word) = ADDR_HOUT + BitVec.ofNat 64 (8 * 0) from by decide]; exact hAu 0 (by decide)
    have w1 : u.getMem 4168#64 = a.extractLsb' 64 64 := by rw [show (4168#64 : Word) = ADDR_HOUT + BitVec.ofNat 64 (8 * 1) from by decide]; exact hAu 1 (by decide)
    have w2 : u.getMem 4176#64 = a.extractLsb' 128 64 := by rw [show (4176#64 : Word) = ADDR_HOUT + BitVec.ofNat 64 (8 * 2) from by decide]; exact hAu 2 (by decide)
    have w3 : u.getMem 4184#64 = a.extractLsb' 192 64 := by rw [show (4184#64 : Word) = ADDR_HOUT + BitVec.ofNat 64 (8 * 3) from by decide]; exact hAu 3 (by decide)
    have s3 := dbl_blk 5 22 rfl (by decide) dbBS rfl u pu (by
      simp only [Result.obligsSafe, dbBS.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, q10, and_true]
      simp only [bv_ofNat_add]
      repeat' apply And.intro
      all_goals first | exact av8_nat_low (by omega) (by unfold VM_LO; omega) | exact HtVer.ofNat_ne (by omega) (by omega) (by omega))
    have c3 : dbBS.res.steps = 22 ∧ dbBS.res.cycles = 22 := ⟨rfl, rfl⟩
    rw [c3.1, c3.2] at s3
    have p3 := bv_reloc_off SG_PC_dbl 0x14#64 (dbBS.res.pc.eval u) 0x6c#64 (by simp [dbBS.res, E.eval])
    generalize hv : dbBS.res.st.toState u (dbBS.res.pc.eval u + (SG_PC_dbl + BitVec.ofNat 64 (4 * 5) - 0x1000#64)) = v at *
    have v5' : v.getReg .x5 = 0#64 := by rw [← hv]; rfl
    have v10 : v.getReg .x10 = BitVec.ofNat 64 A := by rw [← hv]; exact (show _ = u.getReg .x10 from rfl).trans q10
    have v11 : v.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by rw [← hv]; rfl
    have v12 : v.getReg .x12 = ADDR_HOUT := by rw [← hv]; rfl
    have v1' : v.getReg .x1 = s.getReg .x1 := by rw [← hv]; exact (show _ = u.getReg .x1 from rfl).trans u1
    have r3 : RegsPreserved dblClob u v := by rw [← hv]; exact SymState.regsPreserved rfl u _
    have m3 : MemEqOutside [(A, A + 64)] u v := fun x hx => by
      have h := hx (A, A + 64) (by simp)
      rw [← hv]; apply memEval_eq_of_ne
      simp only [dbBS.res, List.forall_mem_cons, Addr.eval, E.eval, BinOp.eval, q10, List.forall_mem_nil, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> (rintro rfl; rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)] at h; simp only at h; omega)
    have hq : hashInput v = wireLeaf2 l tree lf a := by
      unfold wireLeaf2 wireRep
      apply hashInput_eq_mkQuery _ (BitVec.ofNat 64 A) 1 (by decide) _ v10 v11 (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      intro j hj
      rw [← hv]
      interval_cases j <;> (
        simp only [SymState.toState_getMem, dbBS.res, memEval, Addr.eval, E.eval, BinOp.eval, u8, u9, q10, u18, w0, w1, w2, w3,
          Nat.reduceMul, hAc, bv_ofNat_add]
        repeat' rw [if_neg (hAneW _ _ (by decide) (by decide) (by decide))]
        simp only [↓reduceIte])
      · exact HtVer.hdr_rep l lf (by omega) (by omega)
      all_goals rfl
    have pv : v.pc = SG_PC_dbl + BitVec.ofNat 64 (4 * 27) := by rw [← hv, SymState.toState_pc]; rw [show SG_PC_dbl + BitVec.ofNat 64 (4 * 5) = SG_PC_dbl + 0x14#64 from rfl, p3]
    have hf : fetch signImage v = some (.base .ECALL) := (CodeAt.fetch_at codeAt_SG_dbl 27 0x00000073#32 rfl v pv).trans decode_ecall
    have hav := hashArgumentsValid_of v (BitVec.ofNat 64 A) ADDR_HOUT 1 v10 v11 v12 le_rfl (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact hA3)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (by decide) (by decide)
    have hhash := HybRun.of_hash hf v5' hav
      ⟨Or.inl (by rw [v10, v11, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega),
       Or.inl (by rw [v12]; decide)⟩
      (pv ▸ dbl_cold 27 (by decide)) hq
    rw [show leafFinM l tree lf a = hQuery (wireLeaf2 l tree lf a) >>= fun a2 => pure (leafNodeOf l a2) by simp [leafFinM, hd]]
    have hrest := hhash.bind (ideal₂ := fun a2 => pure (leafNodeOf l a2)) (m₂ := 25 * 2 + 80 + 25 * 6)
      (P₂ := fun _ _ _ t nd c => t.pc = s.getReg .x1 &&& ~~~1#64 ∧ NodeRegs t .x10 .x11 .x12 nd ∧ InLeaf l nd ∧
        RegsPreserved dblClob s t ∧ MemEqOutside [(0x1000, 0x1060), (A, A + 64)] s t ∧ Cost c 300 0) (fun w a2 c hw _ => by
      obtain ⟨rfl, _, _, _⟩ := hw
      have hwo := writeHash_getMem_words v a2; rw [v12] at hwo
      have pw : (writeHash v a2).pc = SG_PC_dbl + BitVec.ofNat 64 (4 * 28) := by rw [writeHash_pc, pv, BitVec.add_assoc]; decide
      have s4 := dbl_blk 28 1 rfl (by decide) dbCS rfl (writeHash v a2) pw (by simp [Result.obligsSafe, dbCS.res, Oblig.allSafe])
      have p4 := bv_reloc_off SG_PC_dbl 0x70#64 (dbCS.res.pc.eval (writeHash v a2)) 0x74#64 (by simp [dbCS.res, E.eval])
      generalize hw4 : dbCS.res.st.toState (writeHash v a2) (dbCS.res.pc.eval (writeHash v a2) + (SG_PC_dbl + BitVec.ofNat 64 (4 * 28) - 0x1000#64)) = w4 at *
      have pw4 : w4.pc = SG_PC_dbl + BitVec.ofNat 64 (4 * 29) := by rw [← hw4, SymState.toState_pc]; rw [show SG_PC_dbl + BitVec.ofNat 64 (4 * 28) = SG_PC_dbl + 0x70#64 from rfl, p4]
      have t28 : w4.getReg .x28 = s.getReg .x1 := by rw [← hw4]; exact (show _ = (writeHash v a2).getReg .x1 from rfl).trans ((writeHash_getReg _ _ _).trans v1')
      have r4 : RegsPreserved dblClob (writeHash v a2) w4 := by rw [← hw4]; exact SymState.regsPreserved rfl _ _
      have m4 : ∀ x, w4.getMem x = (writeHash v a2).getMem x := by rw [← hw4]; exact SymState.memEq_of_nil rfl _ _
      have c4 : dbCS.res.steps = 1 ∧ dbCS.res.cycles = 1 := ⟨rfl, rfl⟩; rw [c4.1, c4.2] at s4
      have hf5 : fetch signImage w4 = some (.base (.JAL .x1 0x1fdc48#21)) :=
        (CodeAt.fetch_at codeAt_SG_dbl 29 _ rfl w4 pw4).trans rfl
      have s5 : ColdSteps w4 1 1 ((w4.setReg .x1 (w4.pc + 4#64)).setPC (w4.pc + signExtend21 0x1fdc48#21)) :=
        PSteps.of_jal (P := ColdPC) hf5 (pw4 ▸ dbl_cold 29 (by decide))
      have pw5 : ((w4.setReg .x1 (w4.pc + 4#64)).setPC (w4.pc + signExtend21 0x1fdc48#21)).pc = SG_PC_hout_nodem := by
        change w4.pc + signExtend21 0x1fdc48#21 = SG_PC_hout_nodem; rw [pw4]; decide
      have ra5 : ((w4.setReg .x1 (w4.pc + 4#64)).setPC (w4.pc + signExtend21 0x1fdc48#21)).getReg .x1 &&& ~~~1#64 = SG_PC_dbl + BitVec.ofNat 64 (4 * 30) := by
        rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), pw4]; decide
      have r5 : ∀ r, r ≠ .x1 → ((w4.setReg .x1 (w4.pc + 4#64)).setPC (w4.pc + signExtend21 0x1fdc48#21)).getReg r = w4.getReg r := fun r hr => by
        rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
      have m5 : ∀ x, ((w4.setReg .x1 (w4.pc + 4#64)).setPC (w4.pc + signExtend21 0x1fdc48#21)).getMem x = w4.getMem x := fun _ => by simp
      have h6 := hyb_hout_nodem _ pw5 a2 ((m5 _).trans ((m4 _).trans (by simpa using hwo.1)))
        ((m5 _).trans ((m4 _).trans hwo.2.1)) ((m5 _).trans ((m4 _).trans hwo.2.2.1))
      refine ((HybRun.steps_then (s4.trans s5) (h6.map (fun _ => leafNodeOf l a2))).then_steps_var (M := 6) ?_).conseq (by omega) (fun _ _ _ h _ => h)
      rintro y _ c46 ⟨c45, c6, _, hc45, hb45, _, ⟨_, ⟨hcy6, hbl6, _, y10, y11, y12, hret6⟩, rfl⟩, _, rfl⟩ _
      have py : y.pc = SG_PC_dbl + BitVec.ofNat 64 (4 * 30) := hret6.1.trans ra5
      have y28 : y.getReg .x28 = s.getReg .x1 := (hret6.2.1 .x28 (by decide)).trans ((r5 .x28 (by decide)).trans t28)
      have s7 := dbl_blk 30 5 rfl (by decide) dbDS rfl y py (by simp [Result.obligsSafe, dbDS.res, Oblig.allSafe])
      have p7 := bv_reloc_off SG_PC_dbl 0x78#64 (dbDS.res.pc.eval y) 0x8c#64 (by simp [dbDS.res, E.eval])
      generalize hw7 : dbDS.res.st.toState y (dbDS.res.pc.eval y + (SG_PC_dbl + BitVec.ofNat 64 (4 * 30) - 0x1000#64)) = w7 at *
      have c7 : dbDS.res.steps = 5 ∧ dbDS.res.cycles = 5 := ⟨rfl, rfl⟩; rw [c7.1, c7.2] at s7
      have pw7 : w7.pc = SG_PC_dbl + BitVec.ofNat 64 (4 * 35) := by rw [← hw7, SymState.toState_pc]; rw [show SG_PC_dbl + BitVec.ofNat 64 (4 * 30) = SG_PC_dbl + 0x78#64 from rfl, p7]
      have hf8 : fetch signImage w7 = some (.base (.JALR .x0 .x28 0#12)) :=
        (CodeAt.fetch_at codeAt_SG_dbl 35 _ rfl w7 pw7).trans rfl
      have s8 : ColdSteps w7 1 1 (w7.setPC (w7.getReg .x28 &&& ~~~1#64)) :=
        PSteps.of_jr (P := ColdPC) hf8 (pw7 ▸ dbl_cold 35 (by decide))
      have z28 : w7.getReg .x28 = s.getReg .x1 := by rw [← hw7]; exact (show _ = y.getReg .x28 from rfl).trans y28
      obtain ⟨k0, k1, k2⟩ := HtVer.leaf_words hd a2
      have n10 : w7.getReg .x10 = nodeLo0 (leafNodeOf l a2) := by rw [← hw7]; exact ((show _ = y.getReg .x10 from rfl).trans y10).trans k0.symm
      have n11 : w7.getReg .x11 = nodeLo1 (leafNodeOf l a2) := by rw [← hw7, k1, ← y11]; rfl
      have n12 : w7.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (leafNodeOf l a2)) := by rw [← hw7, k2, ← y12]; rfl
      have r7 : RegsPreserved dblClob y w7 := by rw [← hw7]; exact SymState.regsPreserved rfl _ _
      have m7 : ∀ x, w7.getMem x = y.getMem x := by rw [← hw7]; exact SymState.memEq_of_nil rfl _ _
      refine ⟨6, 6, _, le_rfl, s7.trans s8, fun hk7 hc7 _ hcle => ⟨?_, ⟨?_, ?_, ?_⟩, inLeaf_leafNodeOf l a2, ?_, ?_, ?_⟩⟩
      · show w7.getReg .x28 &&& ~~~1#64 = _; rw [z28]
      · rw [MachineState.getReg_setPC]; exact n10
      · rw [MachineState.getReg_setPC]; exact n11
      · rw [MachineState.getReg_setPC]; exact n12
      · intro r hr
        rw [MachineState.getReg_setPC]
        exact ((((r1.trans r3 hid hid).trans (fun r _ => writeHash_getReg _ _ _) hid hid).trans r4 hid hid).trans
          (fun r hr => r5 r (fun h => hr (by simp [h, dblClob]))) hid hid |>.trans hret6.2.1 hid (by decide) |>.trans r7 hid hid) r hr
      · intro x hx
        rw [MachineState.getMem_setPC, m7, hret6.2.2 x (by simp), m5, m4]
        have h0' := hx (0x1000, 0x1060) (by simp)
        rw [writeHash_getMem_ne _ _ _ (by rw [v12]; rintro rfl; revert h0'; decide) (by rw [v12]; rintro rfl; revert h0'; decide)
          (by rw [v12]; rintro rfl; revert h0'; decide) (by rw [v12]; rintro rfl; revert h0'; decide)]
        rw [m3 x (fun r hr => hx r (by simp at hr; simp [hr])), m1]
      · simp [Cost, ExecCost.add, hb45, hbl6] at *; omega)
    refine (HybRun.steps_then (s1.trans s3) hrest).conseq (by decide) ?_
    rintro t nd c ⟨c13, c_r, _, hc13, hb13, _, ⟨_, _, c_h, c_end, ⟨_, _, hcy_h, hbl_h, _⟩, _, ⟨p', n', il', r', m', cost_end⟩, _, rfl⟩, _, rfl⟩ _
    have hbw : (wireLeaf2 l tree lf a).blocks = 1 := rfl
    rw [hbw] at hcy_h hbl_h
    refine ⟨p', n', il', r', m', ?_⟩
    have hc1 : Cost c13 (27 * 26) 0 := ⟨by simp [hb13]; omega, by omega⟩
    have hc2 : Cost c_h 25 1 := ⟨by rw [hbl_h]; omega, by omega⟩
    exact cost_mono (cost_add hc1 (cost_add hc2 cost_end)) (by rw [h0]; omega) (by rw [h0])

end ShrincsGolfCandidate.S2769.Machine.SgFieldHyb
