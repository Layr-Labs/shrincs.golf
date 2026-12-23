-- Modified 2026-12-22 (Yukon, P6c: shared Starts/PRF/desc/packet/strip/pack/memcpy routines; prepareCode[182..271] relocated into freed holes; ours)
-- Modified 2026-12-18 (Yukon, X3: packer callees in the conversion pad): X1a part: PiHiker's shared entry (`sharedEntry`, `shortHead`, `shortInit`, `convert_shared`) appended; PiHiker's shared conversion entry (ConvShare, 2026-12-16) ported from our link W2b.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.Machine.TreeLeafFieldDiv

namespace ShrincsGolfCandidate.S2769.Machine.FieldRun

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

theorem joinAns_lt : ∀ as : List (BitVec 256), joinAns as < 2 ^ (64 * (4 * as.length))
  | [] => by simp [joinAns]
  | a :: as => by
    have h := joinAns_lt as
    have ha := a.isLt
    rw [joinAns, List.length_cons, show 64 * (4 * (as.length + 1)) = 256 + 64 * (4 * as.length) by ring, pow_add]
    generalize 2 ^ (64 * (4 * as.length)) = B at *
    omega

theorem joinAns_limb : ∀ (as : List (BitVec 256)) (j i : Nat), j < as.length → i < 4 →
    BitVec.ofNat 64 (joinAns as / 2 ^ (64 * (4 * j + i))) = (as.getD j 0).extractLsb' (64 * i) 64
  | a :: as, 0, i, _, hi => by
    apply BitVec.eq_of_toNat_eq
    rw [joinAns, List.getD_cons_zero, BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    interval_cases i <;> simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one, Nat.reduceMul] <;> omega
  | a :: as, j + 1, i, hj, hi => by
    have ha := a.isLt
    rw [List.getD_cons_succ, ← joinAns_limb as j i (by simpa using hj) hi, joinAns, show 64 * (4 * (j + 1) + i) = 256 + 64 * (4 * j + i) by ring, pow_add,
      ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt ha, Nat.zero_add]

private def cfP1 : List (BitVec 32) := (CODE_coefs.drop 39).take 1
private def cfP2 : List (BitVec 32) := (CODE_coefs.drop 41).take 5
shrincs_block cfSymP1 := symRun {} cfP1 0x1000#64 30
shrincs_block cfSymP2 := symRun {} cfP2 0x1000#64 30
private theorem cfIndP1 : allPcIndep cfP1 = true := rfl
private theorem cfIndP2 : allPcIndep cfP2 = true := rfl

def PrfBuf (s : MachineState) (seed : BitVec 128) (tree : Nat) : Prop :=
  s.getMem 0x1008#64 = BitVec.ofNat 64 tree ∧ s.getMem 0x1010#64 = seed.extractLsb' 0 64 ∧ s.getMem 0x1018#64 = seed.extractLsb' 64 64 ∧
    s.getMem 0x1020#64 = 0#64 ∧ s.getMem 0x1028#64 = 0#64 ∧ s.getMem 0x1030#64 = 0#64 ∧ s.getMem 0x1038#64 = 0#64

def PrfRegs (s : MachineState) : Prop := s.getReg .x5 = 0#64 ∧ s.getReg .x7 = 0x10000000#64 ∧ s.getReg .x10 = 0x1000#64 ∧ s.getReg .x11 = 64#64 ∧ s.getReg .x16 = 0x1000#64

def prfClob : List Reg := [.x6, .x9, .x12, .x13]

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

theorem cf_turn {image : Image} {p : Word} (hc : CodeAt image p CODE_coefs) (seed : BitVec 128) (l tree g c r : Nat) (hcr : c + r < 13)
    (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 39)) (h6 : s.getReg .x6 = packHdr0 TAG_PRF 0 l g c 0 0) (hR : PrfRegs s)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 (0x4000 + 32 * c)) (h13 : s.getReg .x13 = BitVec.ofNat 64 r) (hB : PrfBuf s seed tree) :
    SimRun image s (hQuery (wirePrfHt l tree g c seed)) 7 (fun t a k =>
      t.pc = p + BitVec.ofNat 64 (4 * if r = 0 then 46 else 39) ∧ RegsPreserved prfClob s t ∧ t.getReg .x6 = packHdr0 TAG_PRF 0 l g (c + 1) 0 0 ∧
      t.getReg .x12 = BitVec.ofNat 64 (0x4000 + 32 * (c + 1)) ∧ t.getReg .x9 = BitVec.ofNat 64 (0x4000 + 32 * c + 24) ∧
      (∀ r', r = r' + 1 → t.getReg .x13 = BitVec.ofNat 64 r') ∧ (∀ i < 4, t.getMem (BitVec.ofNat 64 (0x4000 + 32 * c + 8 * i)) = a.extractLsb' (64 * i) 64) ∧
      MemEqOutside [(0x1000, 0x1008), (0x4000 + 32 * c, 0x4000 + 32 * (c + 1))] s t ∧ k = ⟨7, 6 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  obtain ⟨h5, h7, h10, h11, h16⟩ := hR
  have s1 := symRun_reloc cfSymP1 cfIndP1 (CodeAt.sub hc 39 1 (by decide)) s hpc (by
    simp only [Result.obligs, cfSymP1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h16]; decide)
  generalize hq1 : cfSymP1.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 39) - 0x1000#64) = q1 at *
  have r1 : ∀ r, (cfSymP1.res.st.toState s q1).getReg r = s.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp)
  have a1 : (cfSymP1.res.st.toState s q1).getMem 0x1000#64 = packHdr0 TAG_PRF 0 l g c 0 0 := by
    have := read_reg cfSymP1.res.st s q1 .x16 0#64 (v := .reg .x6) rfl
    rw [h16] at this; exact this.trans h6
  have m1 : ∀ m, m ≠ 0x1000#64 → (cfSymP1.res.st.toState s q1).getMem m = s.getMem m := fun m hm => by
    rw [SymState.toState_getMem, memEval_eq_of_ne]
    intro kv hkv
    simp only [cfSymP1.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    subst hkv
    simpa only [Addr.eval, E.eval, h16, BitVec.add_zero] using hm
  have p1 : (cfSymP1.res.st.toState s q1).pc = p + BitVec.ofNat 64 (4 * 40) := hq1.symm.trans (bv_reloc_off p _ _ _ (by simp [cfSymP1.res, E.eval]))
  generalize cfSymP1.res.st.toState s q1 = t1 at *
  have hf : fetch image t1 = some (.base .ECALL) := (CodeAt.fetch_at hc 40 0x00000073#32 rfl t1 p1).trans decode_ecall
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
  refine ((SimRun.steps_then s1 (SimRun.of_hash hf (by rw [r1, h5]) hva hq)).then_steps_var (M := 5) ?_).conseq (by simp [cfSymP1.res]) (fun _ _ _ h _ => h)
  rintro t a k ⟨k', ⟨rfl, rfl⟩, -, rfl⟩ -
  have hwo := writeHash_getMem_words t1 a
  have hwn := writeHash_getMem_ne t1 a
  have e12 := (r1 .x12).trans h12
  rw [e12] at hwo hwn
  have rz : ∀ r, (writeHash t1 a).getReg r = s.getReg r := fun r => (writeHash_getReg t1 a r).trans (r1 r)
  have pz : (writeHash t1 a).pc = p + BitVec.ofNat 64 (4 * 41) := by rw [writeHash_pc, p1, BitVec.add_assoc]; rfl
  generalize writeHash t1 a = z at *
  have s3 := symRun_reloc cfSymP2 cfIndP2 (CodeAt.sub hc 41 5 (by decide)) z pz (by simp [Result.obligs, cfSymP2.res, Oblig.all])
  obtain ⟨g1, g2⟩ := ge_dec r (by omega)
  have m3 := SymState.memEq_of_nil (st := cfSymP2.res.st) rfl z (cfSymP2.res.pc.eval z + (p + BitVec.ofNat 64 (4 * 41) - 0x1000#64))
  refine ⟨_, _, _, by simp [cfSymP2.res], s3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [SymState.toState_pc, cfSymP2.res, E.eval, BinOp.eval, rz, h13, g1, decide_eq_true_eq]
    by_cases h0 : r = 0
    · rw [if_pos h0, if_neg (by omega)]
      exact bv_reloc_off p _ _ _ (by decide)
    · rw [if_neg h0, if_pos h0]
      exact bv_reloc_off p _ _ _ (by decide)
  · intro r hr
    rw [SymState.regsPreserved (clob := prfClob) rfl z _ r hr, rz]
  · simp only [SymState.toState_getReg, cfSymP2.res, RegFile.get, E.eval, BinOp.eval, rz, h6, h7]
    exact hdr_succ l g c (by omega)
  · simp only [SymState.toState_getReg, cfSymP2.res, RegFile.get, E.eval, BinOp.eval, rz, h12]
    exact bv_ofNat_add _ 32
  · simp only [SymState.toState_getReg, cfSymP2.res, RegFile.get, E.eval, BinOp.eval, rz, h12]
    exact bv_ofNat_add _ 24
  · intro r' hr'
    simp only [SymState.toState_getReg, cfSymP2.res, RegFile.get, E.eval, BinOp.eval, rz, h13]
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
  · simp [ExecCost.add, cfSymP1.res, cfSymP2.res]; omega

theorem cf_prf {image : Image} {p : Word} (hc : CodeAt image p CODE_coefs) (seed : BitVec 128) (l tree g : Nat) :
    ∀ r c, c + r < 13 → ∀ s : MachineState, s.pc = p + BitVec.ofNat 64 (4 * 39) → s.getReg .x6 = packHdr0 TAG_PRF 0 l g c 0 0 → PrfRegs s →
      s.getReg .x12 = BitVec.ofNat 64 (0x4000 + 32 * c) → s.getReg .x13 = BitVec.ofNat 64 r → PrfBuf s seed tree →
      SimRun image s (seqM (fun c => hQuery (wirePrfHt l tree g c seed)) (r + 1) c) (7 * (r + 1)) (fun t as k =>
        t.pc = p + BitVec.ofNat 64 (4 * 46) ∧ RegsPreserved prfClob s t ∧ t.getReg .x9 = BitVec.ofNat 64 (0x4000 + 32 * (c + r) + 24) ∧ as.length = r + 1 ∧
        (∀ j < r + 1, ∀ i < 4, t.getMem (BitVec.ofNat 64 (0x4000 + 32 * (c + j) + 8 * i)) = (as.getD j 0).extractLsb' (64 * i) 64) ∧
        MemEqOutside [(0x1000, 0x1008), (0x4000 + 32 * c, 0x4000 + 32 * (c + r + 1))] s t ∧
        k = ⟨7 * (r + 1), (6 + ORACLE_QUERY_RISCV_CYCLES) * (r + 1), r + 1, r + 1⟩) := by
  intro r
  induction r with
  | zero =>
    intro c hcr s hpc h6 hR h12 h13 hB
    have h := (cf_turn hc seed l tree g c 0 hcr s hpc h6 hR h12 h13 hB).map (fun a => [a])
    have e : seqM (fun c => hQuery (wirePrfHt l tree g c seed)) (0 + 1) c = (fun a => [a]) <$> hQuery (wirePrfHt l tree g c seed) := by
      simp [seqM]
    rw [e]
    refine h.conseq (by omega) ?_
    rintro t as k ⟨a, ⟨pt, rt, -, -, e9, -, wt, mt, rfl⟩, rfl⟩ -
    refine ⟨pt, rt, e9, rfl, fun j hj i hi => ?_, mt, by simp⟩
    obtain rfl : j = 0 := by omega
    exact wt i hi
  | succ r ih =>
    intro c hcr s hpc h6 hR h12 h13 hB
    have h := (cf_turn hc seed l tree g c (r + 1) hcr s hpc h6 hR h12 h13 hB).bind
      (ideal₂ := fun a => (fun as => a :: as) <$> seqM (fun c => hQuery (wirePrfHt l tree g c seed)) (r + 1) (c + 1)) (m₂ := 7 * (r + 1))
      (P₂ := fun t a k1 u bs k => ∃ as, (u.pc = p + BitVec.ofNat 64 (4 * 46) ∧ RegsPreserved prfClob t u ∧ u.getReg .x9 = BitVec.ofNat 64 (0x4000 + 32 * (c + 1 + r) + 24) ∧
        as.length = r + 1 ∧ (∀ j < r + 1, ∀ i < 4, u.getMem (BitVec.ofNat 64 (0x4000 + 32 * (c + 1 + j) + 8 * i)) = (as.getD j 0).extractLsb' (64 * i) 64) ∧
        MemEqOutside [(0x1000, 0x1008), (0x4000 + 32 * (c + 1), 0x4000 + 32 * (c + 1 + r + 1))] t u ∧
        k = ⟨7 * (r + 1), (6 + ORACLE_QUERY_RISCV_CYCLES) * (r + 1), r + 1, r + 1⟩) ∧ bs = a :: as)
      (by
        rintro t a k ⟨pt, rt, e6, e12, -, e13, wt, mt, -⟩ -
        have hM : ∀ m : Word, (m.toNat < 0x1000 ∨ 0x1008 ≤ m.toNat) → m.toNat < 0x4000 → t.getMem m = s.getMem m := fun m h1 h2 => mt m fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact h1
          · left; simp only; omega
        obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hB
        obtain ⟨h5, h7, h10, h11, h16⟩ := hR
        exact (ih (c + 1) (by omega) t pt e6 ⟨(rt _ (by decide)).trans h5, (rt _ (by decide)).trans h7, (rt _ (by decide)).trans h10, (rt _ (by decide)).trans h11,
          (rt _ (by decide)).trans h16⟩ e12 (e13 r rfl) ⟨(hM _ (by decide) (by decide)).trans b1, (hM _ (by decide) (by decide)).trans b2,
          (hM _ (by decide) (by decide)).trans b3, (hM _ (by decide) (by decide)).trans b4, (hM _ (by decide) (by decide)).trans b5,
          (hM _ (by decide) (by decide)).trans b6, (hM _ (by decide) (by decide)).trans b7⟩).map _)
    have e : seqM (fun c => hQuery (wirePrfHt l tree g c seed)) (r + 1 + 1) c = (hQuery (wirePrfHt l tree g c seed) >>= fun a =>
        (fun as => a :: as) <$> seqM (fun c => hQuery (wirePrfHt l tree g c seed)) (r + 1) (c + 1)) := by
      rw [seqM]; simp only [map_eq_bind_pure_comp]; rfl
    rw [e]
    refine h.conseq (by omega) ?_
    rintro u bs k ⟨t, a, k1, k2, ⟨pt, rt, -, -, -, -, wt, mt, rfl⟩, -, ⟨as, ⟨pu, ru, e9, hl, wu, mu, rfl⟩, rfl⟩, -, rfl⟩ -
    refine ⟨pu, rt.trans ru (fun _ h => h) (fun _ h => h), by rw [e9]; congr 1; omega, by simp [hl], fun j hj i hi => ?_, fun m hm => ?_, ?_⟩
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

end ShrincsGolfCandidate.S2769.Machine.FieldRun

namespace ShrincsGolfCandidate.S2769.Machine.TreeField

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM)
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2769.Scheme (htCoefQuery htCoefM htCoefM_eq)
open ShrincsGolfCandidate.S2769 (wireHtCall htCalls coefsOf htCoefs)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open FieldRun (read_reg wof)

set_option maxRecDepth 8000

def prfLoopCode : List (BitVec 32) :=
  [0x00853023#32, 0x00000073#32, 0x02060613#32, 0x00940433#32, 0xfff98993#32, 0xfe0996e3#32]

def prfHeader (l : Fin 4) (i : Nat) : Word :=
  BitVec.ofNat 64 (1 + 4096 * l.val + 65536 * i)

theorem prfHeader_eq (l : Fin 4) {i : Nat} (hi : i < 315) :
    prfHeader l i = packHdr0 TAG_PRF 0 l i 0 0 0 := by
  simp only [prfHeader, packHdr0, TAG_PRF]
  rw [Nat.mod_eq_of_lt (by omega : l.val < 16), Nat.mod_eq_of_lt (by omega : i < 4096)]
  exact congrArg (BitVec.ofNat 64) (by omega)

theorem prfHeader_succ (l : Fin 4) (i : Nat) :
    prfHeader l i + 0x10000#64 = prfHeader l (i + 1) := by
  unfold prfHeader
  rw [show (0x10000#64 : Word) = BitVec.ofNat 64 65536 from rfl, bv_ofNat_add]
  exact congrArg (BitVec.ofNat 64) (by omega)

def prfLoopClob : List Reg := [.x8, .x12, .x19]

structure PrfLoopRegs (s : MachineState) (l : Fin 4) (i count : Nat) : Prop where
  service : s.getReg .x5 = 0#64
  source : s.getReg .x10 = 0x1000#64
  bytes : s.getReg .x11 = 64#64
  dest : s.getReg .x12 = BitVec.ofNat 64 (rawBase + 32 * i)
  header : s.getReg .x8 = prfHeader l i
  stride : s.getReg .x9 = 0x10000#64
  left : s.getReg .x19 = BitVec.ofNat 64 count

def prfLoopFrame (start count : Nat) : List (Nat × Nat) :=
  [(0x1000, 0x1008), (rawBase + 32 * start, rawBase + 32 * (start + count))]

def PrfAnswers (s : MachineState) (start : Nat) (as : List (BitVec 256)) : Prop :=
  ∀ j < as.length, ∀ k < 4,
    s.getMem (BitVec.ofNat 64 (rawBase + 32 * (start + j) + 8 * k)) =
      (as.getD j 0).extractLsb' (64 * k) 64

theorem PrfAnswers.joinAns_word {s : MachineState} {as : List (BitVec 256)}
    (h : PrfAnswers s 0 as) {k : Nat} (hk : k < 4 * as.length) :
    s.getMem (BitVec.ofNat 64 (rawBase + 8 * k)) =
      BitVec.ofNat 64 (ShrincsGolfCandidate.S2795.joinAns as / 2 ^ (64 * k)) := by
  have hl : k / 4 < as.length := by omega
  have hm : k % 4 < 4 := Nat.mod_lt _ (by decide)
  have eq := h (k / 4) hl (k % 4) hm
  have pos : 4 * (k / 4) + k % 4 = k := by omega
  rw [← FieldRun.joinAns_limb as _ _ hl hm, pos] at eq
  convert eq using 2
  exact congrArg (BitVec.ofNat 64) (by omega)

theorem PrfAnswers.joinAns_half {s : MachineState} {as : List (BitVec 256)}
    (h : PrfAnswers s 0 as) (hlen : as.length ≤ 315) {i : Nat} (hi : i < 8 * as.length) :
    s.getWord32 (BitVec.ofNat 64 (rawBase + 4 * i)) =
      BitVec.ofNat 32 (ShrincsGolfCandidate.S2795.joinAns as / 2 ^ (32 * i)) := by
  have hib : i / 2 < 4 * as.length := by omega
  have haddr : rawBase + 4 * i < 2 ^ 64 := by simp only [rawBase]; omega
  have align : alignToDword (BitVec.ofNat 64 (rawBase + 4 * i)) =
      BitVec.ofNat 64 (rawBase + 8 * (i / 2)) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, bv_ofNat_toNat_of_lt haddr, bv_ofNat_toNat_of_lt (by simp only [rawBase]; omega)]
    simp only [rawBase]
    omega
  have offset : byteOffset (BitVec.ofNat 64 (rawBase + 4 * i)) / 4 = i % 2 := by
    rw [byteOffset_eq, bv_ofNat_toNat_of_lt haddr]
    simp only [rawBase]
    omega
  have half (x k : Nat) (hk : k < 2) :
      (x % 2 ^ 64 / 2 ^ (k * 32)) % 2 ^ 32 = (x / 2 ^ (k * 32)) % 2 ^ 32 := by
    interval_cases k
    · simpa only [Nat.zero_mul, pow_zero, Nat.div_one] using Nat.mod_mod_of_dvd x (by decide : 2 ^ 32 ∣ 2 ^ 64)
    · rw [Nat.one_mul, ← show 2 ^ 32 * 2 ^ 32 = 2 ^ 64 by decide,
        Nat.mod_mul_right_div_self, Nat.mod_mod]
  unfold MachineState.getWord32
  rw [align, offset, h.joinAns_word hib, extractWord32]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    half _ _ (Nat.mod_lt _ (by decide)), BitVec.toNat_ofNat, Nat.div_div_eq_div_mul, ← pow_add]
  have eq : 64 * (i / 2) + i % 2 * 32 = 32 * i := by omega
  rw [eq]

private theorem wordValue_ofFn (n X : Nat) :
    wordValue (List.ofFn fun i : Fin n => X / 2 ^ (32 * i.val) % 2 ^ 32) = X % 2 ^ (32 * n) := by
  induction n generalizing X with
  | zero => simp only [List.ofFn_zero, wordValue, Nat.mul_zero, pow_zero, Nat.mod_one]
  | succ n ih =>
    rw [List.ofFn_succ, wordValue]
    simp only [Fin.val_zero, Nat.mul_zero, pow_zero, Nat.div_one]
    have eq (i : Fin n) : X / 2 ^ (32 * i.succ.val) = X / 2 ^ 32 / 2 ^ (32 * i.val) := by
      rw [Fin.val_succ, show 32 * (i.val + 1) = 32 + 32 * i.val by omega, pow_add, Nat.div_div_eq_div_mul]
    simp only [eq]
    rw [ih, show 32 * (n + 1) = 32 + 32 * n by omega, pow_add]
    exact Nat.mod_mul.symm

theorem PrfAnswers.conversion_input {s : MachineState} {as : List (BitVec 256)}
    (h : PrfAnswers s 0 as) (hlen : as.length ≤ 315) :
    wordValue (List.ofFn fun i : Fin (8 * as.length) =>
      (s.getWord32 (BitVec.ofNat 64 (rawBase + 4 * i.val))).toNat) =
        ShrincsGolfCandidate.S2795.joinAns as := by
  simp only [fun i : Fin (8 * as.length) => h.joinAns_half hlen i.isLt, BitVec.toNat_ofNat]
  rw [wordValue_ofFn, Nat.mod_eq_of_lt]
  simpa only [show ∀ n : Nat, 32 * (8 * n) = 64 * (4 * n) by intro n; ring]
    using FieldRun.joinAns_lt as

def prfSetupCode : List (BitVec 32) :=
  [0x00001537#32, 0x00050513#32, 0x00040637#32, 0x00060613#32, 0x000104b7#32, 0x00048493#32,
    0x04000593#32, 0x01253423#32, 0x01003303#32, 0x01803383#32, 0x00653823#32, 0x00753c23#32,
    0x02053023#32, 0x02053423#32, 0x02053823#32, 0x02053c23#32, 0x00000293#32]

def prfSetupClob : List Reg := [.x5, .x6, .x7, .x9, .x10, .x11, .x12]

shrincs_block prfSetupBlock := symRun {} prfSetupCode 0x1000#64 17

theorem prf_setup {image : Image} {entry : Word} (hc : CodeAt image entry prfSetupCode)
    {l : Fin 4} {tree : Fin (2 ^ 64)} {seed : BitVec 128} (s : MachineState) (hpc : s.pc = entry)
    (hh : s.getReg .x8 = prfHeader l 0) (ht : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hn : s.getReg .x19 = BitVec.ofNat 64 (prfCalls l))
    (hlo : s.getMem 16#64 = seed.extractLsb' 0 64)
    (hhi : s.getMem 24#64 = seed.extractLsb' 64 64) :
    ∃ t, Steps image s 17 17 t ∧ t.pc = entry + 68#64 ∧ RegsPreserved prfSetupClob s t ∧
      PrfLoopRegs t l 0 (prfCalls l) ∧ FieldRun.PrfBuf t seed tree ∧
      MemEqOutside [(0x1008, 0x1040)] s t := by
  have h := symRun_reloc prfSetupBlock rfl hc s hpc (by
    simp only [Result.obligs, prfSetupBlock.res, Oblig.all])
  let pc := prfSetupBlock.res.pc.eval s + (entry - 0x1000#64)
  let t := prfSetupBlock.res.st.toState s pc
  have read (off : Word) (v : E) (hv : readMem {} ⟨none, off⟩ prfSetupBlock.res.st.mem = some (v, [])) :
      t.getMem off = v.eval s := by
    rw [SymState.toState_getMem]
    exact readMem_sound hv s (by simp)
  refine ⟨t, h, bv_reloc_eq _ _ _ rfl, SymState.regsPreserved rfl s pc,
    ⟨rfl, rfl, rfl, rfl, hh, rfl, hn⟩, ?_, ?_⟩
  · exact ⟨(read _ (.reg .x18) rfl).trans ht, (read _ (.ld (.c 16#64)) rfl).trans hlo,
      (read _ (.ld (.c 24#64)) rfl).trans hhi, read _ (.c 0#64) rfl, read _ (.c 0#64) rfl,
      read _ (.c 0#64) rfl, read _ (.c 0#64) rfl⟩
  · apply SymState.memEqOutside s pc
    intro kv hk a ha
    have bound := ha _ (List.mem_cons_self ..)
    simp only [prfSetupBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rintro rfl <;> simp only [Addr.eval] at bound <;> exact absurd bound (by decide)

private theorem prfFrame_sub {a : Word} {i n j m : Nat}
    (hi : i ≤ j) (hn : j + m ≤ i + n)
    (ha : ∀ r ∈ prfLoopFrame i n, a.toNat < r.1 ∨ r.2 ≤ a.toNat) :
    ∀ r ∈ prfLoopFrame j m, a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
  have hh := ha _ (List.mem_cons_self ..)
  have hd := ha _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only [prfLoopFrame, List.mem_cons, List.not_mem_nil, or_false]
  rintro r (rfl | rfl)
  · exact hh
  · simp only at hd ⊢
    omega

private theorem prfFrame_buf {s t : MachineState} {i n : Nat}
    (h : MemEqOutside (prfLoopFrame i n) s t) {tree : Nat} {seed : BitVec 128}
    (hb : FieldRun.PrfBuf s seed tree) : FieldRun.PrfBuf t seed tree := by
  have hm (a : Word) (ha : 0x1008 ≤ a.toNat) (hb : a.toNat < rawBase) :
      t.getMem a = s.getMem a := h a (by
        simp only [prfLoopFrame, List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl)
        · exact Or.inr ha
        · exact Or.inl (by simp only; omega))
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩ := hb
  exact ⟨(hm _ (by decide) (by decide)).trans b₁, (hm _ (by decide) (by decide)).trans b₂,
    (hm _ (by decide) (by decide)).trans b₃, (hm _ (by decide) (by decide)).trans b₄,
    (hm _ (by decide) (by decide)).trans b₅, (hm _ (by decide) (by decide)).trans b₆,
    (hm _ (by decide) (by decide)).trans b₇⟩

private def prfStoreCode := prfLoopCode.take 1
private def prfNextCode := prfLoopCode.drop 2
shrincs_block prfStoreBlock := symRun {} prfStoreCode 0x1000#64 1
shrincs_block prfNextBlock := symRun {} prfNextCode 0x1000#64 4

theorem prf_turn {image : Image} {entry : Word} (hc : CodeAt image entry prfLoopCode)
    {l : Fin 4} {tree : Fin (2 ^ 64)} {seed : BitVec 128} {i remaining : Nat}
    (hi : i + (remaining + 1) ≤ 315) (s : MachineState) (hpc : s.pc = entry)
    (hr : PrfLoopRegs s l i (remaining + 1)) (hb : FieldRun.PrfBuf s seed tree) :
    SimRun image s (hQuery (htCoefQuery l tree i seed)) 6 fun t a cost =>
      t.pc = (if remaining = 0 then entry + 24#64 else entry) ∧
      RegsPreserved prfLoopClob s t ∧ PrfLoopRegs t l (i + 1) remaining ∧
      PrfAnswers t i [a] ∧ MemEqOutside (prfLoopFrame i 1) s t ∧
      cost = ⟨6, 5 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩ := by
  have hc₁ : CodeAt image entry prfStoreCode := by
    have h := CodeAt.sub hc 0 1 (by decide)
    change CodeAt image (entry + 0#64) prfStoreCode at h
    simpa only [BitVec.add_zero] using h
  have hstore := symRun_reloc prfStoreBlock rfl hc₁ s hpc (by
    simp only [Result.obligs, prfStoreBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hr.source]
    decide)
  let written := prfStoreBlock.res.st.toState s (prfStoreBlock.res.pc.eval s + (entry - 0x1000#64))
  change Steps image s 1 1 written at hstore
  have wp : written.pc = entry + 4#64 := bv_reloc_eq _ _ _ rfl
  have wr (r : Reg) : written.getReg r = s.getReg r :=
    SymState.regsPreserved (clob := []) rfl s _ r (by simp)
  have wm (a : Word) (ha : a ≠ 0x1000#64) : written.getMem a = s.getMem a := by
    rw [SymState.toState_getMem, memEval_eq_of_ne]
    intro kv hk
    have e : kv = _ := List.mem_singleton.mp hk
    subst kv
    simpa only [Addr.eval, E.eval, hr.source, BitVec.add_zero] using ha
  have wh : written.getMem 0x1000#64 = prfHeader l i := by
    have h := read_reg prfStoreBlock.res.st s
      (prfStoreBlock.res.pc.eval s + (entry - 0x1000#64)) .x10 0#64 (v := .reg .x8) rfl
    simpa only [hr.source, BitVec.add_zero, E.eval, hr.header] using h
  have hfetch : fetch image written = some (.base .ECALL) :=
    (CodeAt.fetch_at hc 1 0x00000073#32 rfl written wp).trans decode_ecall
  have hva : hashArgumentsValid written = true :=
    hashArgumentsValid_of written 0x1000#64 (BitVec.ofNat 64 (rawBase + 32 * i)) 1
      ((wr _).trans hr.source) ((wr _).trans hr.bytes) ((wr _).trans hr.dest)
      le_rfl (by decide) (by decide) (by rw [wof]; simp only [rawBase]; omega)
      (by rw [wof]; simp only [rawBase, MEMORY_BYTES]; omega)
  have hq : hashInput written = htCoefQuery l tree i seed := by
    unfold htCoefQuery wireHtCall wirePrfHt wirePrf
    apply hashInput_eq_mkQuery written 0x1000#64 1 le_rfl _
      ((wr _).trans hr.source) ((wr _).trans hr.bytes) (by decide) (by decide)
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩ := hb
    intro j hj
    interval_cases j
    · exact wh.trans (prfHeader_eq l (i := i) (by omega))
    · exact (wm _ (by decide)).trans b₁
    · exact (wm _ (by decide)).trans b₂
    · exact (wm _ (by decide)).trans b₃
    · exact (wm _ (by decide)).trans b₄
    · exact (wm _ (by decide)).trans b₅
    · exact (wm _ (by decide)).trans b₆
    · exact (wm _ (by decide)).trans b₇
  have hhash := SimRun.steps_then hstore
    (SimRun.of_hash hfetch (by rw [wr, hr.service]) hva hq)
  refine (hhash.then_steps_var (M := 4) ?_).conseq (by decide) (fun _ _ _ h _ => h)
  rintro _ a _ ⟨_, ⟨rfl, rfl⟩, -, rfl⟩ -
  let hashed := writeHash written a
  have hp : hashed.pc = entry + 8#64 := by rw [writeHash_pc, wp, BitVec.add_assoc]; rfl
  have zr (r : Reg) : hashed.getReg r = s.getReg r := (writeHash_getReg written a r).trans (wr r)
  have zwords := writeHash_getMem_words written a
  have zout := writeHash_getMem_ne written a
  rw [wr, hr.dest] at zwords zout
  have hc₂ : CodeAt image (entry + 8#64) prfNextCode := CodeAt.sub hc 2 4 (by decide)
  have hnext := symRun_reloc prfNextBlock rfl hc₂ hashed hp trivial
  let nextPC := prfNextBlock.res.pc.eval hashed + (entry + 8#64 - 0x1000#64)
  let next := prfNextBlock.res.st.toState hashed nextPC
  have nr : RegsPreserved prfLoopClob hashed next := SymState.regsPreserved rfl hashed nextPC
  have nm := SymState.memEq_of_nil (st := prfNextBlock.res.st) rfl hashed nextPC
  have decrement : BitVec.ofNat 64 (remaining + 1) + 0xffffffffffffffff#64 =
      BitVec.ofNat 64 remaining := by
    rw [← bv_ofNat_add, BitVec.add_assoc]
    exact BitVec.add_zero _
  have hzero : (BitVec.ofNat 64 remaining = 0#64) ↔ remaining = 0 := by
    constructor
    · intro h
      have e := congrArg BitVec.toNat h
      rw [bv_ofNat_toNat_of_lt (by omega)] at e
      exact e
    · rintro rfl
      rfl
  refine ⟨4, 4, next, by decide, hnext, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [next, nextPC, SymState.toState_pc, prfNextBlock.res, E.eval, BinOp.eval,
      CmpOp.eval, bne_iff_ne, zr, hr.left, decrement]
    by_cases hz : remaining = 0
    · have h : BitVec.ofNat 64 remaining = 0#64 := hzero.mpr hz
      rw [if_neg (fun hn => hn h), if_pos hz]
      exact bv_reloc_off entry 8#64 4112#64 24#64 rfl
    · have h : BitVec.ofNat 64 remaining ≠ 0#64 := fun e => hz (hzero.mp e)
      rw [if_pos h, if_neg hz]
      simpa only [BitVec.add_zero] using bv_reloc_off entry 8#64 4088#64 0#64 rfl
  · intro r hr
    exact (nr r hr).trans (zr r)
  · refine ⟨(nr _ (by decide)).trans ((zr _).trans hr.service), (nr _ (by decide)).trans ((zr _).trans hr.source),
      (nr _ (by decide)).trans ((zr _).trans hr.bytes), ?_, ?_,
      (nr _ (by decide)).trans ((zr _).trans hr.stride), ?_⟩
    · simp only [next, SymState.toState_getReg, prfNextBlock.res, RegFile.get, E.eval, BinOp.eval, zr, hr.dest]
      rw [show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, bv_ofNat_add]
      congr 1
    · simpa only [next, SymState.toState_getReg, prfNextBlock.res, RegFile.get, E.eval, BinOp.eval, zr, hr.header,
        hr.stride] using prfHeader_succ l i
    · simpa only [next, SymState.toState_getReg, prfNextBlock.res, RegFile.get, E.eval, BinOp.eval, zr, hr.left]
        using decrement
  · intro j hj k hk
    obtain rfl : j = 0 := by simpa using hj
    rw [nm, Nat.add_zero, ← bv_ofNat_add]
    interval_cases k
    · exact (congrArg hashed.getMem (BitVec.add_zero _)).trans zwords.1
    · exact zwords.2.1
    · exact zwords.2.2.1
    · exact zwords.2.2.2
  · intro x hx
    have hh := hx _ (List.mem_cons_self ..)
    have hd := hx _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hne (k : Nat) (hk : k < 32) : x ≠ BitVec.ofNat 64 (rawBase + 32 * i) + BitVec.ofNat 64 k := by
      rintro rfl
      rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by simp only [rawBase]; omega)] at hd
      simp only at hd
      omega
    rw [nm, zout x (by simpa only [BitVec.add_zero] using hne 0 (by decide))
      (hne 8 (by decide)) (hne 16 (by decide)) (hne 24 (by decide)), wm]
    rintro rfl
    exact absurd hh (by decide)
  · rfl

def prfCost (n : Nat) : ExecCost :=
  ⟨6 * n, (5 + ORACLE_QUERY_RISCV_CYCLES) * n, n, n⟩

structure PrfLoopPost (entry : Word) (l : Fin 4) (start count : Nat)
    (s t : MachineState) (as : List (BitVec 256)) (cost : ExecCost) : Prop where
  pc : t.pc = entry + 24#64
  regs : RegsPreserved prfLoopClob s t
  cursors : PrfLoopRegs t l (start + count) 0
  count_eq : as.length = count
  answers : PrfAnswers t start as
  frame : MemEqOutside (prfLoopFrame start count) s t
  cost_eq : cost = prfCost count

theorem prf_loop {image : Image} {entry : Word} (hc : CodeAt image entry prfLoopCode)
    (l : Fin 4) (tree : Fin (2 ^ 64)) (seed : BitVec 128) :
    ∀ remaining i, i + (remaining + 1) ≤ 315 → ∀ s : MachineState, s.pc = entry →
      PrfLoopRegs s l i (remaining + 1) → FieldRun.PrfBuf s seed tree →
      SimRun image s (seqM (fun j => hQuery (htCoefQuery l tree j seed)) (remaining + 1) i)
        (6 * (remaining + 1)) (PrfLoopPost entry l i (remaining + 1) s) := by
  intro remaining
  induction remaining with
  | zero =>
    intro i hi s hpc hr hb
    rw [show seqM (fun j => hQuery (htCoefQuery l tree j seed)) (0 + 1) i =
        (fun a => [a]) <$> hQuery (htCoefQuery l tree i seed) by simp [seqM]]
    refine ((prf_turn hc hi s hpc hr hb).map (fun a => [a])).conseq (by decide) ?_
    rintro t as cost ⟨a, ⟨hp, hreg, hcur, ha, hf, rfl⟩, rfl⟩ -
    exact ⟨hp, hreg, hcur, rfl, ha, hf, rfl⟩
  | succ remaining ih =>
    intro i hi s hpc hr hb
    have hturn := prf_turn hc hi s hpc hr hb
    have hloop := SimRun.bind_flat (m₂ := 6 * (remaining + 1))
      (ideal₂ := fun a => (fun as => a :: as) <$>
        seqM (fun j => hQuery (htCoefQuery l tree j seed)) (remaining + 1) (i + 1))
      (Q := PrfLoopPost entry l i (remaining + 1 + 1) s) hturn (by
        rintro t a cost ⟨hp, hreg, hcur, ha, hf, rfl⟩ -
        have htail := ih (i + 1) (by omega) t (by simpa using hp) hcur (prfFrame_buf hf hb)
        refine (htail.map (fun as => a :: as)).conseq le_rfl ?_
        rintro u bs total ⟨as, hu, rfl⟩ -
        refine ⟨hu.pc, hreg.trans hu.regs (fun _ h => h) (fun _ h => h), ?_, ?_, ?_, ?_, ?_⟩
        · rw [show i + (remaining + 1 + 1) = i + 1 + (remaining + 1) by omega]
          exact hu.cursors
        · rw [List.length_cons, hu.count_eq]
        · intro j hj k hk
          cases j with
          | zero =>
            rw [hu.frame]
            · exact ha 0 Nat.zero_lt_one k hk
            · intro r hr
              simp only [prfLoopFrame, List.mem_cons, List.not_mem_nil, or_false] at hr
              rw [bv_ofNat_toNat_of_lt (by simp only [rawBase]; omega)]
              rcases hr with rfl | rfl
              · exact Or.inr (by simp only [rawBase]; omega)
              · exact Or.inl (by simp only; omega)
          | succ j =>
            have hj' : j < as.length := by simpa using hj
            simpa only [List.getD_cons_succ, Nat.add_right_comm i 1 j, Nat.add_assoc]
              using hu.answers j hj' k hk
        · intro a ha'
          exact (hu.frame a (prfFrame_sub (by omega) (by omega) ha')).trans
            (hf a (prfFrame_sub (by omega) (by omega) ha'))
        · rw [hu.cost_eq]
          simp only [prfCost, ExecCost.add, ExecCost.mk.injEq]
          exact ⟨by omega, by ring, by omega, by omega⟩)
    have eq : seqM (fun j => hQuery (htCoefQuery l tree j seed)) (remaining + 1 + 1) i =
        (hQuery (htCoefQuery l tree i seed) >>= fun a => (fun as => a :: as) <$>
          seqM (fun j => hQuery (htCoefQuery l tree j seed)) (remaining + 1) (i + 1)) := by
      rw [seqM]; simp only [map_eq_bind_pure_comp]; rfl
    rw [eq]
    exact hloop.conseq (by omega) (fun _ _ _ h _ => h)

/-- The ideal coefficient query count is the machine count on every layer. -/
theorem prfCalls_eq (l : Fin 4) : prfCalls l = htCalls l := by
  fin_cases l <;> decide

/-- Oracle phase of coefficient generation, with the conversion result named by the ideal program.
The output in memory at this point is the raw answer array. -/
theorem prf_ideal {image : Image} {entry : Word} (hc : CodeAt image entry prfLoopCode)
    (l : Fin 4) (tree : Fin (2 ^ 64)) (seed : BitVec 128)
    (s : MachineState) (hpc : s.pc = entry) (hr : PrfLoopRegs s l 0 (prfCalls l))
    (hb : FieldRun.PrfBuf s seed tree) :
    SimRun image s (htCoefM seed l tree) (6 * prfCalls l) fun t cs cost =>
      ∃ as, PrfLoopPost entry l 0 (prfCalls l) s t as cost ∧
        cs = coefsOf (htCoefs l) (ShrincsGolfCandidate.S2795.joinAns as) := by
  obtain ⟨remaining, hn⟩ : ∃ n, prfCalls l = n + 1 := by
    have h : 0 < prfCalls l := by fin_cases l <;> decide
    exact ⟨prfCalls l - 1, by omega⟩
  have hl := prf_loop hc l tree seed remaining 0 (by
    rw [← hn]
    fin_cases l <;> decide) s hpc (hn ▸ hr) hb
  rw [htCoefM_eq, ← prfCalls_eq, hn]
  simpa only [map_eq_bind_pure_comp, Function.comp_def] using
    hl.map (fun as => coefsOf (htCoefs l) (ShrincsGolfCandidate.S2795.joinAns as))

def prfCode : List (BitVec 32) := prfSetupCode ++ prfLoopCode

theorem prf_run {image : Image} {entry : Word} (hc : CodeAt image entry prfCode)
    (l : Fin 4) (tree : Fin (2 ^ 64)) (seed : BitVec 128)
    (s : MachineState) (hpc : s.pc = entry)
    (hh : s.getReg .x8 = prfHeader l 0) (ht : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hn : s.getReg .x19 = BitVec.ofNat 64 (prfCalls l))
    (hlo : s.getMem 16#64 = seed.extractLsb' 0 64)
    (hhi : s.getMem 24#64 = seed.extractLsb' 64 64) :
    SimRun image s (htCoefM seed l tree) (17 + 6 * prfCalls l) fun t cs cost =>
      t.pc = entry + 92#64 ∧ RegsPreserved (prfSetupClob ++ prfLoopClob) s t ∧
      (∃ as, as.length = prfCalls l ∧ PrfAnswers t 0 as ∧
        cs = coefsOf (htCoefs l) (ShrincsGolfCandidate.S2795.joinAns as)) ∧
      MemEqOutside [(0x1000, 0x1040), (rawBase, rawBase + 32 * prfCalls l)] s t ∧
      cost = (ExecCost.mk 17 17 0 0).add (prfCost (prfCalls l)) := by
  have hs : CodeAt image entry prfSetupCode := by
    have h := CodeAt.sub hc 0 17 (by decide)
    change CodeAt image (entry + 0#64) prfSetupCode at h
    simpa only [BitVec.add_zero] using h
  have hl : CodeAt image (entry + 68#64) prfLoopCode := CodeAt.sub hc 17 6 (by decide)
  obtain ⟨mid, step, pc, reg, r, buf, mem⟩ := prf_setup hs s hpc hh ht hn hlo hhi
  refine (SimRun.steps_then step (prf_ideal hl l tree seed mid pc r buf)).conseq le_rfl ?_
  rintro t cs cost ⟨c, ⟨as, post, hcs⟩, -, rfl⟩ -
  refine ⟨?_, reg.trans post.regs (fun _ h => List.mem_append_left _ h)
    (fun _ h => List.mem_append_right _ h), ⟨as, post.count_eq, post.answers, hcs⟩, ?_, ?_⟩
  · rw [post.pc, BitVec.add_assoc]; rfl
  · intro a ha
    have hb := ha _ (List.mem_cons_self ..)
    have hd := ha _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rw [post.frame, mem]
    · intro r hr
      rcases List.mem_singleton.mp hr with rfl
      simp only at hb ⊢
      omega
    · simp only [prfLoopFrame, List.mem_cons, List.not_mem_nil, or_false, Nat.add_zero, Nat.zero_add, Nat.mul_zero]
      rintro r (rfl | rfl)
      · simp only at hb ⊢
        omega
      · exact hd
  · rw [post.cost_eq]

def prfSetupCodeS : List (BitVec 32) :=
  [0x00001537#32, 0x00040637#32, 0x000104b7#32, 0x04000593#32, 0x01253423#32, 0x01003303#32,
    0x01803383#32, 0x00653823#32, 0x00753c23#32, 0x02053023#32, 0x02053423#32, 0x02053823#32,
    0x02053c23#32, 0x00000293#32]

shrincs_block prfSetupBlockS := symRun {} prfSetupCodeS 0x1000#64 14

theorem prf_setupS {image : Image} {entry : Word} (hc : CodeAt image entry prfSetupCodeS)
    {l : Fin 4} {tree : Fin (2 ^ 64)} {seed : BitVec 128} (s : MachineState) (hpc : s.pc = entry)
    (hh : s.getReg .x8 = prfHeader l 0) (ht : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hn : s.getReg .x19 = BitVec.ofNat 64 (prfCalls l))
    (hlo : s.getMem 16#64 = seed.extractLsb' 0 64)
    (hhi : s.getMem 24#64 = seed.extractLsb' 64 64) :
    ∃ t, Steps image s 14 14 t ∧ t.pc = entry + 56#64 ∧ RegsPreserved prfSetupClob s t ∧
      PrfLoopRegs t l 0 (prfCalls l) ∧ FieldRun.PrfBuf t seed tree ∧
      MemEqOutside [(0x1008, 0x1040)] s t := by
  have h := symRun_reloc prfSetupBlockS rfl hc s hpc (by
    simp only [Result.obligs, prfSetupBlockS.res, Oblig.all])
  let pc := prfSetupBlockS.res.pc.eval s + (entry - 0x1000#64)
  let t := prfSetupBlockS.res.st.toState s pc
  have read (off : Word) (v : E) (hv : readMem {} ⟨none, off⟩ prfSetupBlockS.res.st.mem = some (v, [])) :
      t.getMem off = v.eval s := by
    rw [SymState.toState_getMem]
    exact readMem_sound hv s (by simp)
  refine ⟨t, h, bv_reloc_eq _ _ _ rfl, SymState.regsPreserved rfl s pc,
    ⟨rfl, rfl, rfl, rfl, hh, rfl, hn⟩, ?_, ?_⟩
  · exact ⟨(read _ (.reg .x18) rfl).trans ht, (read _ (.ld (.c 16#64)) rfl).trans hlo,
      (read _ (.ld (.c 24#64)) rfl).trans hhi, read _ (.c 0#64) rfl, read _ (.c 0#64) rfl,
      read _ (.c 0#64) rfl, read _ (.c 0#64) rfl⟩
  · apply SymState.memEqOutside s pc
    intro kv hk a ha
    have bound := ha _ (List.mem_cons_self ..)
    simp only [prfSetupBlockS.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rintro rfl <;> simp only [Addr.eval] at bound <;> exact absurd bound (by decide)

def prfCodeS : List (BitVec 32) := prfSetupCodeS ++ prfLoopCode

theorem prf_runS {image : Image} {entry : Word} (hc : CodeAt image entry prfCodeS)
    (l : Fin 4) (tree : Fin (2 ^ 64)) (seed : BitVec 128)
    (s : MachineState) (hpc : s.pc = entry)
    (hh : s.getReg .x8 = prfHeader l 0) (ht : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hn : s.getReg .x19 = BitVec.ofNat 64 (prfCalls l))
    (hlo : s.getMem 16#64 = seed.extractLsb' 0 64)
    (hhi : s.getMem 24#64 = seed.extractLsb' 64 64) :
    SimRun image s (htCoefM seed l tree) (14 + 6 * prfCalls l) fun t cs cost =>
      t.pc = entry + 80#64 ∧ t.getReg .x12 = BitVec.ofNat 64 (rawBase + 32 * prfCalls l) ∧
      RegsPreserved (prfSetupClob ++ prfLoopClob) s t ∧
      (∃ as, as.length = prfCalls l ∧ PrfAnswers t 0 as ∧
        cs = coefsOf (htCoefs l) (ShrincsGolfCandidate.S2795.joinAns as)) ∧
      MemEqOutside [(0x1000, 0x1040), (rawBase, rawBase + 32 * prfCalls l)] s t ∧
      cost = (ExecCost.mk 14 14 0 0).add (prfCost (prfCalls l)) := by
  have hs : CodeAt image entry prfSetupCodeS := by
    have h := CodeAt.sub hc 0 14 (by decide)
    change CodeAt image (entry + 0#64) prfSetupCodeS at h
    simpa only [BitVec.add_zero] using h
  have hl : CodeAt image (entry + 56#64) prfLoopCode := CodeAt.sub hc 14 6 (by decide)
  obtain ⟨mid, step, pc, reg, r, buf, mem⟩ := prf_setupS hs s hpc hh ht hn hlo hhi
  refine (SimRun.steps_then step (prf_ideal hl l tree seed mid pc r buf)).conseq le_rfl ?_
  rintro t cs cost ⟨c, ⟨as, post, hcs⟩, -, rfl⟩ -
  refine ⟨?_, by simpa only [Nat.zero_add] using post.cursors.dest,
    reg.trans post.regs (fun _ h => List.mem_append_left _ h)
      (fun _ h => List.mem_append_right _ h), ⟨as, post.count_eq, post.answers, hcs⟩, ?_, ?_⟩
  · rw [post.pc, BitVec.add_assoc]; rfl
  · intro a ha
    have hb := ha _ (List.mem_cons_self ..)
    have hd := ha _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rw [post.frame, mem]
    · intro r hr
      rcases List.mem_singleton.mp hr with rfl
      simp only at hb ⊢
      omega
    · simp only [prfLoopFrame, List.mem_cons, List.not_mem_nil, or_false, Nat.add_zero, Nat.zero_add, Nat.mul_zero]
      rintro r (rfl | rfl)
      · simp only at hb ⊢
        omega
      · exact hd
  · rw [post.cost_eq]

def conversionSteps (l : Fin 4) : Nat :=
  10 + 14 * coefficients l + 37 * conversionVisits (coefficients l) (8 * prfCalls l)

def conversionCycles (l : Fin 4) : Nat :=
  10 + 14 * coefficients l + 46 * conversionVisits (coefficients l) (8 * prfCalls l)

theorem conversion_cycles (l : Fin 4) :
    conversionCycles l = (![7982140, 36580444, 7345530, 10174664] : Fin 4 → Nat) l := by
  fin_cases l <;> decide

/-- Convert the scratch output of the PRF into the exact list that the ideal
coefficient computation returns. -/
theorem PrfAnswers.convert_run {image : Image} {entry : Word} {s : MachineState}
    {as : List (BitVec 256)} (l : Fin 4) (hc : CodeAt image entry (conversionCode l))
    (hpc : s.pc = entry) (ha : PrfAnswers s 0 as) (hlen : as.length = prfCalls l) :
    ∃ t, Steps image s (conversionSteps l) (conversionCycles l) t ∧
      t.pc = entry + 244#64 ∧ RegsPreserved conversionClob s t ∧
      CoefficientsAt t 0 (coefsOf (htCoefs l) (ShrincsGolfCandidate.S2795.joinAns as)) ∧
      MemEqOutside [(rawBase, coefBase), (coefBase, coefBase + 24 * coefficients l)] s t := by
  let ws := List.ofFn fun i : Fin (8 * as.length) => conversionWord s i
  have hw : ConversionWords s 0 ws := by
    intro i hi
    have him : i < 8 * as.length := by simpa [ws] using hi
    simp only [Nat.zero_add, ws, List.getD_eq_getElem _ _ hi, List.getElem_ofFn]
  have hwlen : ws.length = 8 * prfCalls l := by simp [ws, hlen]
  obtain ⟨t, st, tp, tr, tc, tf⟩ := conversion_run l hc s hpc ws hwlen hw
  have hnum : wordValue ws = ShrincsGolfCandidate.S2795.joinAns as :=
    ha.conversion_input (hlen ▸ (by fin_cases l <;> decide : prfCalls l ≤ 315))
  have hcoef : coefficients l = htCoefs l := by fin_cases l <;> decide
  rw [hnum, hcoef] at tc
  exact ⟨t, st.of_eq (by simp only [conversionSteps, hwlen]) (by simp only [conversionCycles, hwlen]),
    tp, tr, tc, tf⟩

end ShrincsGolfCandidate.S2769.Machine.TreeField

/-! ### Shared signer conversion entry
From PiHiker's `ConvShare.lean` (2026-12-16: "One coefficient decoder for all four signer layers.
The proof follows TreeLeafFieldDiv.conversion_run and TreeLeafFieldPrf.PrfAnswers.convert_run."),
as carried by Yukon link W2b; appended here unchanged (Yukon X1a). -/

namespace ShrincsGolfCandidate.S2769.Machine.TreeField

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM)
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2769.Scheme (htCoefQuery htCoefM htCoefM_eq)
open ShrincsGolfCandidate.S2769 (wireHtCall htCalls coefsOf htCoefs)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open FieldRun (read_reg wof)

set_option maxRecDepth 8000

set_option maxHeartbeats 1200000

def conversionStepsS (l : Fin 4) : Nat :=
  6 + 14 * coefficients l + 37 * conversionVisits (coefficients l) (8 * prfCalls l)

def conversionCyclesS (l : Fin 4) : Nat :=
  6 + 14 * coefficients l + 46 * conversionVisits (coefficients l) (8 * prfCalls l)

def shortInit : List (BitVec 32) :=
  [0x00040a37#32,0x00060a93#32,0x00044b37#32,0x00200c37#32,0xfffc0c13#32,0x08700c93#32]

shrincs_block fixedInit := symRun {} shortInit 0x1484#64 6

private theorem short_setup {image : Image} (l : Fin 4)
    (hm : CodeAt image 0x1484 shortInit)
    (s : MachineState) (hs : s.pc = 0x1484)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 (rawBase + 32 * prfCalls l))
    (h23 : s.getReg .x23 = BitVec.ofNat 64 (coefficients l)) :
    ∃ t, Steps image s 6 6 t ∧ t.pc = 0x149c ∧
      ConversionRegs t (8 * prfCalls l) 0 (coefficients l) ∧
      RegsPreserved [.x20,.x21,.x22,.x24,.x25] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have b := symRun_sound fixedInit hm s hs trivial
  refine ⟨_,b,rfl,⟨rfl,?_,rfl,h23,rfl,rfl⟩,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  simp only [Result.toState_getReg, fixedInit.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero, h12]
  rw [show 4 * (8 * prfCalls l) = 32 * prfCalls l by omega]

private theorem shortWordLt {s : MachineState} {i : Nat} {ws : List Nat}
    (h : ConversionWords s i ws) : ∀ w ∈ ws, w < 2 ^ 32 := by
  intro w hm
  obtain ⟨j, hj, eq⟩ := List.mem_iff_getElem.mp hm
  rw [← eq, ← List.getD_eq_getElem _ _ hj, ← h j hj]
  exact (s.getWord32 _).isLt

private theorem short_run {image : Image} (l : Fin 4)
    (hm : CodeAt image 0x1484 shortInit) (digits : CodeAt image 0x149c conversionDigitCode)
    (s : MachineState) (hp : s.pc = 0x1484)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 (rawBase + 32 * prfCalls l))
    (h23 : s.getReg .x23 = BitVec.ofNat 64 (coefficients l))
    (ws : List Nat) (hlen : ws.length = 8 * prfCalls l) (hw : ConversionWords s 0 ws) :
    let visits := conversionVisits (coefficients l) ws.length
    ∃ t, Steps image s (6 + 14 * coefficients l + 37 * visits)
        (6 + 14 * coefficients l + 46 * visits) t ∧
      t.pc = 0x1568 ∧ RegsPreserved conversionClob s t ∧
      CoefficientsAt t 0 (ShrincsGolfCandidate.S2769.coefsOf (coefficients l) (wordValue ws)) ∧
      MemEqOutside [(rawBase, coefBase), (coefBase, coefBase + 24 * coefficients l)] s t := by
  intro visits
  obtain ⟨u,su,up,ur,urg,um⟩ := short_setup l hm s hp h12 h23
  have hpos : 0 < coefficients l := by fin_cases l <;> decide
  obtain ⟨n, hn⟩ : ∃ n, coefficients l = n + 1 := ⟨coefficients l - 1, by omega⟩
  have hraw : ws.length ≤ (coefBase - rawBase) / 4 := by rw [hlen]; fin_cases l <;> decide
  have hwidth : 4 * (n + 1) ≤ ws.length := by rw [← hn, hlen]; fin_cases l <;> decide
  have hcoef : coefBase + 24 * (0 + (n + 1)) ≤ workBase := by rw [← hn]; fin_cases l <;> decide
  have uw : ConversionWords u 0 ws := by
    intro j hj
    simpa only [conversionWord, MachineState.getWord32, um] using hw j hj
  rw [← hlen, hn] at ur
  obtain ⟨t, ut, tp, tr, tc, tf⟩ := conversion_digits digits u up ws 0 n hraw hwidth hcoef ur uw
  rw [conversionCoefficients_eq _ _ (shortWordLt uw) hwidth, ← hn] at tc
  refine ⟨t, (su.trans ut).of_eq ?_ ?_, tp,
    urg.trans tr (by intro r; cases r <;> decide) (by intro r; cases r <;> decide), tc, ?_⟩
  · rw [← hn]; unfold visits; omega
  · rw [← hn]; unfold visits; omega
  · intro a ha
    rw [tf, um]
    simpa only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, ← hn] using ha

theorem PrfAnswers.convert_shared {image : Image} {s : MachineState}
    {as : List (BitVec 256)} (l : Fin 4)
    (hm : CodeAt image 0x1484 shortInit) (digits : CodeAt image 0x149c conversionDigitCode)
    (hpc : s.pc = 0x1484)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 (rawBase + 32 * prfCalls l))
    (h23 : s.getReg .x23 = BitVec.ofNat 64 (coefficients l))
    (ha : PrfAnswers s 0 as) (hlen : as.length = prfCalls l) :
    ∃ t, Steps image s (conversionStepsS l) (conversionCyclesS l) t ∧
      t.pc = 0x1568 ∧ RegsPreserved conversionClob s t ∧
      CoefficientsAt t 0 (coefsOf (htCoefs l) (ShrincsGolfCandidate.S2795.joinAns as)) ∧
      MemEqOutside [(rawBase, coefBase), (coefBase, coefBase + 24 * coefficients l)] s t := by
  let ws := List.ofFn fun i : Fin (8 * as.length) => conversionWord s i
  have hw : ConversionWords s 0 ws := by
    intro i hi
    have him : i < 8 * as.length := by simpa [ws] using hi
    simp only [Nat.zero_add, ws, List.getD_eq_getElem _ _ hi, List.getElem_ofFn]
  have hwlen : ws.length = 8 * prfCalls l := by simp [ws, hlen]
  obtain ⟨t, st, tp, tr, tc, tf⟩ := short_run l hm digits s hpc h12 h23 ws hwlen hw
  have hnum : wordValue ws = ShrincsGolfCandidate.S2795.joinAns as :=
    ha.conversion_input (hlen ▸ (by fin_cases l <;> decide : prfCalls l ≤ 315))
  have hcoef : coefficients l = htCoefs l := by fin_cases l <;> decide
  rw [hnum, hcoef] at tc
  exact ⟨t, st.of_eq (by simp only [conversionStepsS, hwlen]) (by simp only [conversionCyclesS, hwlen]),
    tp, tr, tc, tf⟩

end ShrincsGolfCandidate.S2769.Machine.TreeField
