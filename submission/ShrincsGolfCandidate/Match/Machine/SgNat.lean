import ShrincsGolfCandidate.Match.Machine.HybridSafe
import ShrincsGolfCandidate.Match.Machine.SrAll
import ShrincsGolfCandidate.Match.Machine.FoldRun
import ShrincsGolfCandidate.Match.Machine.TreeLeafFieldPoly
import ShrincsGolfCandidate.Match.Machine.WotsDp
import ShrincsGolfCandidate.S2795.Machine.LeafMathSpecs

/-!
# Native Hot Routine Instantiations on `emuSignImage` (`SgNat.lean`)

Zero-callback native proofs on `emuSignImage`:
- `srAt_emu` & `ms_spec_emu`: `MsSpec3 emuSignImage NAT_PC_ms_search`
- `foldAt_emu`, `runFoldLow_emu`, `runFoldHigh_emu`, `foldOk_emu`
- `polyAt_emu`: `NAT_CODE_poly_at` calling `NAT_PC_mulmod`
- `unrankWots_emu`: `NAT_CODE_unrank_wots` calling `NAT_PC_divmod_128_64` & `NAT_PC_unrank_half`
- `PC_NAT`, `MsUSpecNat`, `MsUFSpecNat`
-/

namespace ShrincsGolfCandidate.S2769.Machine.SgNat

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.WotsCode
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2769.Fold (foldA foldM FoldOK)
open ShrincsGolfCandidate.S2769.Scheme.Fold (foldChainM foldIx wireFold pairOf)
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.LeafMathSpecs
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe
open ShrincsGolfCandidate.S2769.Machine.Sr ShrincsGolfCandidate.S2769.Machine.Sr.TopE

set_option maxRecDepth 16000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

/-! ### 1. Native `ms_search` on `emuSignImage` -/

theorem srAt_emu : SrAt emuSignImage NAT_PC_ms_search :=
  ⟨codeAt_NAT_ms_go, SearchAt.of_full codeAt_NAT_ms_search,
   codeAt_NAT_ms_base, codeAt_NAT_ms_kids, codeAt_NAT_ms_hjoin, codeAt_NAT_ms_htip,
   codeAt_NAT_ms_append, codeAt_NAT_ms_link, codeAt_NAT_ms_mark, codeAt_NAT_ms_twins,
   codeAt_NAT_ms_pair, codeAt_NAT_ms_next_pair, codeAt_NAT_ms_read,
   codeAt_NAT_hout_nodem, codeAt_NAT_hash_merge_m⟩

theorem ms_spec_emu : MsSpec3 emuSignImage NAT_PC_ms_search :=
  ms_core srAt_emu codeAt_NAT_ms_search (batch_all srAt_emu (by decide)) pos40

/-! ### 2. Native `run_fold_loop` (`CODE_run_fold.drop 52`) and `fold_ok` on `emuSignImage` -/

section RunFoldLoopNat

theorem foNat_sg (l : Nat) (hl : l < 4) : (htL l = 21 ∧ foldA l = 18 ∧ foldM l = 9 ∧ htW l = 54 ∧ l % 2 = 0) ∨ (htL l = 22 ∧ foldA l = 19 ∧ foldM l = 10 ∧ htW l = 43 ∧ l % 2 = 1) := by
  interval_cases l <;> decide

def PB_sg (s : MachineState) (tree : Nat) (es : List Node) (p : Nat) : Prop :=
  s.getMem (BitVec.ofNat 64 (pairA p)) = BitVec.ofNat 64 ((nodeHiBit (pairOf es p).1 + 2 * nodeHiBit (pairOf es p).2) * 2 ^ 41) ∧
  s.getMem (BitVec.ofNat 64 (pairA p + 16)) = BitVec.ofNat 64 tree ∧
  s.getMem (BitVec.ofNat 64 (pairA p + 40)) = nodeLo0 (pairOf es p).1 ∧ s.getMem (BitVec.ofNat 64 (pairA p + 48)) = nodeLo1 (pairOf es p).1 ∧
  s.getMem (BitVec.ofNat 64 (pairA p + 56)) = nodeLo0 (pairOf es p).2 ∧ s.getMem (BitVec.ofNat 64 (pairA p + 64)) = nodeLo1 (pairOf es p).2

theorem PB_sg.frame {s t : MachineState} {tree : Nat} {es : List Node} {p : Nat} (h : PB_sg s tree es p)
    (hm : ∀ d, d = 0 ∨ d = 16 ∨ d = 40 ∨ d = 48 ∨ d = 56 ∨ d = 64 → t.getMem (BitVec.ofNat 64 (pairA p + d)) = s.getMem (BitVec.ofNat 64 (pairA p + d))) : PB_sg t tree es p := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  exact ⟨(hm 0 (by omega)).trans h0, (hm 16 (by omega)).trans h1, (hm 40 (by omega)).trans h2, (hm 48 (by omega)).trans h3, (hm 56 (by omega)).trans h4, (hm 64 (by omega)).trans h5⟩

structure LoopStNat (s : MachineState) (l tree lf c st n : Nat) (x : Node) (es : List Node) : Prop where
  h5 : s.getReg .x5 = 0#64
  h7 : s.getReg .x7 = 1#64 <<< 33
  h10 : 0 < n → s.getReg .x10 = BitVec.ofNat 64 (pairA (foldIx l c st) + 8)
  h11 : s.getReg .x11 = 64#64
  h12 : s.getReg .x12 = ADDR_HOUT
  h13 : s.getReg .x13 = packHdr0 0 KIND_F_HT l lf c st 0
  h14 : s.getReg .x14 = 135#64
  h15 : s.getReg .x15 = BitVec.ofNat 64 (72 * foldM l)
  h16 : s.getReg .x16 = BitVec.ofNat 64 n
  h17 : s.getReg .x17 = 13832#64
  node : NodeRegs s .x28 .x29 .x30 x
  blk : ∀ p < foldM l, PB_sg s tree es p

private def rfPreN : List (BitVec 32) := NAT_CODE_run_fold_loop.take 7
private def rfPostN : List (BitVec 32) := NAT_CODE_run_fold_loop.drop 8 |>.take 12
private def rfAddN : List (BitVec 32) := NAT_CODE_run_fold_loop.drop 20 |>.take 1
private def rfEndN : List (BitVec 32) := NAT_CODE_run_fold_loop.drop 21 |>.take 2
private def rfJmpN : List (BitVec 32) := NAT_CODE_run_fold_loop.drop 23 |>.take 1
private def rfFinN : List (BitVec 32) := CODE_run_chain.drop 41 |>.take 3

shrincs_block rfPreNS := symRun {} rfPreN 0x1000#64 10
shrincs_block rfPostNS := symRun {} rfPostN 0x1000#64 16
shrincs_block rfAddNS := symRun {} rfAddN 0x1000#64 4
shrincs_block rfEndNS := symRun {} rfEndN 0x1000#64 4
shrincs_block rfJmpNS := symRun {} rfJmpN (NAT_PC_run_fold_loop + BitVec.ofNat 64 (4 * 23)) 4
shrincs_block rfFinNS := symRun {} rfFinN 0x1000#64 6

private def lpClobN : List Reg := [.x6, .x10, .x13, .x16, .x28, .x29, .x30, .x31]
private abbrev foldRngN : List (Nat × Nat) := [(0x1000, 0x1060), (0x3600, 0x38d0)]

private theorem fold_node_n (ans : BitVec 256) :
    nodeLo0 (chainNodeOf ans) = ans.extractLsb' 0 64 ∧
    nodeLo1 (chainNodeOf ans) = (((ans.extractLsb' 64 64) <<< 7) >>> 7) ||| (rv64_remu (ans.extractLsb' 128 64) 135#64 <<< 57) ∧
    BitVec.ofNat 64 (nodeHiBit (chainNodeOf ans)) = rv64_remu (ans.extractLsb' 128 64) 135#64 >>> 7 :=
  node_c1_parts ans HI_A (by decide) (by decide)

private theorem fold_bits_n (a b c : Nat) (ha : a < 2) (hb : b < 2) (hc : c < 2) :
    (BitVec.ofNat 64 ((b + 2 * c) * 2 ^ 41) ||| (BitVec.ofNat 64 a <<< 40) : Word) = BitVec.ofNat 64 (a + 2 * b + 4 * c) <<< 40 := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> decide

private theorem fold_hdr_n (K l lf c st : Nat) (x y z : Node) :
    ((BitVec.ofNat 64 ((nodeHiBit y + 2 * nodeHiBit z) * 2 ^ 41) ||| (BitVec.ofNat 64 (nodeHiBit x) <<< 40)) ||| packHdr0 0 K l lf c st 0 : Word) = packHdr0 0 K l lf c st (hiMaskOf [x, y, z]) := by
  have hm : hiMaskOf [x, y, z] = nodeHiBit x + 2 * nodeHiBit y + 4 * nodeHiBit z := by simp [hiMaskOf]; ring
  have hx := nodeHiBit_lt2 x
  have hy := nodeHiBit_lt2 y
  have hz := nodeHiBit_lt2 z
  rw [hm, fold_bits_n _ _ _ hx hy hz, BitVec.or_comm]
  exact packHdr0_or_hiMask K l lf c st _ (by omega)

private theorem ix_next_n {l c st : Nat} (hl : l < 4) (hcA : foldA l ≤ c) (hcL : c < htL l) (h : st + 1 ≤ htW l - 2) :
    (foldIx l c st = 0 → foldIx l c (st + 1) = foldM l - 1) ∧ (foldIx l c st ≠ 0 → foldIx l c (st + 1) = foldIx l c st - 1) := by
  unfold foldIx
  rcases foNat_sg l hl with ⟨hL, hA, h1, h2, -⟩ | ⟨hL, hA, h1, h2, -⟩ <;> (rw [hL] at hcL; rw [hA] at hcA ⊢; rw [h2] at h ⊢; rw [h1]; interval_cases c <;> omega)

private theorem fold_post_nat (l tree lf c st n : Nat) (es : List Node) (ans : BitVec 256) (hl : l < 4) (hcA : foldA l ≤ c) (hcL : c < htL l) (hst : st + (n + 1) ≤ htW l - 1)
    (s : MachineState) (hpc : s.pc = NAT_PC_run_fold_loop + BitVec.ofNat 64 (4 * 8)) (h5 : s.getReg .x5 = 0#64) (h7 : s.getReg .x7 = 1#64 <<< 33) (h10 : s.getReg .x10 = BitVec.ofNat 64 (pairA (foldIx l c st) + 8))
    (h11 : s.getReg .x11 = 64#64) (h12 : s.getReg .x12 = ADDR_HOUT) (h13 : s.getReg .x13 = packHdr0 0 KIND_F_HT l lf c st 0) (h14 : s.getReg .x14 = 135#64)
    (h15 : s.getReg .x15 = BitVec.ofNat 64 (72 * foldM l)) (h16 : s.getReg .x16 = BitVec.ofNat 64 (n + 1)) (h17 : s.getReg .x17 = 13832#64)
    (hw0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64) (hw1 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64) (hw2 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64)
    (hblk : ∀ p < foldM l, PB_sg s tree es p) :
    ∃ t k cy, k ≤ 15 ∧ cy ≤ 18 ∧ SafeSteps emuSignImage s k cy t ∧ LoopStNat t l tree lf c (st + 1) n (chainNodeOf ans) es ∧ t.pc = NAT_PC_run_fold_loop + BitVec.ofNat 64 (4 * if n = 0 then 23 else 0) ∧
      RegsPreserved lpClobN s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hN := foNat_sg l hl
  have hp8 : foldIx l c st < foldM l := Nat.mod_lt _ (by omega)
  have hst1 := symRun_safe_reloc rfPostNS (by rfl) (show CodeAt emuSignImage _ rfPostN by
    have h := CodeAt.sub codeAt_NAT_run_fold_loop 8 12 (by decide)
    simpa [rfPostN, List.drop_drop] using h) s hpc (by
    simp only [Result.obligsSafe, rfPostNS.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h12, ADDR_HOUT]; decide)
  set u := rfPostNS.res.st.toState s (rfPostNS.res.pc.eval s + ((NAT_PC_run_fold_loop + BitVec.ofNat 64 (4 * 8)) - 0x1000#64)) with hu
  have hur : RegsPreserved [.x6, .x13, .x16, .x28, .x29, .x30] s u := SymState.regsPreserved rfl s _
  have hum : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have u13 : u.getReg .x13 = packHdr0 0 KIND_F_HT l lf c (st + 1) 0 := by
    simp only [hu, SymState.toState_getReg, rfPostNS.res, RegFile.get, E.eval, BinOp.eval, h13, h7]
    exact packHdr0_add_step KIND_F_HT l lf c st (by omega)
  have u16 : u.getReg .x16 = BitVec.ofNat 64 n := by
    simp only [hu, SymState.toState_getReg, rfPostNS.res, RegFile.get, E.eval, BinOp.eval, h16]
    exact bv_add_neg_one (by omega)
  have unode : NodeRegs u .x28 .x29 .x30 (chainNodeOf ans) := by
    obtain ⟨e0, e1, e2⟩ := fold_node_n ans
    refine ⟨?_, ?_, ?_⟩ <;> simp only [hu, SymState.toState_getReg, rfPostNS.res, RegFile.get, E.eval, BinOp.eval, h12, h14, hw0, hw1, hw2]
    · exact e0.symm
    · exact e1.symm
    · exact e2.symm
  have hmid : ∃ v k, k ≤ 1 ∧ SafeSteps emuSignImage u k k v ∧ v.pc = NAT_PC_run_fold_loop + BitVec.ofNat 64 (4 * 21) ∧ RegsPreserved [.x10] u v ∧ (∀ a, v.getMem a = u.getMem a) ∧
      v.getReg .x10 = BitVec.ofNat 64 (pairA (if foldIx l c st = 0 then foldM l else foldIx l c st) + 8) := by
    by_cases h0 : foldIx l c st = 0
    · have hupc : u.pc = NAT_PC_run_fold_loop + BitVec.ofNat 64 (4 * 20) := by
        simp only [hu, SymState.toState_pc, rfPostNS.res, E.eval, h10, h17, h0, CmpOp.eval]; exact bv_reloc_off NAT_PC_run_fold_loop _ _ _ rfl
      have hst2 := symRun_safe_reloc rfAddNS (by rfl) (show CodeAt emuSignImage _ rfAddN by
        have h := CodeAt.sub codeAt_NAT_run_fold_loop 20 1 (by decide)
        simpa [rfAddN, List.drop_drop] using h) u hupc (by simp [Result.obligsSafe, rfAddNS.res, Oblig.allSafe])
      refine ⟨_, 1, le_rfl, hst2, ?_, SymState.regsPreserved rfl u _, SymState.memEq_of_nil rfl u _, ?_⟩
      · simp only [SymState.toState_pc, rfAddNS.res, E.eval]; exact bv_reloc_off NAT_PC_run_fold_loop _ _ _ rfl
      · simp only [SymState.toState_getReg, rfAddNS.res, RegFile.get, E.eval, BinOp.eval, hur .x10 (by decide), hur .x15 (by decide), h10, h15, h0, if_true, ← BitVec.ofNat_add, pairA]
        congr 1; ring
    · refine ⟨u, 0, by omega, SafeSteps.refl u, ?_, RegsPreserved.refl _ _, fun _ => rfl, ?_⟩
      · have hne : BitVec.ofNat 64 (pairA (foldIx l c st) + 8) ≠ 13832#64 := by
          intro h; have := congrArg BitVec.toNat h
          rw [bv_ofNat_toNat_of_lt (by unfold pairA; omega)] at this; simp only [pairA] at this
          have e : (13832#64).toNat = 13832 := rfl
          omega
        simp only [hu, SymState.toState_pc, rfPostNS.res, E.eval, h10, h17, CmpOp.eval, bne_iff_ne, if_pos hne]; exact bv_reloc_off NAT_PC_run_fold_loop _ _ _ rfl
      · rw [hur .x10 (by decide), h10, if_neg h0]
  obtain ⟨v, k, hk, hstv, hvpc, hvr, hvm, v10⟩ := hmid
  have hst3 := symRun_safe_reloc rfEndNS (by rfl) (show CodeAt emuSignImage _ rfEndN by
    have h := CodeAt.sub codeAt_NAT_run_fold_loop 21 2 (by decide)
    simpa [rfEndN, List.drop_drop] using h) v hvpc (by simp [Result.obligsSafe, rfEndNS.res, Oblig.allSafe])
  set t := rfEndNS.res.st.toState v (rfEndNS.res.pc.eval v + ((NAT_PC_run_fold_loop + BitVec.ofNat 64 (4 * 21)) - 0x1000#64)) with ht
  have htr : RegsPreserved [.x10] v t := SymState.regsPreserved rfl v _
  have htm : ∀ a, t.getMem a = v.getMem a := SymState.memEq_of_nil rfl v _
  have hut : RegsPreserved [.x10] u t := hvr.trans htr (fun _ h => h) (fun _ h => h)
  have hall : RegsPreserved lpClobN s t := hur.trans hut (by decide) (by decide)
  have hmem : ∀ a, t.getMem a = s.getMem a := fun a => by rw [htm, hvm, hum]
  refine ⟨t, 12 + k + 2, 15 + k + 2, by omega, by omega, (hst1.trans hstv).trans hst3, ⟨?_, ?_, fun hn => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, hall, hmem⟩
  · rw [hall .x5 (by decide), h5]
  · rw [hall .x7 (by decide), h7]
  · simp only [ht, SymState.toState_getReg, rfEndNS.res, RegFile.get, E.eval, BinOp.eval, v10]
    have hx := ix_next_n hl hcA hcL (show st + 1 ≤ htW l - 2 by omega)
    have e : ∀ q q' : Nat, q < 11 → q' + 1 = q → (BitVec.ofNat 64 (pairA q + 8) + 18446744073709551544#64 : Word) = BitVec.ofNat 64 (pairA q' + 8) := by
      intro q q' hq hq'; subst hq'
      have : q' < 10 := by omega
      interval_cases q' <;> decide
    by_cases h0 : foldIx l c st = 0
    · rw [if_pos h0, hx.1 h0]; exact e _ _ (by omega) (by omega)
    · rw [if_neg h0, hx.2 h0]; exact e _ _ (by omega) (by omega)
  · rw [hall .x11 (by decide), h11]
  · rw [hall .x12 (by decide), h12]
  · rw [hut .x13 (by decide), u13]
  · rw [hall .x14 (by decide), h14]
  · rw [hall .x15 (by decide), h15]
  · rw [hut .x16 (by decide), u16]
  · rw [hall .x17 (by decide), h17]
  · exact ⟨by rw [hut .x28 (by decide)]; exact unode.1, by rw [hut .x29 (by decide)]; exact unode.2.1, by rw [hut .x30 (by decide)]; exact unode.2.2⟩
  · exact fun p hp => (hblk p hp).frame fun d _ => hmem _
  · simp only [ht, SymState.toState_pc, rfEndNS.res, E.eval, hvr .x16 (by decide), u16, CmpOp.eval]
    by_cases h0 : n = 0
    · subst h0; exact bv_reloc_off NAT_PC_run_fold_loop _ _ _ rfl
    · have hne : BitVec.ofNat 64 n ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact h0 this
      simp only [bne_iff_ne, if_pos hne, if_neg h0]; exact bv_reloc_off NAT_PC_run_fold_loop _ _ _ rfl

private theorem fold_step_nat (l tree lf c st n : Nat) (x : Node) (es : List Node) (hl : l < 4) (hcA : foldA l ≤ c) (hcL : c < htL l) (hst : st + (n + 1) ≤ htW l - 1)
    (s : MachineState) (hpc : s.pc = NAT_PC_run_fold_loop + BitVec.ofNat 64 (4 * 0)) (h : LoopStNat s l tree lf c st (n + 1) x es) :
    SafeSimRun emuSignImage s (hQuery (wireFold l tree lf c st x (pairOf es (foldIx l c st)))) 23 fun t ans k =>
      LoopStNat t l tree lf c (st + 1) n (chainNodeOf ans) es ∧ t.pc = NAT_PC_run_fold_loop + BitVec.ofNat 64 (4 * if n = 0 then 23 else 0) ∧ RegsPreserved lpClobN s t ∧ MemEqOutside foldRngN s t ∧ Cost k 25 1 := by
  have hN := foNat_sg l hl
  have hp8 : foldIx l c st < foldM l := Nat.mod_lt _ (by omega)
  have h10 := h.h10 (by omega)
  have hB := h.blk _ hp8
  generalize hP : pairOf es (foldIx l c st) = P at *
  have hp : foldIx l c st < 10 := by omega
  have hst1 := symRun_safe_reloc rfPreNS (by rfl) (show CodeAt emuSignImage _ rfPreN by
    have hc := CodeAt.sub codeAt_NAT_run_fold_loop 0 7 (by decide)
    simpa [rfPreN] using hc) s hpc (by
    simp only [Result.obligsSafe, rfPreNS.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h10, pairA]
    generalize foldIx l c st = p at hp
    clear * - hp
    interval_cases p <;> decide)
  set u := rfPreNS.res.st.toState s (rfPreNS.res.pc.eval s + ((NAT_PC_run_fold_loop + BitVec.ofNat 64 (4 * 0)) - 0x1000#64)) with hu
  have hupc : u.pc = NAT_PC_run_fold_loop + BitVec.ofNat 64 (4 * 7) := by
    simp only [hu, SymState.toState_pc, rfPreNS.res, E.eval]; exact bv_reloc_off NAT_PC_run_fold_loop _ _ _ rfl
  have hur : RegsPreserved [.x6, .x31] s u := SymState.regsPreserved rfl s _
  have hne : ∀ a : Nat, a < 2 ^ 64 → a ≠ pairA (foldIx l c st) + 8 → a ≠ pairA (foldIx l c st) + 24 → a ≠ pairA (foldIx l c st) + 32 → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := by
    intro a ha e1 e2 e3
    rw [hu, SymState.toState_getMem]
    refine memEval_eq_of_ne s _ _ fun kv hkv => ?_
    simp only [rfPreNS.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;>
      (intro heq; have := congrArg BitVec.toNat heq
       simp only [Addr.eval, E.eval, h10, BitVec.toNat_add, BitVec.toNat_ofNat, pairA] at this e1 e2 e3; omega)
  have hmo : MemEqOutside foldRngN s u := fun a ha => by
    have h1 := ha (0x3600, 0x38d0) (by simp)
    have := hne a.toNat a.isLt (by simp only [pairA]; omega) (by simp only [pairA]; omega) (by simp only [pairA]; omega)
    simpa using this
  have hf : fetch emuSignImage u = some (.base .ECALL) := by rw [CodeAt.fetch_at codeAt_NAT_run_fold_loop 7 0x00000073#32 rfl u hupc, decode_ecall]
  have u10 : u.getReg .x10 = BitVec.ofNat 64 (pairA (foldIx l c st) + 8) := by rw [hur .x10 (by decide), h10]
  have u11 : u.getReg .x11 = 64#64 := by rw [hur .x11 (by decide), h.h11]
  have u12 : u.getReg .x12 = ADDR_HOUT := by rw [hur .x12 (by decide), h.h12]
  have eN : (BitVec.ofNat 64 (pairA (foldIx l c st) + 8)).toNat = pairA (foldIx l c st) + 8 := bv_ofNat_toNat_of_lt (by simp only [pairA]; omega)
  have hv : hashArgumentsValid u = true :=
    hashArgumentsValid_of u _ ADDR_HOUT 1 u10 u11 u12 le_rfl (by rw [eN]; simp only [pairA]; omega) (by rw [eN]; simp only [pairA, MEMORY_BYTES]; omega) (by decide) (by decide)
  have hq : hashInput u = wireFold l tree lf c st x P := by
    unfold wireFold wireCircuit
    apply hashInput_eq_mkQuery u _ 1 le_rfl _ u10 u11 (by rw [eN]; simp only [pairA]; omega) (by rw [eN]; simp only [pairA]; omega)
    have hk : ∀ a, a < 2 ^ 63 → a ≠ pairA (foldIx l c st) + 8 → a ≠ pairA (foldIx l c st) + 24 → a ≠ pairA (foldIx l c st) + 32 → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha => hne a (by omega)
    obtain ⟨b0, b1, b2, b3, b4, b5⟩ := hB
    rw [hP] at b0 b2 b3 b4 b5
    intro j hj
    rw [← BitVec.ofNat_add]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [if_pos rfl, ← fold_hdr_n]
      rw [← b0, ← h.node.2.2, ← h.h13]
      have e8 : s.getReg .x10 + 18446744073709551608#64 = BitVec.ofNat 64 (pairA (foldIx l c st)) := by
        rw [h10]; generalize foldIx l c st = p at hp; clear * - hp; interval_cases p <;> decide
      simp only [hu, SymState.toState_getMem, rfPreNS.res, memEval, Addr.eval, E.eval, BinOp.eval, e8, h10]
      simp only [pairA]
      generalize foldIx l c st = p at hp
      clear * - hp
      interval_cases p <;> simp
    · exact (hk (pairA (foldIx l c st) + 16) (by simp only [pairA]; omega) (by omega) (by omega) (by omega)).trans b1
    · simp only [hu, SymState.toState_getMem, rfPreNS.res, memEval, Addr.eval, E.eval, BinOp.eval, h10, h.node.1, h.node.2.1]
      simp only [pairA]
      generalize foldIx l c st = p at hp
      clear * - hp
      interval_cases p <;> simp [nodesPayloadWord]
    · simp only [hu, SymState.toState_getMem, rfPreNS.res, memEval, Addr.eval, E.eval, BinOp.eval, h10, h.node.1, h.node.2.1]
      simp only [pairA]
      generalize foldIx l c st = p at hp
      clear * - hp
      interval_cases p <;> simp [nodesPayloadWord]
    · exact (hk (pairA (foldIx l c st) + 40) (by simp only [pairA]; omega) (by omega) (by omega) (by omega)).trans b2
    · exact (hk (pairA (foldIx l c st) + 48) (by simp only [pairA]; omega) (by omega) (by omega) (by omega)).trans b3
    · exact (hk (pairA (foldIx l c st) + 56) (by simp only [pairA]; omega) (by omega) (by omega) (by omega)).trans b4
    · exact (hk (pairA (foldIx l c st) + 64) (by simp only [pairA]; omega) (by omega) (by omega) (by omega)).trans b5
  have hhash := SafeSimRun.of_hash hf (by rw [hur .x5 (by decide), h.h5]) hv
    ⟨Or.inl (by rw [u10, u11, eN]; simp only [pairA, VM_LO, BitVec.toNat_ofNat]; omega), Or.inl (by rw [u12]; decide)⟩ hq
  refine ((SafeSimRun.steps_then hst1 hhash).then_steps_var (M := 15) ?_).conseq (by decide) fun t a k hp _ => hp
  rintro _ ans k ⟨k', ⟨rfl, rfl⟩, _, rfl⟩ _
  have hw := writeHash_getMem_words u ans
  rw [u12] at hw
  have hwo : ∀ a : Word, a.toNat < 0x1040 ∨ 0x1060 ≤ a.toNat → (writeHash u ans).getMem a = u.getMem a := fun a ha => by
    apply writeHash_getMem_ne u ans a <;> (rw [u12]; rintro rfl; revert ha; decide)
  obtain ⟨t, k, cy, hk, hcy, hst2, hL, hpt, hrt, hmt⟩ := fold_post_nat l tree lf c st n es ans hl hcA hcL hst (writeHash u ans) (by rw [writeHash_pc, hupc, BitVec.add_assoc]; rfl)
    (by rw [writeHash_getReg, hur .x5 (by decide), h.h5]) (by rw [writeHash_getReg, hur .x7 (by decide), h.h7]) (by rw [writeHash_getReg, u10]) (by rw [writeHash_getReg, u11])
    (by rw [writeHash_getReg, u12]) (by rw [writeHash_getReg, hur .x13 (by decide), h.h13]) (by rw [writeHash_getReg, hur .x14 (by decide), h.h14])
    (by rw [writeHash_getReg, hur .x15 (by decide), h.h15]) (by rw [writeHash_getReg, hur .x16 (by decide), h.h16]) (by rw [writeHash_getReg, hur .x17 (by decide), h.h17])
    hw.1 hw.2.1 hw.2.2.1
    (fun q hq => (h.blk q hq).frame fun d hd => by
      have e : (BitVec.ofNat 64 (pairA q + d)).toNat = pairA q + d := bv_ofNat_toNat_of_lt (by simp only [pairA]; omega)
      rw [hwo _ (by rw [e]; simp only [pairA]; omega)]
      exact hne _ (by simp only [pairA]; omega) (by simp only [pairA]; omega) (by simp only [pairA]; omega) (by simp only [pairA]; omega))
  refine ⟨k, cy, t, hk, hst2, hL, hpt, ?_, fun a ha => ?_, ?_⟩
  · exact hur.trans ((writeHash_regsPreserved lpClobN u ans).trans hrt (fun _ h => h) (fun _ h => h)) (by decide) (fun _ h => h)
  · have h1 := ha (0x1000, 0x1060) (by simp)
    rw [hmt, hwo a (by omega), hmo a ha]
  · simp only [Cost, ExecCost.add, wireFold, wireCircuit, mkQuery_blocks, rfPreNS.res]; omega

private theorem fold_loop_nat (l tree lf c : Nat) (es : List Node) (hl : l < 4) (hcA : foldA l ≤ c) (hcL : c < htL l) :
    ∀ (n st : Nat) (x : Node) (s : MachineState), st + n ≤ htW l - 1 → s.pc = NAT_PC_run_fold_loop + BitVec.ofNat 64 (4 * if n = 0 then 23 else 0) → LoopStNat s l tree lf c st n x es →
      SafeSimRun emuSignImage s (foldChainM l tree lf c es st n x) (23 * n) fun t y k =>
        NodeRegs t .x28 .x29 .x30 y ∧ (∀ p < foldM l, PB_sg t tree es p) ∧ t.pc = NAT_PC_run_fold_loop + BitVec.ofNat 64 (4 * 23) ∧ RegsPreserved lpClobN s t ∧ MemEqOutside foldRngN s t ∧ Cost k (25 * n) n := by
  intro n
  induction n with
  | zero =>
    intro st x s _ hpc h
    refine (SafeSimRun.of_steps_val x (SafeSteps.refl s)).conseq (by omega) ?_
    rintro t y k ⟨rfl, rfl, rfl⟩ _
    exact ⟨h.node, h.blk, hpc, RegsPreserved.refl _ _, MemEqOutside.refl _ _, by simp [Cost]⟩
  | succ n ih =>
    intro st x s hst hpc h
    rw [if_neg (by omega)] at hpc
    refine ((fold_step_nat l tree lf c st n x es hl hcA hcL hst s hpc h).bind fun u ans k hu _ => ih (st + 1) (chainNodeOf ans) u (by omega) hu.2.1 hu.1).conseq (by omega) ?_
    rintro t y k ⟨u, ans, k1, k2, ⟨-, -, hr1, hm1, hk1⟩, -, ⟨hn, hb, hp, hr2, hm2, hk2⟩, -, rfl⟩ _
    refine ⟨hn, hb, hp, hr1.trans hr2 (fun _ h => h) (fun _ h => h), hm1.trans hm2, ?_⟩
    simp only [Cost, ExecCost.add] at *; constructor
    · have := hk1.1; have := hk2.1; rw [Nat.mul_add]; omega
    · omega

theorem runFoldLoop_emu (s : MachineState) (l tree lf c st n : Nat) (x : Node) (es : List Node)
    (hpc : s.pc = NAT_PC_run_fold_loop) (hl : l < 4) (hcA : foldA l ≤ c) (hcL : c < htL l) (hst : st + n ≤ htW l - 1) (hn : 0 < n)
    (hL : LoopStNat s l tree lf c st n x es) :
    SimRun emuSignImage s (foldChainM l tree lf c es st n x) (23 * n + 5) fun t y k =>
      NodeRegs t .x10 .x11 .x12 y ∧ PairBlk t l tree es ∧ Ret s t leafClob [(0x1000, 0x1060), (0x3600, 0x38d0)] ∧ Cost k (25 * n + 5) n := by
  have hrun := fold_loop_nat l tree lf c es hl hcA hcL n st x s hst (by rw [if_neg (by omega)]; simpa using hpc) hL
  refine (hrun.then_steps_var (M := 5) (Q := fun t y k =>
    NodeRegs t .x10 .x11 .x12 y ∧ PairBlk t l tree es ∧ Ret s t leafClob [(0x1000, 0x1060), (0x3600, 0x38d0)] ∧ Cost k (25 * n + 5) n) ?_).toSimRun
  rintro t y k' ⟨tn, tb, tpc, tr, tm, tk⟩ -
  have hstJ : SafeSteps emuSignImage t 1 1 (rfJmpNS.res.toState t) :=
    symRun_safe_sound rfJmpNS (CodeAt.sub codeAt_NAT_run_fold_loop 23 1 (by decide)) t tpc (by simp [Result.obligsSafe, rfJmpNS.res, Oblig.allSafe])
  set j := rfJmpNS.res.toState t with hj
  have hjpc : j.pc = NAT_PC_run_chain + BitVec.ofNat 64 (4 * 41) := by
    simp only [hj, Result.toState_pc, rfJmpNS.res, E.eval]; decide
  have hjr : ∀ r, j.getReg r = t.getReg r := fun r => SymState.regsPreserved (clob := []) rfl t _ r (by simp)
  have hjm : ∀ a, j.getMem a = t.getMem a := SymState.memEq_of_nil rfl t _
  have hst5 := symRun_safe_reloc rfFinNS (by rfl) (show CodeAt emuSignImage _ rfFinN by
    have hc := CodeAt.sub codeAt_NAT_run_chain 41 3 (by decide)
    simpa [rfFinN] using hc) j hjpc (by simp [Result.obligsSafe, rfFinNS.res, Oblig.allSafe])
  set f := rfFinNS.res.st.toState j (rfFinNS.res.pc.eval j + ((NAT_PC_run_chain + BitVec.ofNat 64 (4 * 41)) - 0x1000#64)) with hf
  have hfpc : f.pc = NAT_PC_run_chain + BitVec.ofNat 64 (4 * 44) := by
    simp only [hf, SymState.toState_pc, rfFinNS.res, E.eval]; exact bv_reloc_off NAT_PC_run_chain _ _ _ rfl
  have hfr : RegsPreserved [.x10, .x11, .x12] t f := fun r hr =>
    (SymState.regsPreserved (clob := [.x10, .x11, .x12]) rfl j _ r hr).trans (hjr r)
  have hfm : ∀ a, f.getMem a = t.getMem a := fun a => (SymState.memEq_of_nil rfl j _ a).trans (hjm a)
  have hall : RegsPreserved leafClob s f := tr.trans hfr (by decide) (by decide)
  refine ⟨5, 5, _, le_rfl, (hstJ.trans hst5).trans (SafeSteps.of_ret codeAt_NAT_run_chain 44 rfl f hfpc), ⟨?_, ?_, ?_⟩,
    fun p hp => (tb p hp).frame fun d _ => by rw [MachineState.getMem_setPC, hfm],
    ⟨?_, fun r hr => ?_, fun a ha => ?_⟩, ?_⟩
  · rw [MachineState.getReg_setPC]; simp only [hf, SymState.toState_getReg, rfFinNS.res, RegFile.get, E.eval, hjr]; exact tn.1
  · rw [MachineState.getReg_setPC]; simp only [hf, SymState.toState_getReg, rfFinNS.res, RegFile.get, E.eval, hjr]; exact tn.2.1
  · rw [MachineState.getReg_setPC]; simp only [hf, SymState.toState_getReg, rfFinNS.res, RegFile.get, E.eval, hjr]; exact tn.2.2
  · change f.getReg .x1 &&& ~~~1#64 = _; rw [hall .x1 (by decide)]
  · rw [MachineState.getReg_setPC]; exact hall r hr
  · rw [MachineState.getMem_setPC, hfm, tm a ha]
  · simp only [Cost, ExecCost.add, Nat.zero_add, Nat.add_zero] at tk ⊢; omega


shrincs_block natRfEnt := symRun {} NAT_CODE_run_fold_loop_ent NAT_PC_run_fold_loop_ent 10

theorem runFoldLoopEnt_emu (s : MachineState) (hpc : s.pc = NAT_PC_run_fold_loop_ent)
    (hs1 : s.getReg .x9 = SG_VM_REGS)
    (l tree lf c st n : Nat) (x : Node) (es : List Node)
    (hl : l < 4) (hcA : foldA l ≤ c) (hcL : c < htL l) (hst : st + n ≤ htW l - 1) (hn : 0 < n)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 (pairA (foldIx l c st) + 8))
    (h11 : s.getReg .x11 = 64#64) (h12 : s.getReg .x12 = ADDR_HOUT)
    (h13 : s.getReg .x13 = packHdr0 0 KIND_F_HT l lf c st 0)
    (h14 : s.getReg .x14 = 135#64) (h15 : s.getReg .x15 = BitVec.ofNat 64 (72 * foldM l))
    (h16 : s.getReg .x16 = BitVec.ofNat 64 n) (h17 : s.getReg .x17 = 13832#64)
    (hm28 : s.getMem (SG_VM_REGS + 224#64) = nodeLo0 x)
    (hm29 : s.getMem (SG_VM_REGS + 232#64) = nodeLo1 x)
    (hm30 : s.getMem (SG_VM_REGS + 240#64) = BitVec.ofNat 64 (nodeHiBit x))
    (hblk : ∀ p < foldM l, PB_sg s tree es p) :
    SimRun emuSignImage s (foldChainM l tree lf c es st n x) (23 * n + 10) fun t y k =>
      NodeRegs t .x10 .x11 .x12 y ∧ PairBlk t l tree es ∧ Ret s t leafClob [(0x1000, 0x1060), (0x3600, 0x38d0)] ∧ Cost k (25 * n + 12) n := by
  have st1 := symRun_sound natRfEnt codeAt_NAT_run_fold_loop_ent s hpc (by
    simp only [Result.obligs, natRfEnt.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs1, SG_VM_REGS]; decide)
  set u := natRfEnt.res.toState s with hu
  have ur : RegsPreserved [.x5, .x7, .x28, .x29, .x30] s u := SymState.regsPreserved rfl s _
  have um : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have upc : u.pc = NAT_PC_run_fold_loop := by
    simp only [hu, Result.toState_pc, natRfEnt.res, E.eval]
  have hL : LoopStNat u l tree lf c st n x es := ⟨
    by simp only [hu, Result.toState_getReg, natRfEnt.res, RegFile.get, E.eval, BinOp.eval],
    by simp only [hu, Result.toState_getReg, natRfEnt.res, RegFile.get, E.eval, BinOp.eval, h11]; decide,
    fun _ => (ur .x10 (by decide)).trans h10,
    (ur .x11 (by decide)).trans h11, (ur .x12 (by decide)).trans h12,
    (ur .x13 (by decide)).trans h13, (ur .x14 (by decide)).trans h14,
    (ur .x15 (by decide)).trans h15, (ur .x16 (by decide)).trans h16,
    (ur .x17 (by decide)).trans h17,
    ⟨by simp only [hu, Result.toState_getReg, natRfEnt.res, RegFile.get, E.eval, Addr.eval, hs1]; exact hm28,
     by simp only [hu, Result.toState_getReg, natRfEnt.res, RegFile.get, E.eval, Addr.eval, hs1]; exact hm29,
     by simp only [hu, Result.toState_getReg, natRfEnt.res, RegFile.get, E.eval, Addr.eval, hs1]; exact hm30⟩,
    fun p hp => (hblk p hp).frame fun d _ => um _⟩
  have htail := runFoldLoop_emu u l tree lf c st n x es upc hl hcA hcL hst hn hL
  refine (SimRun.steps_then st1 htail).conseq (by simp only [natRfEnt.res]; omega) ?_
  rintro t y _ ⟨k', ⟨tn, tb, ⟨tpc, tr, tm⟩, tk⟩, -, rfl⟩ -
  refine ⟨tn, tb, ⟨by rw [tpc, ur .x1 (by decide)], ur.trans tr (by decide) (fun _ h => h), fun a ha => (tm a ha).trans (um a)⟩, ?_⟩
  simp only [Cost, ExecCost.add, natRfEnt.res, Nat.zero_add] at tk ⊢; omega

end RunFoldLoopNat

/-! ### 3. Frameless 13w native `poly_at` on `emuSignImage` (zero stack writes!) -/

section PolyAtEmu

private def natPaInitC : List (BitVec 32) := NAT_CODE_poly_at.take 6
private def natPaLoadC : List (BitVec 32) := (NAT_CODE_poly_at.drop 6).take 3
private def natPaStepC : List (BitVec 32) := (NAT_CODE_poly_at.drop 10).take 2

shrincs_block natPaSymA := symRun {} natPaInitC 0x1000#64 8
shrincs_block natPaSymB := symRun {} natPaLoadC 0x1000#64 6
shrincs_block natPaSymC := symRun {} natPaStepC 0x1000#64 6
shrincs_block natPaEpi  := symRun {} ((NAT_CODE_poly_at.drop 12).take 1) (NAT_PC_poly_at + 48#64) 4

private theorem natPaIndA : allPcIndep natPaInitC = true := rfl
private theorem natPaIndB : allPcIndep natPaLoadC = true := rfl
private theorem natPaIndC : allPcIndep natPaStepC = true := rfl

private theorem natPa_step (x acc c i : Nat) (a : Word) (hx : x < 2 ^ 32)
    (ha8 : a.toNat % 8 = 0) (ha1 : 32 ≤ a.toNat) (ha2 : a.toNat + 808 ≤ VM_LO)
    (hi : i < 25) (hacc : acc < P_F) (hcP : c < P_F)
    (s : MachineState) (hpc : s.pc = NAT_PC_poly_at + BitVec.ofNat 64 (4 * 6))
    (h22 : s.getReg .x22 = a + BitVec.ofNat 64 (32 * i)) (h23 : s.getReg .x23 = a)
    (h13 : s.getReg .x13 = BitVec.ofNat 64 x)
    (hA : NatRegs s .x10 .x11 .x12 acc)
    (hn : NodeAt s (a + BitVec.ofNat 64 (32 * i)) (BitVec.ofNat 129 c)) :
    ∃ t, SafeSteps emuSignImage s 56 80 t ∧ t.pc = NAT_PC_poly_at + BitVec.ofNat 64 (4 * if i = 0 then 12 else 6) ∧
      RegsPreserved (.x22 :: callerClob) s t ∧ (∀ m, t.getMem m = s.getMem m) ∧
      (∀ j, i = j + 1 → t.getReg .x22 = a + BitVec.ofNat 64 (32 * j)) ∧
      t.getReg .x13 = BitVec.ofNat 64 x ∧
      NatRegs t .x10 .x11 .x12 ((acc * x + c) % P_F) := by
  have hMB : MEMORY_BYTES = 16777216 := rfl
  have hVL : VM_LO = 0xfd0000 := rfl
  have hA8 : (a + BitVec.ofNat 64 (32 * i)).toNat = a.toNat + 32 * i := FieldRun.add_nat (by omega)
  rw [FieldRun.nodeAt_nat hcP] at hn
  have hB : CodeAt emuSignImage (NAT_PC_poly_at + BitVec.ofNat 64 (4 * 6)) natPaLoadC := by
    have h := CodeAt.sub codeAt_NAT_poly_at 6 3 (by decide)
    rw [show (NAT_CODE_poly_at.drop 6).take 3 = natPaLoadC from rfl] at h; exact h
  have s1 := symRun_safe_reloc natPaSymB natPaIndB hB s hpc (by
    simp only [Result.obligsSafe, natPaSymB.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h22]
    refine ⟨?_, ?_, ?_⟩ <;> (apply safeAccessValid_of_nat; (simp only [BitVec.toNat_add, hA8, BitVec.toNat_ofNat]; omega); (simp only [BitVec.toNat_add, hA8, BitVec.toNat_ofNat]; omega); (left; simp only [BitVec.toNat_add, hA8, BitVec.toNat_ofNat, VM_LO]; omega)))
  have r1 : RegsPreserved [.x14, .x15, .x16] s (natPaSymB.res.st.toState s (natPaSymB.res.pc.eval s + (NAT_PC_poly_at + BitVec.ofNat 64 (4 * 6) - 0x1000#64))) :=
    SymState.regsPreserved rfl s _
  have m1 := SymState.memEq_of_nil (st := natPaSymB.res.st) rfl s (natPaSymB.res.pc.eval s + (NAT_PC_poly_at + BitVec.ofNat 64 (4 * 6) - 0x1000#64))
  have v1 : NatRegs (natPaSymB.res.st.toState s (natPaSymB.res.pc.eval s + (NAT_PC_poly_at + BitVec.ofNat 64 (4 * 6) - 0x1000#64))) .x14 .x15 .x16 c := by
    simp only [NatRegs, SymState.toState_getReg, natPaSymB.res, RegFile.get, E.eval, BinOp.eval, h22, hn.1, hn.2.1, hn.2.2, and_self]
  have p1 : (natPaSymB.res.st.toState s (natPaSymB.res.pc.eval s + (NAT_PC_poly_at + BitVec.ofNat 64 (4 * 6) - 0x1000#64))).pc = NAT_PC_poly_at + BitVec.ofNat 64 (4 * 9) :=
    bv_reloc_off NAT_PC_poly_at _ _ _ (by simp [natPaSymB.res, E.eval])
  generalize natPaSymB.res.st.toState s (natPaSymB.res.pc.eval s + (NAT_PC_poly_at + BitVec.ofNat 64 (4 * 6) - 0x1000#64)) = t1 at *
  have hf : fetch emuSignImage t1 = some (.base (.JAL .x1 0x1fff14#21)) := by
    have h := CodeAt.sub codeAt_NAT_poly_at 9 1 (by decide)
    rw [show (NAT_CODE_poly_at.drop 9).take 1 = [0xf15ff0ef#32] from by decide] at h
    rw [CodeAt.fetch_at h 0 0xf15ff0ef#32 rfl t1 (p1.trans (BitVec.add_zero _).symm)]; rfl
  obtain ⟨t2, s2, p2, r2, m2, v2, -⟩ := FieldRun.mmCall_safe codeAt_NAT_mulmod hf (by rw [p1]; decide)
    (by rw [p1, BitVec.add_assoc]; decide) acc x c hacc hx.le hcP (fun h => absurd h (by omega))
    ⟨(r1 .x10 (by decide)).trans hA.1, (r1 .x11 (by decide)).trans hA.2.1, (r1 .x12 (by decide)).trans hA.2.2⟩
    ((r1 .x13 (by decide)).trans h13) v1
  have hC : CodeAt emuSignImage (NAT_PC_poly_at + BitVec.ofNat 64 (4 * 10)) natPaStepC := by
    have h := CodeAt.sub codeAt_NAT_poly_at 10 2 (by decide)
    rw [show (NAT_CODE_poly_at.drop 10).take 2 = natPaStepC from rfl] at h; exact h
  have s3 := symRun_safe_reloc natPaSymC natPaIndC hC t2 (p2.trans (by rw [p1]; decide)) (by simp [Result.obligsSafe, natPaSymC.res, Oblig.allSafe])
  have e22 : t2.getReg .x22 = a + BitVec.ofNat 64 (32 * i) := ((r2 .x22 (by decide)).trans (r1 .x22 (by decide))).trans h22
  have e23 : t2.getReg .x23 = a := ((r2 .x23 (by decide)).trans (r1 .x23 (by decide))).trans h23
  have eg : (a + BitVec.ofNat 64 (32 * i) + 18446744073709551584#64 : Word).toNat = a.toNat + 32 * i - 32 := by
    rw [BitVec.toNat_add, hA8, show (18446744073709551584#64 : Word).toNat = 2 ^ 64 - 32 from rfl]
    have : a.toNat + 32 * i + (2 ^ 64 - 32) = (a.toNat + 32 * i - 32) + 2 ^ 64 := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  refine ⟨_, ((s1.trans s2).trans s3).of_eq (by simp [natPaSymB.res, natPaSymC.res]) (by simp [natPaSymB.res, natPaSymC.res]), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [SymState.toState_pc, natPaSymC.res, E.eval, BinOp.eval, CmpOp.eval, e22, e23]
    by_cases hi0 : i = 0
    · have hlt : (a + BitVec.ofNat 64 (32 * i) + 18446744073709551584#64).ult a = true := by
        rw [BitVec.ult, decide_eq_true_eq, eg]; omega
      rw [if_pos hi0, hlt]; exact bv_reloc_off NAT_PC_poly_at _ _ _ rfl
    · have hlt : (a + BitVec.ofNat 64 (32 * i) + 18446744073709551584#64).ult a = false := by
        rw [BitVec.ult, decide_eq_false_iff_not, eg]; omega
      rw [if_neg hi0, hlt]; exact bv_reloc_off NAT_PC_poly_at _ _ _ rfl
  · exact (r1.trans r2 (c := callerClob) (by decide) (by decide)).trans (SymState.regsPreserved (clob := [.x22]) rfl t2 _) (by decide) (by decide)
  · intro m
    rw [SymState.memEq_of_nil (st := natPaSymC.res.st) rfl t2 _ m, m2, m1]
  · rintro j rfl
    simp only [SymState.toState_getReg, natPaSymC.res, RegFile.get, E.eval, BinOp.eval, e22]
    apply BitVec.eq_of_toNat_eq
    rw [eg, FieldRun.add_nat (by omega)]; omega
  · exact ((r2 .x13 (by decide)).trans (r1 .x13 (by decide))).trans h13
  · exact v2

private theorem natPa_loop (x : Nat) (a : Word) (cs : List Nat) (hx : x < 2 ^ 32)
    (ha8 : a.toNat % 8 = 0) (ha1 : 32 ≤ a.toNat) (ha2 : a.toNat + 808 ≤ VM_LO)
    (hlen : cs.length ≤ 25) (hlt : ∀ y ∈ cs, y < P_F) :
    ∀ i < cs.length, ∀ s : MachineState, s.pc = NAT_PC_poly_at + BitVec.ofNat 64 (4 * 6) →
      s.getReg .x22 = a + BitVec.ofNat 64 (32 * i) → s.getReg .x23 = a →
      s.getReg .x13 = BitVec.ofNat 64 x → NatRegs s .x10 .x11 .x12 (polyAt x (cs.drop (i + 1))) →
      (∀ j < cs.length, NodeAt s (a + BitVec.ofNat 64 (32 * j)) (BitVec.ofNat 129 (cs.getD j 0))) →
      ∃ t, SafeSteps emuSignImage s (56 * (i + 1)) (80 * (i + 1)) t ∧
        t.pc = NAT_PC_poly_at + BitVec.ofNat 64 (4 * 12) ∧ RegsPreserved (.x22 :: callerClob) s t ∧
        (∀ m, t.getMem m = s.getMem m) ∧ NatRegs t .x10 .x11 .x12 (polyAt x cs) := by
  intro i
  induction i with
  | zero =>
    intro hi s hpc h22 h23 h13 hacc hmem
    obtain ⟨t, st, pt, rt, mt, -, -, vt⟩ := natPa_step x _ _ 0 a hx ha8 ha1 ha2 (by omega) (polyAt_lt x _) (hlt _ (FieldRun.getD_mem hi)) s hpc h22 h23 h13 hacc (hmem _ hi)
    rw [← FieldRun.polyAt_drop x cs 0 hi] at vt
    exact ⟨t, st, pt, rt, mt, vt⟩
  | succ i ih =>
    intro hi s hpc h22 h23 h13 hacc hmem
    obtain ⟨t, st, pt, rt, mt, e22, e13, vt⟩ := natPa_step x _ _ (i + 1) a hx ha8 ha1 ha2 (by omega) (polyAt_lt x _) (hlt _ (FieldRun.getD_mem hi)) s hpc h22 h23 h13 hacc (hmem _ hi)
    rw [← FieldRun.polyAt_drop x cs (i + 1) hi] at vt
    obtain ⟨u, su, pu, ru, mu, vu⟩ := ih (by omega) t pt (e22 i rfl) ((rt .x23 (by decide)).trans h23) e13 vt
      (fun j hj => by have h := hmem j hj; simpa only [NodeAt, mt] using h)
    exact ⟨u, (st.trans su).of_eq (by ring) (by ring), pu, rt.trans ru (fun _ h => h) (fun _ h => h), fun m => (mu m).trans (mt m), vu⟩

theorem polyAt_emu (s : MachineState) (hpc : s.pc = NAT_PC_poly_at)
    (hs0 : s.getReg .x8 = 0xfce000#64) (hs1 : s.getReg .x9 = SG_VM_REGS) (hs4 : s.getReg .x20 = SG_PC_S4_BASE)
    (x : Nat) (a : Word) (cs : List Nat) (hx : x < 2 ^ 32) (ha : CBuf a) (hcs : CoefAt s a cs)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 x) (ha1 : s.getReg .x11 = a) :
    ∃ t k cyc, k ≤ 1420 ∧ cyc ≤ 2020 ∧ Steps emuSignImage s k cyc t ∧
      t.pc = SG_PC_NAT_RET ∧ t.getReg .x8 = 0xfce000#64 ∧ t.getReg .x9 = SG_VM_REGS ∧ t.getReg .x20 = SG_PC_S4_BASE ∧
      NodeRegs t .x10 .x11 .x12 (BitVec.ofNat 129 (polyAt x cs)) ∧
      (∀ w, t.getMem w = s.getMem w) := by
  have hMB : MEMORY_BYTES = 16777216 := rfl
  have hVL : VM_LO = 0xfd0000 := rfl
  have hAA : a.toNat % 8 = 0 ∧ 32 ≤ a.toNat ∧ a.toNat + 808 ≤ VM_LO ∧ a.toNat + 808 ≤ MEMORY_BYTES := by rcases ha with rfl | rfl | rfl <;> decide
  have hpos := hcs.pos
  have hlen := hcs.len
  have hA : CodeAt emuSignImage NAT_PC_poly_at natPaInitC := by
    have h := CodeAt.sub codeAt_NAT_poly_at 0 6 (by decide)
    rw [show (NAT_CODE_poly_at.drop 0).take 6 = natPaInitC from rfl] at h; simpa using h
  have s1 := symRun_safe_reloc natPaSymA natPaIndA hA s hpc (by
    simp only [Result.obligsSafe, natPaSymA.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, ha1]; apply safeAccessValid_of_nat; (simp only [FieldRun.wadd, FieldRun.wof]; omega); (simp only [FieldRun.wadd, FieldRun.wof]; omega); (left; simp only [FieldRun.wadd, FieldRun.wof, VM_LO]; omega))
  set u := natPaSymA.res.st.toState s (natPaSymA.res.pc.eval s + (NAT_PC_poly_at - 0x1000#64)) with hu
  have r1 : RegsPreserved [.x10, .x11, .x12, .x13, .x22, .x23] s u := SymState.regsPreserved rfl s _
  have m1 : ∀ m, u.getMem m = s.getMem m := SymState.memEq_of_nil rfl s _
  have p1 : u.pc = NAT_PC_poly_at + BitVec.ofNat 64 (4 * 6) := by
    simp only [hu, SymState.toState_pc, natPaSymA.res, E.eval]; exact bv_reloc_eq NAT_PC_poly_at _ _ rfl
  have u22 : u.getReg .x22 = a + BitVec.ofNat 64 (32 * (cs.length - 1)) := by
    simp only [hu, SymState.toState_getReg, natPaSymA.res, RegFile.get, E.eval, ha1]
    exact hcs.last
  have u23 : u.getReg .x23 = a := by simp [hu, natPaSymA.res, RegFile.get, E.eval, BinOp.eval, ha1]
  have u13 : u.getReg .x13 = BitVec.ofNat 64 x := by simp [hu, natPaSymA.res, RegFile.get, E.eval, BinOp.eval, ha0]
  have uacc : NatRegs u .x10 .x11 .x12 (polyAt x (cs.drop (cs.length - 1 + 1))) := by
    rw [show cs.length - 1 + 1 = cs.length by omega, List.drop_length, polyAt]
    simp [NatRegs, hu, natPaSymA.res, RegFile.get, E.eval, BinOp.eval]
  obtain ⟨s2, st2, p2, r2, m2, hn2⟩ := natPa_loop x a cs hx hAA.1 hAA.2.1 (by omega) hlen hcs.lt
    (cs.length - 1) (by omega) u p1 u22 u23 u13 uacc
    (fun j hj => by have h := hcs.mem j hj; simpa only [NodeAt, m1] using h)
  have st3 := symRun_sound natPaEpi (by
    have h := CodeAt.sub codeAt_NAT_poly_at 12 1 (by decide)
    simpa [show NAT_PC_poly_at + BitVec.ofNat 64 (4 * 12) = NAT_PC_poly_at + 48#64 from by decide] using h) s2 (p2.trans (by decide)) (by trivial)
  set t := natPaEpi.res.toState s2 with ht
  have r3 : RegsPreserved [] s2 t := SymState.regsPreserved rfl s2 _
  have m3 : ∀ w, t.getMem w = s2.getMem w := SymState.memEq_of_nil rfl s2 _
  have rAll : RegsPreserved (.x22 :: .x23 :: callerClob) s s2 := r1.trans r2 (by decide) (by decide)
  refine ⟨t, _, _, by simp only [natPaSymA.res, natPaEpi.res]; omega, by simp only [natPaSymA.res, natPaEpi.res]; omega,
    ((s1.trans st2).toSteps).trans st3, ?_, ?_, ?_, ?_, ?_, fun w => (m3 w).trans ((m2 w).trans (m1 w))⟩
  · simp only [ht, Result.toState_pc, natPaEpi.res, E.eval]; decide
  · exact (r3 .x8 (by decide)).trans ((rAll .x8 (by decide)).trans hs0)
  · exact (r3 .x9 (by decide)).trans ((rAll .x9 (by decide)).trans hs1)
  · exact (r3 .x20 (by decide)).trans ((rAll .x20 (by decide)).trans hs4)
  · refine FieldRun.nodeRegs_nat (polyAt_lt x cs) ⟨(r3 .x10 (by decide)).trans hn2.1, (r3 .x11 (by decide)).trans hn2.2.1, (r3 .x12 (by decide)).trans hn2.2.2⟩

end PolyAtEmu

/-! ### 5. Native `MsUSpecNat` and `MsUFSpecNat` (with `PC_NAT = 70`!) -/

def PC_NAT : Nat := 70

def MsUSpecNat : Prop :=
  ∀ (s : MachineState) (l tree tr lf cr : Nat) (nds : List Node) (m tab heap : Word), s.pc = NAT_PC_ms_search → l < 3 → tree < 2 ^ 64 → tr < 2 ^ 64 → lf < htN (l + 1) →
    cr < htCarryT (l + 1) → UBAt s l tr lf cr m → UpAt s l m →
    MsTabAt s tab l → tab.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ tab.toNat → tab.toNat + 640 ≤ MEMORY_BYTES →
    heap.toNat % 32 = 0 → 0x5000 ≤ heap.toNat → heap.toNat + 128 * tip0 l ≤ MS_STATE →
    (∀ i, tip0 l ≤ i → i < 2 * tip0 l → NodeAt s (heap + BitVec.ofNat 64 (64 * i)) (msLv (htCtx l tree nds) (htHeight l) i).1 ∧
      NodeAt s (heap + BitVec.ofNat 64 (64 * i + 32)) (msLv (htCtx l tree nds) (htHeight l) i).2) →
    StackMS s 192 → UopsAt s → s.getMem SG_CB_REGS = 0#64 → s.getReg .x10 = tab → s.getReg .x11 = heap → s.getReg .x12 = BitVec.ofNat 64 tree →
    SimRun emuSignImage s (fullUP (upCtx (htCtx l tree nds) (htHeight l) (l + 1) tr lf) (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l))
      (msCyc l + PC_NAT * mTop l + (mTop l + (htShape l).hard)) (fun u r cst =>
      Ret s u callerClob ((0xfd8208, 0xfd8320) :: uMem ++ [(heap.toNat + 64, heap.toNat + 64 * tip0 l), (MS_STATE, MS_TAB_END), stk s 192]) ∧
      Cost cst (msCyc l + PC_NAT * mTop l) (mTop l + (htShape l).hard) ∧
      match r with
      | none => u.getReg .x10 = 0#64
      | some (p, a) => u.getReg .x10 = 1#64 ∧ PairAt u heap (htShape l) p ∧ WDigs u ((decodeHWotsTarget (l + 1) cr a).getD []) (htL (l + 1)))

def MsUFSpecNat : Prop :=
  ∀ (s : MachineState) (pos tr lf cr u : Nat) (tops : List (Node × Node)) (m tab heap : Word), s.pc = NAT_PC_ms_search → 4 ≤ u → u ≤ 6 → pos < 2 ^ 40 → tr < 2 ^ 64 →
    lf < htN 0 → cr < htCarryT 0 → UBFAt s tr lf cr m → Up0At s m →
    MsTabAt s tab u → tab.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ tab.toNat → tab.toNat + 640 ≤ MEMORY_BYTES →
    heap.toNat % 32 = 0 → 0x5000 ≤ heap.toNat → heap.toNat + 128 * tip0 u ≤ MS_STATE →
    (∀ i, tip0 u ≤ i → i < 2 * tip0 u → NodeAt s (heap + BitVec.ofNat 64 (64 * i)) (msLv (ftsCtx pos tops) u i).1 ∧
      NodeAt s (heap + BitVec.ofNat 64 (64 * i + 32)) (msLv (ftsCtx pos tops) u i).2) →
    StackMS s 192 → UopsAt s → s.getMem SG_CB_REGS = 0#64 → s.getReg .x10 = tab → s.getReg .x11 = heap → s.getReg .x12 = BitVec.ofNat 64 pos →
    SimRun emuSignImage s (fullUP (upCtx (ftsCtx pos tops) u 0 tr lf) (accU (skipOK 0) 0 cr) (ftsShape u) u)
      (msCyc 4 + PC_NAT * mTop 4 + (mTop 4 + (ftsShape u).hard)) (fun t r cst =>
      Ret s t callerClob ((0xfd8208, 0xfd8320) :: uMem ++ [(heap.toNat + 64, heap.toNat + 64 * tip0 u), (MS_STATE, MS_TAB_END), stk s 192]) ∧
      Cost cst (msCyc 4 + PC_NAT * mTop 4) (mTop 4 + (ftsShape u).hard) ∧
      match r with
      | none => t.getReg .x10 = 0#64
      | some (p, a) => t.getReg .x10 = 1#64 ∧ PairAt t heap (ftsShape u) p ∧ WDigs t ((decodeHWotsTarget 0 cr a).getD []) (htL 0))

end ShrincsGolfCandidate.S2769.Machine.SgNat
