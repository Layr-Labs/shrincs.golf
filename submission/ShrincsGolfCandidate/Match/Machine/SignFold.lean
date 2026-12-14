import ShrincsGolfCandidate.Match.Machine.FoldSpec
import ShrincsGolfCandidate.Match.Machine.SignChain
import ShrincsGolfCandidate.Match.Machine.SgVmSpec

/-! Native absorbing-chain hot loop `NAT_CODE_fold_hot` (`15w`) and fold arithmetic helpers (`SignFold.lean`). -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Scheme.Fold
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.S2769.Fold (foldA foldM FoldOK)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2769.Machine.SgVm

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

namespace SharedSign

set_option maxHeartbeats 500000

theorem foNat (l : Nat) (hl : l < 4) :
    (htL l = 21 ∧ foldA l = 18 ∧ foldM l = 9 ∧ htW l = 54 ∧ l % 2 = 0) ∨
    (htL l = 22 ∧ foldA l = 19 ∧ foldM l = 10 ∧ htW l = 43 ∧ l % 2 = 1) := by
  interval_cases l <;> decide

/-! ### Pair blocks and pure fold arithmetic -/

/-- One pair block. -/
def PB (s : MachineState) (tree : Nat) (es : List Node) (p : Nat) : Prop :=
  s.getMem (BitVec.ofNat 64 (pairA p)) = BitVec.ofNat 64 ((nodeHiBit (pairOf es p).1 + 2 * nodeHiBit (pairOf es p).2) * 2 ^ 41) ∧
  s.getMem (BitVec.ofNat 64 (pairA p + 16)) = BitVec.ofNat 64 tree ∧
  s.getMem (BitVec.ofNat 64 (pairA p + 40)) = nodeLo0 (pairOf es p).1 ∧ s.getMem (BitVec.ofNat 64 (pairA p + 48)) = nodeLo1 (pairOf es p).1 ∧
  s.getMem (BitVec.ofNat 64 (pairA p + 56)) = nodeLo0 (pairOf es p).2 ∧ s.getMem (BitVec.ofNat 64 (pairA p + 64)) = nodeLo1 (pairOf es p).2

theorem PB.frame {s t : MachineState} {tree : Nat} {es : List Node} {p : Nat} (h : PB s tree es p)
    (hm : ∀ d, d = 0 ∨ d = 16 ∨ d = 40 ∨ d = 48 ∨ d = 56 ∨ d = 64 → t.getMem (BitVec.ofNat 64 (pairA p + d)) = s.getMem (BitVec.ofNat 64 (pairA p + d))) : PB t tree es p := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  exact ⟨(hm 0 (by omega)).trans h0, (hm 16 (by omega)).trans h1, (hm 40 (by omega)).trans h2, (hm 48 (by omega)).trans h3, (hm 56 (by omega)).trans h4, (hm 64 (by omega)).trans h5⟩

theorem hiMask_bit (es : List Node) (i : Nat) : hiMaskOf es / 2 ^ i % 2 = nodeHiBit (es.getD i 0) := by
  by_cases h : i < es.length
  · rw [hiMaskOf_bit es h, List.getD_eq_getElem _ _ h]
  · rw [List.getD_eq_default _ _ (by omega), Nat.div_eq_of_lt (lt_of_lt_of_le (hiMaskOf_lt_pow es) (Nat.pow_le_pow_right (by decide) (by omega)))]
    decide

theorem hiMask_pair (es : List Node) (p : Nat) : hiMaskOf es / 4 ^ p % 4 = nodeHiBit (pairOf es p).1 + 2 * nodeHiBit (pairOf es p).2 := by
  have h0 := hiMask_bit es (2 * p)
  have h1 := hiMask_bit es (2 * p + 1)
  rw [pow_succ, ← Nat.div_div_eq_div_mul] at h1
  rw [show (4 : Nat) ^ p = 2 ^ (2 * p) by rw [pow_mul]; norm_num]
  simp only [pairOf]; omega

theorem pair_bits {m : Nat} (hm : m < 2 ^ 64) : ((BitVec.ofNat 64 m &&& 3#64) <<< 41 : Word) = BitVec.ofNat 64 (m % 4 * 2 ^ 41) := by
  apply BitVec.eq_of_toNat_eq
  have e : (BitVec.ofNat 64 m &&& 3#64).toNat = m % 4 := by
    rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt hm]; exact Nat.and_two_pow_sub_one_eq_mod m 2
  rw [BitVec.toNat_shiftLeft, e, Nat.shiftLeft_eq, BitVec.toNat_ofNat]

theorem hdr_toNat (K l lf c : Nat) : (packHdr0 0 K l lf c 0 0).toNat = (K % 16) * 2 ^ 8 + (l % 16) * 2 ^ 12 + (lf % 4096) * 2 ^ 16 + (c % 32) * 2 ^ 28 := by
  unfold packHdr0
  rw [bv_ofNat_toNat_of_lt (by omega)]; omega

theorem hdr_chain (K l lf c : Nat) (hc : c < 32) : (packHdr0 0 K l lf c 0 0 >>> 28 : Word) = BitVec.ofNat 64 c := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, hdr_toNat, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt (by omega)]; omega

theorem hdr_layer (K l lf c : Nat) : ((packHdr0 0 K l lf c 0 0 >>> 12) &&& 1#64 : Word) = BitVec.ofNat 64 (l % 2) := by
  apply BitVec.eq_of_toNat_eq
  have e : (1#64 : Word).toNat = 2 ^ 1 - 1 := rfl
  rw [BitVec.toNat_and, e, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ushiftRight, hdr_toNat, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt (by omega)]; omega

theorem rfSet_ptr (l c st : Nat) (hl : l < 4) (hcA : foldA l ≤ c) (hcL : c < htL l) (hst : st ≤ htW l - 2) :
    (rv64_remu ((BitVec.ofNat 64 c <<< 1) + BitVec.ofNat 64 c + 34#64 - BitVec.ofNat 64 st) (BitVec.ofNat 64 (l % 2) + 9#64) * 72#64 + 13832#64 : Word) =
      BitVec.ofNat 64 (pairA (foldIx l c st) + 8) := by
  have hN := foNat l hl
  have hc22 : c < 22 := by omega
  have e1 : ((BitVec.ofNat 64 c <<< 1) + BitVec.ofNat 64 c + 34#64 : Word) = BitVec.ofNat 64 (3 * c + 34) := by
    clear * - hc22; interval_cases c <;> decide
  have e2 : (BitVec.ofNat 64 (l % 2) + 9#64 : Word) = BitVec.ofNat 64 (foldM l) := by
    clear * - hl; interval_cases l <;> decide
  have e3 : rv64_remu (BitVec.ofNat 64 (3 * c + 34 - st)) (BitVec.ofNat 64 (foldM l)) = BitVec.ofNat 64 (foldIx l c st) := by
    have hne : BitVec.ofNat 64 (foldM l) ≠ 0#64 := by
      clear * - hl; interval_cases l <;> decide
    have hp8 : foldIx l c st < foldM l := Nat.mod_lt _ (by omega)
    apply BitVec.eq_of_toNat_eq
    rw [rv64_remu_toNat _ _ hne, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    unfold foldIx
    rcases hN with ⟨hL, hA, hM, hW, _⟩ | ⟨hL, hA, hM, hW, _⟩ <;> (rw [hL] at hcL; rw [hA] at hcA ⊢; rw [hW] at hst ⊢; rw [hM]; interval_cases c <;> omega)
  rw [e1, e2, bv_ofNat_sub (by omega) (by omega), e3, show (72#64 : Word) = BitVec.ofNat 64 72 from rfl, show (13832#64 : Word) = BitVec.ofNat 64 13832 from rfl, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  congr 1; unfold pairA; ring

private theorem fold_bits (a b c : Nat) (ha : a < 2) (hb : b < 2) (hc : c < 2) :
    (BitVec.ofNat 64 ((b + 2 * c) * 2 ^ 41) ||| (BitVec.ofNat 64 a <<< 40) : Word) = BitVec.ofNat 64 (a + 2 * b + 4 * c) <<< 40 := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> decide

theorem fold_hdr (K l lf c st : Nat) (x y z : Node) :
    ((BitVec.ofNat 64 ((nodeHiBit y + 2 * nodeHiBit z) * 2 ^ 41) ||| (BitVec.ofNat 64 (nodeHiBit x) <<< 40)) ||| packHdr0 0 K l lf c st 0 : Word) = packHdr0 0 K l lf c st (hiMaskOf [x, y, z]) := by
  have hm : hiMaskOf [x, y, z] = nodeHiBit x + 2 * nodeHiBit y + 4 * nodeHiBit z := by simp [hiMaskOf]; ring
  have hx := nodeHiBit_lt2 x
  have hy := nodeHiBit_lt2 y
  have hz := nodeHiBit_lt2 z
  rw [hm, fold_bits _ _ _ hx hy hz, BitVec.or_comm]
  exact packHdr0_or_hiMask K l lf c st _ (by omega)

theorem ix_next {l c st : Nat} (hl : l < 4) (hcA : foldA l ≤ c) (hcL : c < htL l) (h : st + 1 ≤ htW l - 2) :
    (foldIx l c st = 0 → foldIx l c (st + 1) = foldM l - 1) ∧ (foldIx l c st ≠ 0 → foldIx l c (st + 1) = foldIx l c st - 1) := by
  unfold foldIx
  rcases foNat l hl with ⟨hL, hA, h1, h2, -⟩ | ⟨hL, hA, h1, h2, -⟩ <;> (rw [hL] at hcL; rw [hA] at hcA ⊢; rw [h2] at h ⊢; rw [h1]; interval_cases c <;> omega)

/-! ### Native `NAT_CODE_fold_hot` (`15w` @ `NAT_PC_fold_hot`) -/

private abbrev fhCut (off n : Nat) := (NAT_CODE_fold_hot.drop off).take n
private abbrev fhPC (off : Nat) : Word := NAT_PC_fold_hot + BitVec.ofNat 64 (4 * off)

shrincs_block fhSaveS6 := symRun {} (fhCut 0 1) (fhPC 0) 6
shrincs_block fhSetup  := symRun {} (fhCut 2 3) (fhPC 2) 8
shrincs_block fhPre    := symRun {} (fhCut 5 4) (fhPC 5) 8
shrincs_block fhBne    := symRun {} (fhCut 10 1) (fhPC 10) 4
shrincs_block fhAdd    := symRun {} (fhCut 11 1) (fhPC 11) 4
shrincs_block fhEnd    := symRun {} (fhCut 12 2) (fhPC 12) 6

private theorem decode_jal_fh_init   : decodeInstruction 0x841fffef#32 = some (.base (.JAL .x31 2095168#21)) := rfl
private theorem decode_jal_fh_worker : decodeInstruction 0xe45ff36f#32 = some (.base (.JAL .x6  2096708#21)) := rfl
private theorem decode_jal_fh_ret    : decodeInstruction 0xffcff06f#32 = some (.base (.JAL .x0  2095100#21)) := rfl

/-- Registers and pair blocks at the head of the `NAT_CODE_fold_hot` loop (`stride` in `x22`). -/
private structure HotLoopSt (s : MachineState) (l tree lf c st n : Nat) (x : Node) (es : List Node) : Prop where
  h5 : s.getReg .x5 = 0#64
  h7 : s.getReg .x7 = 1#64 <<< 33
  h10 : 0 < n → s.getReg .x10 = BitVec.ofNat 64 (pairA (foldIx l c st) + 8)
  h11 : s.getReg .x11 = 64#64
  h12 : s.getReg .x12 = ADDR_HOUT
  h13 : s.getReg .x13 = packHdr0 0 KIND_F_HT l lf c st 0
  h14 : s.getReg .x14 = 135#64
  h16 : s.getReg .x16 = BitVec.ofNat 64 n
  h17 : s.getReg .x17 = 13832#64
  h22 : s.getReg .x22 = BitVec.ofNat 64 (72 * foldM l)
  node : NodeRegs s .x28 .x29 .x30 x
  blk : ∀ p < foldM l, PB s tree es p

private def lpClob : List Reg := [.x6, .x10, .x13, .x14, .x16, .x28, .x29, .x30, .x31]
def foldHotClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x16, .x17, .x22, .x28, .x29, .x30, .x31]
abbrev foldRng : List (Nat × Nat) := [(0x1000, 0x1060), (0x3600, 0x38d0)]

private theorem fh_tail (l tree lf c st n : Nat) (es : List Node) (ans : BitVec 256)
    (hl : l < 4) (hcA : foldA l ≤ c) (hcL : c < htL l) (hst : st + (n + 1) ≤ htW l - 1)
    (s : MachineState) (hpc : s.pc = fhPC 10)
    (h5 : s.getReg .x5 = 0#64) (h7 : s.getReg .x7 = 1#64 <<< 33)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 (pairA (foldIx l c st) + 8))
    (h11 : s.getReg .x11 = 64#64) (h12 : s.getReg .x12 = ADDR_HOUT)
    (h13 : s.getReg .x13 = packHdr0 0 KIND_F_HT l lf c (st + 1) 0) (h14 : s.getReg .x14 = 135#64)
    (h16 : s.getReg .x16 = BitVec.ofNat 64 n) (h17 : s.getReg .x17 = 13832#64)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 (72 * foldM l))
    (hnode : NodeRegs s .x28 .x29 .x30 (chainNodeOf ans))
    (hblk : ∀ p < foldM l, PB s tree es p) :
    ∃ t k, k ≤ 4 ∧ Steps emuSignImage s k k t ∧ HotLoopSt t l tree lf c (st + 1) n (chainNodeOf ans) es ∧
      t.pc = fhPC (if n = 0 then 14 else 5) ∧ RegsPreserved [.x10] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hN := foNat l hl
  have hp8 : foldIx l c st < foldM l := Nat.mod_lt _ (by omega)
  have hst1 := symRun_sound fhBne (CodeAt.sub codeAt_NAT_fold_hot 10 1 (by decide)) s hpc trivial
  set u := fhBne.res.toState s with hu
  have hur : RegsPreserved [] s u := SymState.regsPreserved rfl s _
  have hum : ∀ a, u.getMem a = s.getMem a := fun _ => rfl
  have hmid : ∃ v k, k ≤ 1 ∧ Steps emuSignImage u k k v ∧ v.pc = fhPC 12 ∧ RegsPreserved [.x10] u v ∧ (∀ a, v.getMem a = u.getMem a) ∧
      v.getReg .x10 = BitVec.ofNat 64 (pairA (if foldIx l c st = 0 then foldM l else foldIx l c st) + 8) := by
    by_cases h0 : foldIx l c st = 0
    · have hupc : u.pc = fhPC 11 := by
        simp only [hu, Result.toState_pc, fhBne.res, E.eval, h10, h17, h0, CmpOp.eval]; decide
      have hst2 := symRun_sound fhAdd (CodeAt.sub codeAt_NAT_fold_hot 11 1 (by decide)) u hupc trivial
      refine ⟨_, 1, le_rfl, hst2, rfl, SymState.regsPreserved rfl u _, fun _ => rfl, ?_⟩
      simp only [Result.toState_getReg, fhAdd.res, RegFile.get, E.eval, BinOp.eval, hur .x10 (by decide), hur .x22 (by decide), h10, h22, h0, if_true, ← BitVec.ofNat_add, pairA]
      congr 1; ring
    · refine ⟨u, 0, by omega, Steps.refl u, ?_, RegsPreserved.refl _ _, fun _ => rfl, ?_⟩
      · have hne : BitVec.ofNat 64 (pairA (foldIx l c st) + 8) ≠ 13832#64 := by
          intro h; have := congrArg BitVec.toNat h
          rw [bv_ofNat_toNat_of_lt (by unfold pairA; omega)] at this; simp only [pairA] at this
          have e : (13832#64).toNat = 13832 := rfl; omega
        simp only [hu, Result.toState_pc, fhBne.res, E.eval, h10, h17, CmpOp.eval, bne_iff_ne, if_pos hne]; decide
      · rw [hur .x10 (by decide), h10, if_neg h0]
  obtain ⟨v, k, hk, hstv, hvpc, hvr, hvm, v10⟩ := hmid
  have hst3 := symRun_sound fhEnd (CodeAt.sub codeAt_NAT_fold_hot 12 2 (by decide)) v hvpc trivial
  set t := fhEnd.res.toState v with ht
  have htr : RegsPreserved [.x10] v t := SymState.regsPreserved rfl v _
  have htm : ∀ a, t.getMem a = v.getMem a := fun _ => rfl
  have hall : RegsPreserved [.x10] s t := (hur.trans hvr (by decide) (by decide)).trans htr (fun _ h => h) (fun _ h => h)
  have hmem : ∀ a, t.getMem a = s.getMem a := fun a => by rw [htm, hvm, hum]
  refine ⟨t, 1 + k + 2, by omega, (hst1.trans hstv).trans hst3, ⟨?_, ?_, fun hn => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, hall, hmem⟩
  · rw [hall .x5 (by decide), h5]
  · rw [hall .x7 (by decide), h7]
  · simp only [ht, Result.toState_getReg, fhEnd.res, RegFile.get, E.eval, BinOp.eval, v10]
    have hx := ix_next hl hcA hcL (show st + 1 ≤ htW l - 2 by omega)
    have e : ∀ q q' : Nat, q < 11 → q' + 1 = q → (BitVec.ofNat 64 (pairA q + 8) + 18446744073709551544#64 : Word) = BitVec.ofNat 64 (pairA q' + 8) := by
      intro q q' hq hq'; subst hq'
      have : q' < 10 := by omega
      interval_cases q' <;> decide
    by_cases h0 : foldIx l c st = 0
    · rw [if_pos h0, hx.1 h0]; exact e _ _ (by omega) (by omega)
    · rw [if_neg h0, hx.2 h0]; exact e _ _ (by omega) (by omega)
  · rw [hall .x11 (by decide), h11]
  · rw [hall .x12 (by decide), h12]
  · rw [hall .x13 (by decide), h13]
  · rw [hall .x14 (by decide), h14]
  · rw [hall .x16 (by decide), h16]
  · rw [hall .x17 (by decide), h17]
  · rw [hall .x22 (by decide), h22]
  · exact ⟨by rw [hall .x28 (by decide)]; exact hnode.1, by rw [hall .x29 (by decide)]; exact hnode.2.1, by rw [hall .x30 (by decide)]; exact hnode.2.2⟩
  · exact fun p hp => (hblk p hp).frame fun d _ => hmem _
  · simp only [ht, Result.toState_pc, fhEnd.res, E.eval, hvr .x16 (by decide), hur .x16 (by decide), h16, CmpOp.eval]
    by_cases h0 : n = 0
    · subst h0; decide
    · have hne : BitVec.ofNat 64 n ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact h0 this
      simp only [bne_iff_ne, if_pos hne, if_neg h0]; decide

private theorem fh_step (l tree lf c st n : Nat) (x : Node) (es : List Node)
    (hl : l < 4) (hcA : foldA l ≤ c) (hcL : c < htL l) (hst : st + (n + 1) ≤ htW l - 1)
    (s : MachineState) (hpc : s.pc = fhPC 5) (h : HotLoopSt s l tree lf c st (n + 1) x es) :
    SimRun emuSignImage s (hQuery (wireFold l tree lf c st x (pairOf es (foldIx l c st)))) 26 fun t ans k =>
      HotLoopSt t l tree lf c (st + 1) n (chainNodeOf ans) es ∧ t.pc = fhPC (if n = 0 then 14 else 5) ∧
      RegsPreserved lpClob s t ∧ MemEqOutside foldRng s t ∧ Cost k 28 1 := by
  have hN := foNat l hl
  have hp8 : foldIx l c st < foldM l := Nat.mod_lt _ (by omega)
  have h10 := h.h10 (by omega)
  have hB := h.blk _ hp8
  generalize hP : pairOf es (foldIx l c st) = P at *
  have hp : foldIx l c st < 10 := by omega
  have hst1 := symRun_sound fhPre (CodeAt.sub codeAt_NAT_fold_hot 5 4 (by decide)) s hpc (by
    simp only [Result.obligs, fhPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h10, pairA]
    generalize foldIx l c st = p at hp; clear * - hp; interval_cases p <;> decide)
  set u := fhPre.res.toState s with hu
  have hupc : u.pc = fhPC 9 := rfl
  have hur : RegsPreserved [.x6, .x31] s u := SymState.regsPreserved rfl s _
  have hum : ∀ a, u.getMem a = s.getMem a := fun _ => rfl
  have hf_jal : fetch emuSignImage u = some (.base (.JAL .x6 2096708#21)) := by
    rw [CodeAt.fetch_at codeAt_NAT_fold_hot 9 0xe45ff36f#32 rfl u hupc, decode_jal_fh_worker]
  have hstJal := Steps.of_jal hf_jal
  set u2 := (u.setReg .x6 (u.pc + 4#64)).setPC (u.pc + signExtend21 2096708#21) with hu2
  have hu2pc : u2.pc = NAT_PC_run_chain + 1652#64 := by
    change u.pc + signExtend21 2096708#21 = _; rw [hupc]; decide
  have hu2r : RegsPreserved [.x6, .x31] s u2 := fun r hr => by
    rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm (by intro e; subst e; simp at hr))]
    exact hur r hr
  have hu2m : ∀ a, u2.getMem a = s.getMem a := fun a => by
    rw [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hum]
  have hu2_6 : u2.getReg .x6 = fhPC 10 := by
    rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hupc]; decide
  have hu2_31 : u2.getReg .x31 = packHdr0 0 KIND_F_HT l lf c st (hiMaskOf [x, P.1, P.2]) := by
    rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
    have hB0 := hB.1; rw [hP] at hB0
    rw [← fold_hdr, ← hB0, ← h.node.2.2, ← h.h13]
    have e8 : s.getReg .x10 + 18446744073709551608#64 = BitVec.ofNat 64 (pairA (foldIx l c st)) := by
      rw [h10]; generalize foldIx l c st = p at hp; clear * - hp; interval_cases p <;> decide
    simp only [hu, Result.toState_getReg, fhPre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, e8]; rfl
  have eN : (BitVec.ofNat 64 (pairA (foldIx l c st) + 8)).toNat = pairA (foldIx l c st) + 8 := bv_ofNat_toNat_of_lt (by simp only [pairA]; omega)
  have hcoreSafe := chainCore_spec_safe
    codeAt_NAT_worker u2 (by rw [hu2pc]; exact (BitVec.add_zero _).symm) (BitVec.ofNat 64 (pairA (foldIx l c st) + 8))
    (by rw [eN]; simp only [pairA]; omega) (by rw [eN]; simp only [pairA, MEMORY_BYTES]; omega)
    (Or.inl (by rw [eN]; simp only [pairA, VM_LO]; omega))
    (by rw [hu2r .x5 (by decide), h.h5]) (by rw [hu2r .x7 (by decide), h.h7])
    (by rw [hu2r .x10 (by decide), h10]) (by rw [hu2r .x11 (by decide), h.h11])
    (by rw [hu2r .x12 (by decide), h.h12]) false (by rw [hu2r .x14 (by decide), h.h14]; rfl)
    (fun j => if j = 0 then packHdr0 TAG_CIRCUIT KIND_F_HT l lf c st (hiMaskOf [x, P.1, P.2])
      else if j = 1 then BitVec.ofNat 64 tree else nodesPayloadWord [x, P.1, P.2] (j - 2))
    (by
      obtain ⟨b0, b1, b2, b3, b4, b5⟩ := hB; rw [hP] at b0 b2 b3 b4 b5
      intro j hj
      rw [← BitVec.ofNat_add]
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [hu2_31, TAG_CIRCUIT]
      · simp only [if_neg (by decide : (1 : Nat) ≠ 0), if_neg (by decide : (1 : Nat) ≠ 2), if_neg (by decide : (1 : Nat) ≠ 3), if_pos rfl]
        rw [hu2m]; exact b1
      · simp [hu2r .x28 (by decide), h.node.1, nodesPayloadWord]
      · simp [hu2r .x29 (by decide), h.node.2.1, nodesPayloadWord]
      · simp only [if_neg (by decide : (4 : Nat) ≠ 0), if_neg (by decide : (4 : Nat) ≠ 1), if_neg (by decide : (4 : Nat) ≠ 2), if_neg (by decide : (4 : Nat) ≠ 3)]
        rw [hu2m]; exact b2
      · simp only [if_neg (by decide : (5 : Nat) ≠ 0), if_neg (by decide : (5 : Nat) ≠ 1), if_neg (by decide : (5 : Nat) ≠ 2), if_neg (by decide : (5 : Nat) ≠ 3)]
        rw [hu2m]; exact b3
      · simp only [if_neg (by decide : (6 : Nat) ≠ 0), if_neg (by decide : (6 : Nat) ≠ 1), if_neg (by decide : (6 : Nat) ≠ 2), if_neg (by decide : (6 : Nat) ≠ 3)]
        rw [hu2m]; exact b4
      · simp only [if_neg (by decide : (7 : Nat) ≠ 0), if_neg (by decide : (7 : Nat) ≠ 1), if_neg (by decide : (7 : Nat) ≠ 2), if_neg (by decide : (7 : Nat) ≠ 3)]
        rw [hu2m]; exact b5)
  have hcore := hcoreSafe.toSimRun
  have hq_eq : mkQuery 1 le_rfl (fun j => if j = 0 then packHdr0 TAG_CIRCUIT KIND_F_HT l lf c st (hiMaskOf [x, P.1, P.2])
      else if j = 1 then BitVec.ofNat 64 tree else nodesPayloadWord [x, P.1, P.2] (j - 2)) = wireFold l tree lf c st x P := rfl
  rw [hq_eq] at hcore
  refine ((SimRun.steps_then (hst1.trans hstJal) hcore).then_steps_var (M := 4) ?_).conseq (by decide) fun t a k hp _ => hp
  rintro v ans k ⟨k', ⟨vpc, v13, v14, v16, v28, v29, v30, vReg, vMem, rfl⟩, _, rfl⟩ _
  simp only [Bool.false_eq_true, ↓reduceIte] at v28 v29 v30
  have hvpc' : v.pc = fhPC 10 := by rw [vpc, hu2_6]; decide
  have hv13' : v.getReg .x13 = packHdr0 0 KIND_F_HT l lf c (st + 1) 0 := by
    rw [v13, hu2r .x13 (by decide), h.h13]; exact packHdr0_add_step KIND_F_HT l lf c st (by omega)
  have hv16' : v.getReg .x16 = BitVec.ofNat 64 n := by
    rw [v16, hu2r .x16 (by decide), h.h16]; exact bv_add_neg_one (by omega)
  have h_out : ADDR_HOUT.toNat = 0x1040 ∧ (ADDR_HOUT + 8#64).toNat = 0x1048 ∧ (ADDR_HOUT + 16#64).toNat = 0x1050 ∧ (ADDR_HOUT + 24#64).toNat = 0x1058 := by decide
  have eN16 : (BitVec.ofNat 64 (pairA (foldIx l c st) + 8) + 16#64).toNat = pairA (foldIx l c st) + 24 := by
    rw [BitVec.toNat_add, eN, show (16#64 : Word).toNat = 16 from rfl]; simp only [pairA]; omega
  have eN24 : (BitVec.ofNat 64 (pairA (foldIx l c st) + 8) + 24#64).toNat = pairA (foldIx l c st) + 32 := by
    rw [BitVec.toNat_add, eN, show (24#64 : Word).toNat = 24 from rfl]; simp only [pairA]; omega
  have hv_blk : ∀ q < foldM l, PB v tree es q := fun q hq => (h.blk q hq).frame fun d hd => by
    have ea : (BitVec.ofNat 64 (pairA q + d)).toNat = pairA q + d := bv_ofNat_toNat_of_lt (by simp only [pairA]; omega)
    rw [vMem _]
    · exact hu2m _
    · intro heq; have htn := congrArg BitVec.toNat heq; rw [ea, eN] at htn; simp only [pairA] at htn; omega
    · intro heq; have htn := congrArg BitVec.toNat heq; rw [ea, eN16] at htn; simp only [pairA] at htn; omega
    · intro heq; have htn := congrArg BitVec.toNat heq; rw [ea, eN24] at htn; simp only [pairA] at htn; omega
    · intro heq; have htn := congrArg BitVec.toNat heq; rw [ea, h_out.1] at htn; simp only [pairA] at htn; omega
    · intro heq; have htn := congrArg BitVec.toNat heq; rw [ea, h_out.2.1] at htn; simp only [pairA] at htn; omega
    · intro heq; have htn := congrArg BitVec.toNat heq; rw [ea, h_out.2.2.1] at htn; simp only [pairA] at htn; omega
    · intro heq; have htn := congrArg BitVec.toNat heq; rw [ea, h_out.2.2.2] at htn; simp only [pairA] at htn; omega
  obtain ⟨t, kt, hkt, hst2, hL, hpt, hrt, hmt⟩ := fh_tail l tree lf c st n es ans hl hcA hcL hst v hvpc'
    ((vReg .x5 (by decide)).trans ((hu2r .x5 (by decide)).trans h.h5))
    ((vReg .x7 (by decide)).trans ((hu2r .x7 (by decide)).trans h.h7))
    ((vReg .x10 (by decide)).trans ((hu2r .x10 (by decide)).trans h10))
    ((vReg .x11 (by decide)).trans ((hu2r .x11 (by decide)).trans h.h11))
    ((vReg .x12 (by decide)).trans ((hu2r .x12 (by decide)).trans h.h12))
    hv13' v14 hv16'
    ((vReg .x17 (by decide)).trans ((hu2r .x17 (by decide)).trans h.h17))
    ((vReg .x22 (by decide)).trans ((hu2r .x22 (by decide)).trans h.h22))
    ⟨v28, v29, v30⟩ hv_blk
  refine ⟨kt, kt, t, hkt, hst2, hL, hpt, ?_, fun a ha => ?_, ?_⟩
  · exact (hu2r.trans vReg (c := lpClob) (by decide) (by decide)).trans hrt (fun _ h => h) (by decide)
  · have h0 := ha (0x1000, 0x1060) (by simp)
    have h1 := ha (0x3600, 0x38d0) (by simp)
    rw [hmt, vMem a]
    · exact hu2m a
    · intro heq; have htn := congrArg BitVec.toNat heq; rw [eN] at htn; simp only [pairA] at htn; omega
    · intro heq; have htn := congrArg BitVec.toNat heq; rw [eN16] at htn; simp only [pairA] at htn; omega
    · intro heq; have htn := congrArg BitVec.toNat heq; rw [eN24] at htn; simp only [pairA] at htn; omega
    · intro heq; have htn := congrArg BitVec.toNat heq; rw [h_out.1] at htn; omega
    · intro heq; have htn := congrArg BitVec.toNat heq; rw [h_out.2.1] at htn; omega
    · intro heq; have htn := congrArg BitVec.toNat heq; rw [h_out.2.2.1] at htn; omega
    · intro heq; have htn := congrArg BitVec.toNat heq; rw [h_out.2.2.2] at htn; omega
  · simp only [Cost, ExecCost.add, fhPre.res, wireFold, wireCircuit, mkQuery_blocks, Nat.add_zero, Nat.zero_add]; omega

private theorem fh_loop (l tree lf c : Nat) (es : List Node) (hl : l < 4) (hcA : foldA l ≤ c) (hcL : c < htL l) :
    ∀ (n st : Nat) (x : Node) (s : MachineState), st + n ≤ htW l - 1 → s.pc = fhPC (if n = 0 then 14 else 5) → HotLoopSt s l tree lf c st n x es →
      SimRun emuSignImage s (foldChainM l tree lf c es st n x) (26 * n) fun t y k =>
        NodeRegs t .x28 .x29 .x30 y ∧ (∀ p < foldM l, PB t tree es p) ∧ t.pc = fhPC 14 ∧
        RegsPreserved lpClob s t ∧ MemEqOutside foldRng s t ∧ Cost k (28 * n) n := by
  intro n
  induction n with
  | zero =>
    intro st x s _ hpc h
    refine (SimRun.of_steps_val x (Steps.refl s)).conseq (by omega) ?_
    rintro t y k ⟨rfl, rfl, rfl⟩ _
    exact ⟨h.node, h.blk, hpc, RegsPreserved.refl _ _, MemEqOutside.refl _ _, by simp [Cost]⟩
  | succ n ih =>
    intro st x s hst hpc h
    rw [if_neg (by omega)] at hpc
    refine ((fh_step l tree lf c st n x es hl hcA hcL hst s hpc h).bind fun u ans k hu _ => ih (st + 1) (chainNodeOf ans) u (by omega) hu.2.1 hu.1).conseq (by omega) ?_
    rintro t y k ⟨u, ans, k1, k2, ⟨-, -, hr1, hm1, hk1⟩, -, ⟨hn, hb, hp, hr2, hm2, hk2⟩, -, rfl⟩ _
    refine ⟨hn, hb, hp, hr1.trans hr2 (fun _ h => h) (fun _ h => h), hm1.trans hm2, ?_⟩
    simp only [Cost, ExecCost.add] at *; constructor
    · have := hk1.1; have := hk2.1; rw [Nat.mul_add]; omega
    · omega

/-- Full native spec of `NAT_CODE_fold_hot` (`15w` @ `NAT_PC_fold_hot`) for `0 < n` steps. -/
theorem foldHot_nat (s : MachineState) (l tree lf c st n : Nat) (x : Node) (es : List Node)
    (hpc : s.pc = NAT_PC_fold_hot) (hl : l < 4) (hcA : foldA l ≤ c) (hcL : c < htL l)
    (hn0 : 0 < n) (hst : st + n ≤ htW l - 1)
    (hnd : NodeRegs s .x10 .x11 .x12 x) (h13 : s.getReg .x13 = packHdr0 0 KIND_F_HT l lf c 0 0)
    (h14 : s.getReg .x14 = BitVec.ofNat 64 (72 * foldM l)) (h15 : s.getReg .x15 = BitVec.ofNat 64 st)
    (h16 : s.getReg .x16 = BitVec.ofNat 64 n) (h17 : s.getReg .x17 = BitVec.ofNat 64 (pairA (foldIx l c st) + 8))
    (hpb : PairBlk s l tree es) :
    SimRun emuSignImage s (foldChainM l tree lf c es st n x) (22 + 26 * n) fun t y k =>
      NodeRegs t .x10 .x11 .x12 y ∧ PairBlk t l tree es ∧ Ret s t foldHotClob foldRng ∧ Cost k (22 + 28 * n) n := by
  have hN := foNat l hl
  have hst0 := symRun_sound fhSaveS6 (CodeAt.sub codeAt_NAT_fold_hot 0 1 (by decide)) s (by rw [hpc]; decide) trivial
  set z1 := fhSaveS6.res.toState s with hz1
  have hz1pc : z1.pc = fhPC 1 := rfl
  have hz1r : RegsPreserved [.x22] s z1 := SymState.regsPreserved rfl s _
  have hz1m : ∀ a, z1.getMem a = s.getMem a := fun _ => rfl
  have hz1_22 : z1.getReg .x22 = BitVec.ofNat 64 (72 * foldM l) := h14
  have hf_jal : fetch emuSignImage z1 = some (.base (.JAL .x31 2095168#21)) := by
    rw [CodeAt.fetch_at codeAt_NAT_fold_hot 1 0x841fffef#32 rfl z1 hz1pc, decode_jal_fh_init]
  have hst1 := Steps.of_jal hf_jal
  set z2 := (z1.setReg .x31 (z1.pc + 4#64)).setPC (z1.pc + signExtend21 2095168#21) with hz2
  have hz2pc : z2.pc = NAT_PC_run_chain + BitVec.ofNat 64 (4 * 20) := by
    change z1.pc + signExtend21 2095168#21 = _; rw [hz1pc]; decide
  have hz2r : RegsPreserved [.x22, .x31] s z2 := fun r hr => by
    rw [hz2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm (by intro e; subst e; simp at hr))]
    exact hz1r r (by simp_all)
  have hz2m : ∀ a, z2.getMem a = s.getMem a := fun a => by
    rw [hz2, MachineState.getMem_setPC, MachineState.getMem_setReg, hz1m]
  have hz2_31 : z2.getReg .x31 = fhPC 2 := by
    rw [hz2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hz1pc]; decide
  have hz2_22 : z2.getReg .x22 = BitVec.ofNat 64 (72 * foldM l) := by
    rw [hz2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hz1_22]
  obtain ⟨z3, hst2, hz3pc, hz3_5, hz3_7, hz3_11, hz3_12, hz3_13, hz3_14, hz3_28, hz3_29, hz3_30, hz3r, hz3m⟩ :=
    rcSetup_spec_safe codeAt_NAT_run_chain z2 hz2pc KIND_F_HT l lf c st (by omega)
      ((hz2r .x13 (by decide)).trans h13) ((hz2r .x15 (by decide)).trans h15)
  have hz3pc' : z3.pc = fhPC 2 := by rw [hz3pc, hz2_31]; decide
  have hst3 := symRun_sound fhSetup (CodeAt.sub codeAt_NAT_fold_hot 2 3 (by decide)) z3 hz3pc' trivial
  set z := fhSetup.res.toState z3 with hz
  have hzr : RegsPreserved [.x10, .x17] z3 z := SymState.regsPreserved rfl z3 _
  have hzm : ∀ a, z.getMem a = s.getMem a := fun a => (hz3m a).trans (hz2m a)
  have hsr : RegsPreserved foldHotClob s z :=
    ((hz2r.trans hz3r (c := foldHotClob) (by decide) (by decide)).trans hzr (fun _ h => h) (by decide))
  have hL : HotLoopSt z l tree lf c st n x es := by
    refine ⟨(hzr .x5 (by decide)).trans hz3_5, (hzr .x7 (by decide)).trans hz3_7,
      fun _ => (hz3r .x17 (by decide)).trans ((hz2r .x17 (by decide)).trans h17),
      (hzr .x11 (by decide)).trans hz3_11, (hzr .x12 (by decide)).trans hz3_12,
      (hzr .x13 (by decide)).trans hz3_13, (hzr .x14 (by decide)).trans hz3_14,
      (hzr .x16 (by decide)).trans ((hz3r .x16 (by decide)).trans ((hz2r .x16 (by decide)).trans h16)),
      rfl, (hzr .x22 (by decide)).trans ((hz3r .x22 (by decide)).trans hz2_22),
      ⟨(hzr .x28 (by decide)).trans (hz3_28.trans ((hz2r .x10 (by decide)).trans hnd.1)),
       (hzr .x29 (by decide)).trans (hz3_29.trans ((hz2r .x11 (by decide)).trans hnd.2.1)),
       (hzr .x30 (by decide)).trans (hz3_30.trans ((hz2r .x12 (by decide)).trans hnd.2.2))⟩,
      fun p hp => PB.frame (hpb p hp) fun d _ => hzm _⟩
  have hrun := fh_loop l tree lf c es hl hcA hcL n st x z hst (by rw [if_neg (by omega)]; rfl) hL
  have hpre := ((hst0.trans hst1).trans hst2.toSteps).trans hst3
  refine ((SimRun.steps_then hpre hrun).then_steps_var (M := 5) (Q := fun t y k =>
    NodeRegs t .x10 .x11 .x12 y ∧ PairBlk t l tree es ∧ Ret s t foldHotClob foldRng ∧ Cost k (22 + 28 * n) n) ?_).conseq
    (by simp only [fhSaveS6.res, fhSetup.res]; omega) fun _ _ _ hp _ => hp
  rintro t y _ ⟨k', ⟨tn, tb, tpc, tr, tm, tk⟩, -, rfl⟩ -
  have hf_j : fetch emuSignImage t = some (.base (.JAL .x0 2095100#21)) := by
    rw [CodeAt.fetch_at codeAt_NAT_fold_hot 14 0xffcff06f#32 rfl t tpc, decode_jal_fh_ret]
  have hst5a := Steps.of_jal hf_j
  set f0 := (t.setReg .x0 (t.pc + 4#64)).setPC (t.pc + signExtend21 2095100#21) with hf0
  have hf0pc : f0.pc = NAT_PC_run_chain + BitVec.ofNat 64 (4 * 16) := by
    change t.pc + signExtend21 2095100#21 = _; rw [tpc]; decide
  have hf0r : ∀ r, f0.getReg r = t.getReg r := fun r => by
    rw [hf0, MachineState.getReg_setPC]; simp [MachineState.setReg]
  have hf0m : ∀ a, f0.getMem a = t.getMem a := fun a => by
    rw [hf0, MachineState.getMem_setPC, MachineState.getMem_setReg]
  obtain ⟨f, hst5b, hfpc, hf10, hf11, hf12, hfr, hfm⟩ := rcFin_spec_safe codeAt_NAT_run_chain f0 hf0pc
  have hall : RegsPreserved foldHotClob s f :=
    ((hsr.trans tr (fun _ h => h) (by decide)).trans (fun r _ => hf0r r) (fun _ h => h) (fun _ h => h)).trans
      hfr (fun _ h => h) (by decide)
  refine ⟨5, 5, f, le_rfl, hst5a.trans hst5b.toSteps, ⟨?_, ?_, ?_⟩, fun p hp => PB.frame (tb p hp) fun d _ => by rw [hfm, hf0m],
    ⟨?_, hall, fun a ha => ?_⟩, ?_⟩
  · rw [hf10, hf0r]; exact tn.1
  · rw [hf11, hf0r]; exact tn.2.1
  · rw [hf12, hf0r]; exact tn.2.2
  · rw [hfpc, hf0r, tr .x1 (by decide), hsr .x1 (by decide)]
  · rw [hfm, hf0m, tm a ha, hzm a]
  · simp only [Cost, ExecCost.add, fhSaveS6.res, fhSetup.res, Nat.zero_add, Nat.add_zero] at tk ⊢; omega

end SharedSign

end ShrincsGolfCandidate.S2769.Machine
