import ShrincsGolfCandidate.M167_2832.Machine.SgPackSig2Fields

/-!
# `M167_2832` Compact `pack_sig`: Horner Pass over the 161-Byte Small Field (`SgPackSig2Horner.lean`)

Instructions `59..87`: the small field value `tailVal p 0` is built in place in the signature bytes
`0xaa2..0xb42` by 181 passes `V := V * rad[k] + D[k]` (`k = 180 .. 0`), one byte loop each.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgPackSig2

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.LeafByteSpecs
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgHtLeafSkipProof
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSubtreeBase
open ShrincsGolfCandidate.M167_2832.Machine.SgPackSigCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgPackSigTail
open ShrincsGolfCandidate.M167_2832.Machine.SgMilli

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### 1. Radices -/

theorem smallRadList_merkle (k : Nat) (h1 : 144 ≤ k) (h2 : k < 181) : smallRadList.getD k 0 = 67 := by
  have hget : ∀ (l1 l2 : List Nat) (k : Nat),
      (l1 ++ l2).getD k 0 = if k < l1.length then l1.getD k 0 else l2.getD (k - l1.length) 0 := by
    intro l1 l2 k; simp only [List.getD_eq_getElem?_getD, List.getElem?_append]; split_ifs <;> rfl
  have hm : ∀ j < 37, (((List.finRange N_MERKLE_UNCARRY).map fun j => mHi (wireMerkleExtra j.val)) : List Nat).getD j 0 = 67 := by
    decide
  unfold smallRadList
  rw [hget]; simp only [List.length_cons, List.length_nil, show ¬ (k < 11) by omega, ↓reduceIte]
  rw [hget]; simp only [List.length_replicate, N_STEP1, show ¬ (k - 11 < 5) by omega, ↓reduceIte]
  rw [hget]; simp only [List.length_replicate, N_CHAINS, show ¬ (k - 11 - 5 < 128) by omega, ↓reduceIte]
  exact hm _ (by omega)

theorem smallRadList_le (k : Nat) (hk : k < 181) : smallRadList.getD k 0 ≤ 1248709 := by
  by_cases h11 : k < 11
  · have h := smallRadList_getD_val.1 k h11; rw [h.1]; exact h.2
  by_cases h16 : k < 16
  · rw [smallRadList_getD_val.2.1 k (by omega) h16]; decide
  by_cases h144 : k < 144
  · rw [smallRadList_getD_val.2.2 k (by omega) h144]; decide
  · rw [smallRadList_merkle k (by omega) hk]; decide

/-- The multiplier used while folding in digit `k` (`0` for the first digit `k = 180`). -/
def hMul (k : Nat) : Nat := if k = 180 then 0 else smallRadList.getD k 0

theorem hMul_le (k : Nat) (hk : k < 181) : hMul k ≤ 1248709 := by
  unfold hMul; split_ifs
  · omega
  · exact smallRadList_le k hk

/-! ### 2. Byte loop without the value part -/

theorem ps2_byte_step_any {image : Image} (hc : PackSig2Code image) (EE a : Nat)
    (hE : EE ≤ 0xb60) (haE : a < EE) (ha : 0x50 ≤ a) (s : MachineState)
    (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 66))
    (h5 : s.getReg .x5 = BitVec.ofNat 64 a) (h21 : s.getReg .x21 = BitVec.ofNat 64 EE) :
    ∃ u : MachineState, Steps image s 7 10 u ∧
      (a + 1 < EE → u.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 66)) ∧
      (EE ≤ a + 1 → u.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 73)) ∧
      u.getReg .x5 = BitVec.ofNat 64 (a + 1) ∧
      RegsPreserved [.x5, .x7, .x28] s u ∧
      MemEqOutside [(0x50, 0xb60)] s u ∧
      (∀ x : Word, x ≠ BitVec.ofNat 64 a → u.getByte x = s.getByte x) := by
  have haddr : s.getReg .x5 + signExtend12 0#12 = BitVec.ofNat 64 a := by rw [h5]; simp [signExtend12]
  have hf66 : fetch image s = some (.base (.LBU .x28 .x5 0#12)) := by
    rw [CodeAt.fetch_at hc.ps 66 0x0002ce03#32 rfl s hpc]; rfl
  have hst1 := Steps.of_lbu hf66 (by rw [haddr]; exact accessValid_byte2 (by omega))
  set u1 := (s.setReg .x28 ((s.getByte (s.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC
    (s.pc + 4#64) with hu1
  have hu1pc : u1.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 67) := by
    rw [hu1, pc_setPC2, hpc, BitVec.add_assoc]; rfl
  have hu1r : ∀ q, q ≠ .x28 → u1.getReg q = s.getReg q := fun q hq => by
    rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hq.symm]
  have hu1m : ∀ x, u1.getMem x = s.getMem x := fun x => by
    rw [hu1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hst2 := symRun_reloc psB1Sym psIndepB1 (CodeAt.sub hc.ps 67 2 (by decide)) u1 hu1pc
    (by simp [Result.obligs, psB1Sym.res, Oblig.all])
  set u2 := psB1Sym.res.st.toState u1
    (psB1Sym.res.pc.eval u1 + ((SG_PC_pack_sig + BitVec.ofNat 64 (4 * 67)) - 0x1000#64)) with hu2
  have hu2pc : u2.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 69) := by
    rw [hu2, SymState.toState_pc]; dsimp only [psB1Sym.res, E.eval]
    exact bv_reloc_off _ _ _ _ (by decide)
  have hu2pr : RegsPreserved [.x28] u1 u2 := regsPreserved_of_sym psPresB1 u1 _
  have hu2m : ∀ x, u2.getMem x = u1.getMem x := SymState.memEq_of_nil psMemB1 u1 _
  have hu2_5 : u2.getReg .x5 = BitVec.ofNat 64 a := by
    rw [hu2pr .x5 (by decide), hu1r .x5 (by decide), h5]
  have haddr2 : u2.getReg .x5 + signExtend12 0#12 = BitVec.ofNat 64 a := by rw [hu2_5]; simp [signExtend12]
  have hf69 : fetch image u2 = some (.base (.SB .x5 .x28 0#12)) := by
    rw [CodeAt.fetch_at hc.ps 69 0x01c28023#32 rfl u2 hu2pc]; rfl
  have hst3 := Steps.of_sb hf69 (by rw [haddr2]; exact accessValid_byte2 (by omega))
  set u3 := (u2.setByte (u2.getReg .x5 + signExtend12 0#12) ((u2.getReg .x28).truncate 8)).setPC
    (u2.pc + 4#64) with hu3
  have hu3pc : u3.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 70) := by
    rw [hu3, pc_setPC2, hu2pc, BitVec.add_assoc]; rfl
  have hu3r : ∀ q, u3.getReg q = u2.getReg q := fun q => by
    rw [hu3, MachineState.getReg_setPC, getReg_setByte2]
  have hst4 := symRun_reloc psB2Sym psIndepB2 (CodeAt.sub hc.ps 70 3 (by decide)) u3 hu3pc
    (by simp [Result.obligs, psB2Sym.res, Oblig.all])
  set u4 := psB2Sym.res.st.toState u3
    (psB2Sym.res.pc.eval u3 + ((SG_PC_pack_sig + BitVec.ofNat 64 (4 * 70)) - 0x1000#64)) with hu4
  have hu4pr : RegsPreserved [.x5, .x7] u3 u4 := regsPreserved_of_sym psPresB2 u3 _
  have hu4m : ∀ x, u4.getMem x = u3.getMem x := SymState.memEq_of_nil psMemB2 u3 _
  have hadd1 : BitVec.ofNat 64 a + 1#64 = BitVec.ofNat 64 (a + 1) := by
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  have hu3_5 : u3.getReg .x5 = BitVec.ofNat 64 a := (hu3r .x5).trans hu2_5
  have hu3_21 : u3.getReg .x21 = BitVec.ofNat 64 EE := by
    rw [hu3r, hu2pr .x21 (by decide), hu1r .x21 (by decide), h21]
  have hu4m3 : ∀ x, u4.getByte x = (u2.setByte (BitVec.ofNat 64 a) ((u2.getReg .x28).truncate 8)).getByte x :=
    fun x => by unfold MachineState.getByte; rw [hu4m, hu3, MachineState.getMem_setPC, haddr2]
  refine ⟨u4, Steps.of_eq (hst1.trans (hst2.trans (hst3.trans hst4)))
      (by simp [psB1Sym.res, psB2Sym.res]) (by simp [psB1Sym.res, psB2Sym.res]), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hlt
    rw [hu4, SymState.toState_pc]; dsimp only [psB2Sym.res]
    rw [sgEval_ite_true (by
      dsimp only [CmpOp.eval, E.eval, BinOp.eval]
      rw [hu3_5, hu3_21, hadd1, BitVec.ult, bv_ofNat_toNat_of_lt (by omega : a + 1 < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : EE < 2 ^ 64)]; simp; omega)]
    dsimp only [E.eval]; exact bv_reloc_off _ _ _ _ (by decide)
  · intro hge
    rw [hu4, SymState.toState_pc]; dsimp only [psB2Sym.res]
    rw [sgEval_ite_false (by
      dsimp only [CmpOp.eval, E.eval, BinOp.eval]
      rw [hu3_5, hu3_21, hadd1, BitVec.ult, bv_ofNat_toNat_of_lt (by omega : a + 1 < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : EE < 2 ^ 64)]; simp; omega)]
    dsimp only [E.eval]; exact bv_reloc_off _ _ _ _ (by decide)
  · rw [hu4, SymState.toState_getReg]; dsimp only [psB2Sym.res, RegFile.get, E.eval, BinOp.eval]
    rw [hu3_5, hadd1]
  · have hp1 : RegsPreserved [.x5, .x7, .x28] s u1 := fun q hq =>
      hu1r q (by rintro rfl; exact hq (by decide))
    have hp3 : RegsPreserved [.x5, .x7, .x28] u2 u3 := fun q _ => hu3r q
    exact hp1.sgComp ((hu2pr.sgWeaken (by decide)).sgComp (hp3.sgComp (hu4pr.sgWeaken (by decide))))
  · intro x hx
    have hxa : x ≠ alignToDword (BitVec.ofNat 64 a) := by
      intro heq
      have h1 := congrArg BitVec.toNat heq
      rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)] at h1
      rcases hx _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; omega)
    rw [hu4m, hu3, MachineState.getMem_setPC, haddr2, getMem_setByte_ne _ _ _ _ hxa, hu2m, hu1m]
  · intro x hx
    rw [hu4m3, getByte_setByte_ne _ _ _ _ hx]
    unfold MachineState.getByte; rw [hu2m, hu1m]

theorem ps2_byte_loop_any {image : Image} (hc : PackSig2Code image) (EE : Nat) (hE : EE ≤ 0xb60) :
    ∀ (m a : Nat) (s : MachineState), a + (m + 1) = EE → 0x50 ≤ a →
      s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 66) →
      s.getReg .x5 = BitVec.ofNat 64 a → s.getReg .x21 = BitVec.ofNat 64 EE →
      ∃ t : MachineState, Steps image s (7 * (m + 1)) (10 * (m + 1)) t ∧
        t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 73) ∧
        RegsPreserved [.x5, .x7, .x28] s t ∧
        MemEqOutside [(0x50, 0xb60)] s t ∧
        (∀ x : Word, (∀ i < m + 1, x ≠ BitVec.ofNat 64 (a + i)) → t.getByte x = s.getByte x) := by
  intro m
  induction m with
  | zero =>
    intro a s haE ha hpc h5 h21
    obtain ⟨u, hst, _, hpc2, _, hpr, hm, hfr⟩ := ps2_byte_step_any hc EE a hE (by omega) ha s hpc h5 h21
    exact ⟨u, hst, hpc2 (by omega), hpr, hm,
      fun x hx => hfr x (by have := hx 0 (by omega); rwa [Nat.add_zero] at this)⟩
  | succ m ih =>
    intro a s haE ha hpc h5 h21
    obtain ⟨u, hst, hpc1, _, hu5, hpr, hm, hfr⟩ := ps2_byte_step_any hc EE a hE (by omega) ha s hpc h5 h21
    obtain ⟨t, hstT, htpc, htpr, htm, htfr⟩ :=
      ih (a + 1) u (by omega) (by omega) (hpc1 (by omega)) hu5 ((hpr .x21 (by decide)).trans h21)
    refine ⟨t, Steps.of_eq (hst.trans hstT) (by omega) (by omega), htpc,
      hpr.sgComp htpr, hm.trans htm, fun x hx => ?_⟩
    rw [htfr x (fun i hi => by
        have := hx (i + 1) (by omega); rwa [show a + (i + 1) = a + 1 + i by omega] at this)]
    exact hfr x (by have := hx 0 (by omega); rwa [Nat.add_zero] at this)

/-! ### 3. One digit (idx 64..72) -/

theorem ps2_digit {image : Image} (hc : PackSig2Code image) (p : ParsedSig) (k : Nat) (hk : k < 181)
    (u : MachineState) (hpc : u.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 64))
    (h9 : u.getReg .x9 = BitVec.ofNat 64 (0x1a00 + 8 * k))
    (h13 : u.getReg .x13 = BitVec.ofNat 64 (hMul k))
    (h23 : u.getReg .x23 = BitVec.ofNat 64 0xa92) (h21 : u.getReg .x21 = BitVec.ofNat 64 0xb43)
    (hdig : Encodable p → ∀ j < 181, DigAt u p j)
    (hval : Encodable p → leVal u 0xaa2 161 * hMul k = smallRadList.getD k 0 * tailVal p (k + 1)) :
    ∃ v : MachineState, Steps image u (2 + 7 * 161) (2 + 10 * 161) v ∧
      v.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 73) ∧
      RegsPreserved [.x5, .x7, .x28] u v ∧
      MemEqOutside [(0x50, 0xb60)] u v ∧
      (∀ x : Word, x.toNat < 0xaa2 → v.getByte x = u.getByte x) ∧
      (Encodable p → leVal v 0xaa2 161 = tailVal p k) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have h9N : (BitVec.ofNat 64 (0x1a00 + 8 * k)).toNat = 0x1a00 + 8 * k := bv_ofNat_toNat_of_lt (by omega)
  -- H1 (idx 64..65): `ld t2, 0(s1); addi t0, s7, 16`
  have hst1 := symRun_reloc psH1Sym psIndepH1 (CodeAt.sub hc.ps 64 2 (by decide)) u hpc
    (by dsimp only [Result.obligs, Oblig.all, psH1Sym.res, Oblig.holds, Addr.eval, E.eval]
        rw [h9, BitVec.add_zero]; exact bgsAccessValid8 (by rw [h9N]; omega) (by rw [h9N]; omega))
  set u1 := psH1Sym.res.st.toState u
    (psH1Sym.res.pc.eval u + ((SG_PC_pack_sig + BitVec.ofNat 64 (4 * 64)) - 0x1000#64)) with hu1
  have hu1pc : u1.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 66) := by
    rw [hu1, SymState.toState_pc]; dsimp only [psH1Sym.res, E.eval]; exact bv_reloc_off _ _ _ _ (by decide)
  have hu1pr : RegsPreserved [.x5, .x7] u u1 := regsPreserved_of_sym psPresH1 u _
  have hu1m : ∀ a, u1.getMem a = u.getMem a := SymState.memEq_of_nil psMemH1 u _
  have hu1_5 : u1.getReg .x5 = BitVec.ofNat 64 0xaa2 := by
    rw [hu1, SymState.toState_getReg]; dsimp only [psH1Sym.res, RegFile.get, E.eval, BinOp.eval]
    exact bvA _ 16 h23 (by omega)
  have hu1_7 : u1.getReg .x7 = u.getMem (BitVec.ofNat 64 (0x1a00 + 8 * k)) := by
    rw [hu1, SymState.toState_getReg]; dsimp only [psH1Sym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
    simp only [h9, BitVec.add_zero]
  have hu1_21 : u1.getReg .x21 = BitVec.ofNat 64 0xb43 := (hu1pr .x21 (by decide)).trans h21
  have hu1_13 : u1.getReg .x13 = BitVec.ofNat 64 (hMul k) := (hu1pr .x13 (by decide)).trans h13
  have hleq : leVal u1 0xaa2 161 = leVal u 0xaa2 161 :=
    leVal_congr 161 0xaa2 (fun i _ => by unfold MachineState.getByte; rw [hu1m])
  -- byte loop
  obtain ⟨v, hst2, hvpc, hvpr, hvm, hvfr, hvval⟩ : ∃ v : MachineState,
      Steps image u1 (7 * (160 + 1)) (10 * (160 + 1)) v ∧
      v.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 73) ∧
      RegsPreserved [.x5, .x7, .x28] u1 v ∧ MemEqOutside [(0x50, 0xb60)] u1 v ∧
      (∀ x : Word, (∀ i < 160 + 1, x ≠ BitVec.ofNat 64 (0xaa2 + i)) → v.getByte x = u1.getByte x) ∧
      (Encodable p → leVal v 0xaa2 161 = tailVal p k) := by
    by_cases hp : Encodable p
    · have hD : u.getMem (BitVec.ofNat 64 (0x1a00 + 8 * k)) = BitVec.ofNat 64 ((smallDigitsOf p).getD k 0) :=
        hdig hp k hk
      have hDlt := smallDigitsOf_lt_rad hp k hk
      have hrl := smallRadList_le k hk
      have hml := hMul_le k hk
      obtain ⟨v, cf, hst, hvpc, hvpr, hvm, hval2, hvfr⟩ :=
        ps2_byte_loop hc (hMul k) 0xb43 (by omega) (by decide) 160 0xaa2 ((smallDigitsOf p).getD k 0) u1
          rfl (by decide) (by omega) hu1pc hu1_5 (hu1_7.trans hD) hu1_13 hu1_21
      refine ⟨v, hst, hvpc, hvpr, hvm, hvfr, fun _ => ?_⟩
      have hT := tailVal_step hp k hk
      have hTl : tailVal p k < 256 ^ 161 := by
        have := tailVal_lt hp k (by omega)
        rwa [show (2 : Nat) ^ (8 * SMALL_BYTES) = 256 ^ 161 by unfold SMALL_BYTES; rw [pow_mul]; norm_num] at this
      have hv1 := hval hp
      rw [show 160 + 1 = 161 from rfl] at hval2
      rw [hleq] at hval2
      have hsum : leVal v 0xaa2 161 + 256 ^ 161 * cf = tailVal p k := by
        rw [hval2, hv1, hT]; ring
      have hcf : cf = 0 := by
        rcases Nat.eq_zero_or_pos cf with h | h
        · exact h
        · exfalso
          have : 256 ^ 161 ≤ 256 ^ 161 * cf := Nat.le_mul_of_pos_right _ h
          omega
      subst hcf
      simpa using hsum
    · obtain ⟨v, hst, hvpc, hvpr, hvm, hvfr⟩ :=
        ps2_byte_loop_any hc 0xb43 (by decide) 160 0xaa2 u1 rfl (by decide) hu1pc hu1_5 hu1_21
      exact ⟨v, hst, hvpc, hvpr, hvm, hvfr, fun h => absurd h hp⟩
  refine ⟨v, Steps.of_eq (hst1.trans hst2) (by simp [psH1Sym.res]) (by simp [psH1Sym.res]), hvpc,
    (hu1pr.sgWeaken (by decide)).sgComp hvpr, fun a ha => (hvm a ha).trans (hu1m a), fun x hx => ?_, hvval⟩
  rw [hvfr x (fun i hi heq => by
    rw [heq, bv_ofNat_toNat_of_lt (by omega)] at hx; omega)]
  unfold MachineState.getByte; rw [hu1m]

/-! ### 4. Radix select (idx 73..87) -/

theorem ps2_select_exit {image : Image} (hc : PackSig2Code image) (v : MachineState)
    (hpc : v.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 73))
    (h9 : v.getReg .x9 = BitVec.ofNat 64 0x1a00) (h19 : v.getReg .x19 = BitVec.ofNat 64 0x1a00) :
    ∃ st w, Steps image v st st w ∧ st ≤ 2 ∧
      w.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 88) ∧
      RegsPreserved [.x9] v w ∧ (∀ a, w.getMem a = v.getMem a) := by
  have hst := symRun_reloc psH2Sym psIndepH2 (CodeAt.sub hc.ps 73 2 (by decide)) v hpc
    (by simp [Result.obligs, psH2Sym.res, Oblig.all])
  refine ⟨_, _, Steps.of_eq hst rfl (by simp [psH2Sym.res]), by simp [psH2Sym.res],
    ?_, regsPreserved_of_sym psPresH2 v _, SymState.memEq_of_nil psMemH2 v _⟩
  rw [SymState.toState_pc]; dsimp only [psH2Sym.res]
  rw [sgEval_ite_true (by
    dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [h9, h19]; decide)]
  dsimp only [E.eval]; exact bv_reloc_off _ _ _ _ (by decide)

theorem ps2_x9_dec (j : Nat) (hj : j < 180) :
    BitVec.ofNat 64 (0x1a00 + 8 * (j + 1)) + 0xfffffffffffffff8#64 = BitVec.ofNat 64 (0x1a00 + 8 * j) := by
  rw [show 0x1a00 + 8 * (j + 1) = (0x1a00 + 8 * j) + 8 by omega, ← bv_ofNat_add, BitVec.add_assoc,
    show (BitVec.ofNat 64 8 + 0xfffffffffffffff8#64 : Word) = 0#64 from rfl, BitVec.add_zero]

theorem ps2_diff8 (j : Nat) (hj : j < 180) :
    BitVec.ofNat 64 (0x1a00 + 8 * j) - BitVec.ofNat 64 0x1a00 = BitVec.ofNat 64 (8 * j) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

theorem ps2_taddr (j : Nat) (hj : j < 180) : BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 0xfffac0 =
    DATA_BASE + RO_SMALL_HEAD + BitVec.ofNat 64 (8 * j) := by
  rw [show (DATA_BASE + RO_SMALL_HEAD : Word) = BitVec.ofNat 64 0xfffac0 from rfl, BitVec.add_comm]

theorem ps2_taN (j : Nat) (hj : j < 180) :
    (DATA_BASE + RO_SMALL_HEAD + BitVec.ofNat 64 (8 * j)).toNat = 0xfffac0 + 8 * j := by
  simp only [DATA_BASE, RO_SMALL_HEAD, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem ps2_sel_h6 {image : Image} (hc : PackSig2Code image) (j : Nat) (hj : j < 180) (v4 : MachineState)
    (hv4pc : v4.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 85))
    (hv4_5 : v4.getReg .x5 = BitVec.ofNat 64 (8 * j))
    (hv4_9 : v4.getReg .x9 = BitVec.ofNat 64 (0x1a00 + 8 * j))
    (hv4_18 : v4.getReg .x18 = BitVec.ofNat 64 0xfffac0)
    (htab : ∀ i < 11, v4.getMem (DATA_BASE + RO_SMALL_HEAD + BitVec.ofNat 64 (8 * i)) =
      BitVec.ofNat 64 (smallHeadRad i)) (hj11 : j < 11) :
    ∃ st w, Steps image v4 st st w ∧ st ≤ 3 ∧
      w.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 64) ∧
      w.getReg .x9 = BitVec.ofNat 64 (0x1a00 + 8 * j) ∧
      w.getReg .x13 = BitVec.ofNat 64 (smallRadList.getD j 0) ∧
      RegsPreserved [.x5, .x6, .x9, .x13] v4 w ∧ (∀ a, w.getMem a = v4.getMem a) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have htaddr := ps2_taddr j hj
  have htaN := ps2_taN j hj
  have hst5 := symRun_reloc psH6Sym psIndepH6 (CodeAt.sub hc.ps 85 3 (by decide)) v4 hv4pc
    (by dsimp only [Result.obligs, Oblig.all, psH6Sym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
        rw [hv4_5, hv4_18, BitVec.add_zero, htaddr]
        exact bgsAccessValid8 (by rw [htaN]; omega) (by rw [htaN]; omega))
  set v5 := psH6Sym.res.st.toState v4
    (psH6Sym.res.pc.eval v4 + ((SG_PC_pack_sig + BitVec.ofNat 64 (4 * 85)) - 0x1000#64)) with hv5
  have hv5pc : v5.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 64) := by
    rw [hv5, SymState.toState_pc]; dsimp only [psH6Sym.res, E.eval]; exact bv_reloc_off _ _ _ _ (by decide)
  have hv5pr : RegsPreserved [.x5, .x13] v4 v5 := regsPreserved_of_sym psPresH6 v4 _
  have hv5m : ∀ a, v5.getMem a = v4.getMem a := SymState.memEq_of_nil psMemH6 v4 _
  have hv5_13 : v5.getReg .x13 = BitVec.ofNat 64 (smallRadList.getD j 0) := by
    rw [hv5, SymState.toState_getReg]; dsimp only [psH6Sym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
    simp only [hv4_5, hv4_18, BitVec.add_zero]
    rw [htaddr, htab j hj11]
    all_goals rfl
  refine ⟨_, v5, Steps.of_eq hst5 rfl (by simp [psH6Sym.res]),
    by first | omega | (simp [psH6Sym.res]),
    hv5pc, (hv5pr .x9 (by decide)).trans hv4_9, hv5_13,
    hv5pr.sgWeaken (by decide), hv5m⟩

theorem ps2_sel_h5 {image : Image} (hc : PackSig2Code image) (j : Nat) (hj : j < 180) (v3 : MachineState)
    (hv3pc : v3.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 82))
    (hv3_5 : v3.getReg .x5 = BitVec.ofNat 64 (8 * j))
    (hv3_9 : v3.getReg .x9 = BitVec.ofNat 64 (0x1a00 + 8 * j))
    (hv3_13 : v3.getReg .x13 = BitVec.ofNat 64 134)
    (hv3_18 : v3.getReg .x18 = BitVec.ofNat 64 0xfffac0)
    (htab : ∀ i < 11, v3.getMem (DATA_BASE + RO_SMALL_HEAD + BitVec.ofNat 64 (8 * i)) =
      BitVec.ofNat 64 (smallHeadRad i)) (hj16 : j < 16) :
    ∃ st w, Steps image v3 st st w ∧ st ≤ 6 ∧
      w.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 64) ∧
      w.getReg .x9 = BitVec.ofNat 64 (0x1a00 + 8 * j) ∧
      w.getReg .x13 = BitVec.ofNat 64 (smallRadList.getD j 0) ∧
      RegsPreserved [.x5, .x6, .x9, .x13] v3 w ∧ (∀ a, w.getMem a = v3.getMem a) := by
  have h8jN : (BitVec.ofNat 64 (8 * j)).toNat = 8 * j := bv_ofNat_toNat_of_lt (by omega)
  -- H5 (idx 82..84): `addi a3, a3, 7; li t1, 88; bgeu t0, t1, h_go`
  have hst4 := symRun_reloc psH5Sym psIndepH5 (CodeAt.sub hc.ps 82 3 (by decide)) v3 hv3pc
    (by simp [Result.obligs, psH5Sym.res, Oblig.all])
  set v4 := psH5Sym.res.st.toState v3
    (psH5Sym.res.pc.eval v3 + ((SG_PC_pack_sig + BitVec.ofNat 64 (4 * 82)) - 0x1000#64)) with hv4
  have hv4pr : RegsPreserved [.x6, .x13] v3 v4 := regsPreserved_of_sym psPresH5 v3 _
  have hv4m : ∀ a, v4.getMem a = v3.getMem a := SymState.memEq_of_nil psMemH5 v3 _
  have hv4_13 : v4.getReg .x13 = BitVec.ofNat 64 141 := by
    rw [hv4, SymState.toState_getReg]; dsimp only [psH5Sym.res, RegFile.get, E.eval, BinOp.eval]
    rw [hv3_13]; all_goals (first | rfl | decide)
  have hv4_5 : v4.getReg .x5 = BitVec.ofNat 64 (8 * j) := (hv4pr .x5 (by decide)).trans hv3_5
  have hv4_9 : v4.getReg .x9 = BitVec.ofNat 64 (0x1a00 + 8 * j) := (hv4pr .x9 (by decide)).trans hv3_9
  have hv4_18 : v4.getReg .x18 = BitVec.ofNat 64 0xfffac0 := (hv4pr .x18 (by decide)).trans hv3_18
  by_cases h11 : 11 ≤ j
  · have hv4pc : v4.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 64) := by
      rw [hv4, SymState.toState_pc]; dsimp only [psH5Sym.res]
      rw [sgEval_ite_true (by
        dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hv3_5]
        simp [BitVec.ult, h8jN] <;> omega)]
      dsimp only [E.eval]; exact bv_reloc_off _ _ _ _ (by decide)
    refine ⟨_, v4, Steps.of_eq hst4 rfl (by simp [psH5Sym.res]),
      by first | omega | (simp [psH5Sym.res]),
      hv4pc, hv4_9, ?_, hv4pr.sgWeaken (by decide), hv4m⟩
    rw [hv4_13, smallRadList_getD_val.2.1 j h11 (by omega)]
  have hv4pc : v4.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 85) := by
    rw [hv4, SymState.toState_pc]; dsimp only [psH5Sym.res]
    rw [sgEval_ite_false (by
      dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hv3_5]
      simp [BitVec.ult, h8jN] <;> omega)]
    dsimp only [E.eval]; exact bv_reloc_off _ _ _ _ (by decide)
  obtain ⟨st', w, hrest, hle, hwpc, hw9, hw13, hwpr, hwm⟩ :=
    ps2_sel_h6 hc j hj v4 hv4pc hv4_5 hv4_9 hv4_18 (fun i hi => (hv4m _).trans (htab i hi)) (by omega)
  have hS : psH5Sym.res.steps = 3 := by simp [psH5Sym.res]
  have hC : psH5Sym.res.cycles = 3 := by simp [psH5Sym.res]
  refine ⟨3 + st', w, Steps.of_eq (hst4.trans hrest) (by rw [hS]) (by rw [hC]), by omega,
    hwpc, hw9, hw13, (hv4pr.sgWeaken (by decide)).sgComp hwpr, fun a => (hwm a).trans (hv4m a)⟩

theorem ps2_sel_h4 {image : Image} (hc : PackSig2Code image) (j : Nat) (hj : j < 180) (v2 : MachineState)
    (hv2pc : v2.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 79))
    (hv2_5 : v2.getReg .x5 = BitVec.ofNat 64 (8 * j))
    (hv2_9 : v2.getReg .x9 = BitVec.ofNat 64 (0x1a00 + 8 * j))
    (hv2_13 : v2.getReg .x13 = BitVec.ofNat 64 67)
    (hv2_18 : v2.getReg .x18 = BitVec.ofNat 64 0xfffac0)
    (htab : ∀ i < 11, v2.getMem (DATA_BASE + RO_SMALL_HEAD + BitVec.ofNat 64 (8 * i)) =
      BitVec.ofNat 64 (smallHeadRad i)) (hj144 : j < 144) :
    ∃ st w, Steps image v2 st st w ∧ st ≤ 9 ∧
      w.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 64) ∧
      w.getReg .x9 = BitVec.ofNat 64 (0x1a00 + 8 * j) ∧
      w.getReg .x13 = BitVec.ofNat 64 (smallRadList.getD j 0) ∧
      RegsPreserved [.x5, .x6, .x9, .x13] v2 w ∧ (∀ a, w.getMem a = v2.getMem a) := by
  have h8jN : (BitVec.ofNat 64 (8 * j)).toNat = 8 * j := bv_ofNat_toNat_of_lt (by omega)
  -- H4 (idx 79..81): `slli a3, a3, 1; li t1, 128; bgeu t0, t1, h_go`
  have hst3 := symRun_reloc psH4Sym psIndepH4 (CodeAt.sub hc.ps 79 3 (by decide)) v2 hv2pc
    (by simp [Result.obligs, psH4Sym.res, Oblig.all])
  set v3 := psH4Sym.res.st.toState v2
    (psH4Sym.res.pc.eval v2 + ((SG_PC_pack_sig + BitVec.ofNat 64 (4 * 79)) - 0x1000#64)) with hv3
  have hv3pr : RegsPreserved [.x6, .x13] v2 v3 := regsPreserved_of_sym psPresH4 v2 _
  have hv3m : ∀ a, v3.getMem a = v2.getMem a := SymState.memEq_of_nil psMemH4 v2 _
  have hv3_13 : v3.getReg .x13 = BitVec.ofNat 64 134 := by
    rw [hv3, SymState.toState_getReg]; dsimp only [psH4Sym.res, RegFile.get, E.eval, BinOp.eval]
    rw [hv2_13]; all_goals (first | rfl | decide)
  have hv3_5 : v3.getReg .x5 = BitVec.ofNat 64 (8 * j) := (hv3pr .x5 (by decide)).trans hv2_5
  have hv3_9 : v3.getReg .x9 = BitVec.ofNat 64 (0x1a00 + 8 * j) := (hv3pr .x9 (by decide)).trans hv2_9
  have hv3_18 : v3.getReg .x18 = BitVec.ofNat 64 0xfffac0 := (hv3pr .x18 (by decide)).trans hv2_18
  by_cases h16 : 16 ≤ j
  · have hv3pc : v3.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 64) := by
      rw [hv3, SymState.toState_pc]; dsimp only [psH4Sym.res]
      rw [sgEval_ite_true (by
        dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hv2_5]
        simp [BitVec.ult, h8jN] <;> omega)]
      dsimp only [E.eval]; exact bv_reloc_off _ _ _ _ (by decide)
    refine ⟨_, v3, Steps.of_eq hst3 rfl (by simp [psH4Sym.res]),
      by first | omega | (simp [psH4Sym.res]),
      hv3pc, hv3_9, ?_, hv3pr.sgWeaken (by decide), hv3m⟩
    rw [hv3_13, smallRadList_getD_val.2.2 j h16 (by omega)]
  have hv3pc : v3.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 82) := by
    rw [hv3, SymState.toState_pc]; dsimp only [psH4Sym.res]
    rw [sgEval_ite_false (by
      dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hv2_5]
      simp [BitVec.ult, h8jN] <;> omega)]
    dsimp only [E.eval]; exact bv_reloc_off _ _ _ _ (by decide)
  obtain ⟨st', w, hrest, hle, hwpc, hw9, hw13, hwpr, hwm⟩ :=
    ps2_sel_h5 hc j hj v3 hv3pc hv3_5 hv3_9 hv3_13 hv3_18 (fun i hi => (hv3m _).trans (htab i hi)) (by omega)
  have hS : psH4Sym.res.steps = 3 := by simp [psH4Sym.res]
  have hC : psH4Sym.res.cycles = 3 := by simp [psH4Sym.res]
  refine ⟨3 + st', w, Steps.of_eq (hst3.trans hrest) (by rw [hS]) (by rw [hC]), by omega,
    hwpc, hw9, hw13, (hv3pr.sgWeaken (by decide)).sgComp hwpr, fun a => (hwm a).trans (hv3m a)⟩

theorem ps2_select {image : Image} (hc : PackSig2Code image) (j : Nat) (hj : j < 180) (v : MachineState)
    (hpc : v.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 73))
    (h9 : v.getReg .x9 = BitVec.ofNat 64 (0x1a00 + 8 * (j + 1)))
    (h19 : v.getReg .x19 = BitVec.ofNat 64 0x1a00) (h18 : v.getReg .x18 = BitVec.ofNat 64 0xfffac0)
    (htab : ∀ i < 11, v.getMem (DATA_BASE + RO_SMALL_HEAD + BitVec.ofNat 64 (8 * i)) =
      BitVec.ofNat 64 (smallHeadRad i)) :
    ∃ st w, Steps image v st st w ∧ st ≤ 15 ∧
      w.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 64) ∧
      w.getReg .x9 = BitVec.ofNat 64 (0x1a00 + 8 * j) ∧
      w.getReg .x13 = BitVec.ofNat 64 (smallRadList.getD j 0) ∧
      RegsPreserved [.x5, .x6, .x9, .x13] v w ∧ (∀ a, w.getMem a = v.getMem a) := by
  -- H2 (idx 73..74): `addi s1, s1, -8; bltu s1, s3, h_done`
  have hst1 := symRun_reloc psH2Sym psIndepH2 (CodeAt.sub hc.ps 73 2 (by decide)) v hpc
    (by simp [Result.obligs, psH2Sym.res, Oblig.all])
  set v1 := psH2Sym.res.st.toState v
    (psH2Sym.res.pc.eval v + ((SG_PC_pack_sig + BitVec.ofNat 64 (4 * 73)) - 0x1000#64)) with hv1
  have hx9' : v.getReg .x9 + 0xfffffffffffffff8#64 = BitVec.ofNat 64 (0x1a00 + 8 * j) := by
    rw [h9]; exact ps2_x9_dec j hj
  have hv1pc : v1.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 75) := by
    rw [hv1, SymState.toState_pc]; dsimp only [psH2Sym.res]
    rw [sgEval_ite_false (by
      dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hx9', h19]
      simp [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : 0x1a00 + 8 * j < 2 ^ 64)] <;> omega)]
    dsimp only [E.eval]; exact bv_reloc_off _ _ _ _ (by decide)
  have hv1pr : RegsPreserved [.x9] v v1 := regsPreserved_of_sym psPresH2 v _
  have hv1m : ∀ a, v1.getMem a = v.getMem a := SymState.memEq_of_nil psMemH2 v _
  have hv1_9 : v1.getReg .x9 = BitVec.ofNat 64 (0x1a00 + 8 * j) := by
    rw [hv1, SymState.toState_getReg]; dsimp only [psH2Sym.res, RegFile.get, E.eval, BinOp.eval]; exact hx9'
  have hv1_19 : v1.getReg .x19 = BitVec.ofNat 64 0x1a00 := (hv1pr .x19 (by decide)).trans h19
  have hdiff := ps2_diff8 j hj
  have h8jN : (BitVec.ofNat 64 (8 * j)).toNat = 8 * j := bv_ofNat_toNat_of_lt (by omega)
  -- H3 (idx 75..78): `sub t0, s1, s3; li a3, 67; li t1, 1152; bgeu t0, t1, h_go`
  have hst2 := symRun_reloc psH3Sym psIndepH3 (CodeAt.sub hc.ps 75 4 (by decide)) v1 hv1pc
    (by simp [Result.obligs, psH3Sym.res, Oblig.all])
  set v2 := psH3Sym.res.st.toState v1
    (psH3Sym.res.pc.eval v1 + ((SG_PC_pack_sig + BitVec.ofNat 64 (4 * 75)) - 0x1000#64)) with hv2
  have hv2pr : RegsPreserved [.x5, .x6, .x13] v1 v2 := regsPreserved_of_sym psPresH3 v1 _
  have hv2m : ∀ a, v2.getMem a = v1.getMem a := SymState.memEq_of_nil psMemH3 v1 _
  have hv2_5 : v2.getReg .x5 = BitVec.ofNat 64 (8 * j) := by
    rw [hv2, SymState.toState_getReg]; dsimp only [psH3Sym.res, RegFile.get, E.eval, BinOp.eval]
    rw [hv1_9, hv1_19, hdiff]
  have hv2_13 : v2.getReg .x13 = BitVec.ofNat 64 67 := by
    rw [hv2, SymState.toState_getReg]; dsimp only [psH3Sym.res, RegFile.get, E.eval, BinOp.eval]
    all_goals (first | rfl | decide)
  have hv2_9 : v2.getReg .x9 = BitVec.ofNat 64 (0x1a00 + 8 * j) := (hv2pr .x9 (by decide)).trans hv1_9
  have hpr12 : RegsPreserved [.x5, .x6, .x9, .x13] v v2 :=
    (hv1pr.sgWeaken (by decide)).sgComp (hv2pr.sgWeaken (by decide))
  have hm12 : ∀ a, v2.getMem a = v.getMem a := fun a => (hv2m a).trans (hv1m a)
  have hS1 : psH2Sym.res.steps = 2 := by simp [psH2Sym.res]
  have hC1 : psH2Sym.res.cycles = 2 := by simp [psH2Sym.res]
  have hS2 : psH3Sym.res.steps = 4 := by simp [psH3Sym.res]
  have hC2 : psH3Sym.res.cycles = 4 := by simp [psH3Sym.res]
  by_cases h144 : 144 ≤ j
  · have hv2pc : v2.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 64) := by
      rw [hv2, SymState.toState_pc]; dsimp only [psH3Sym.res]
      rw [sgEval_ite_true (by
        dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hv1_9, hv1_19, hdiff]
        simp [BitVec.ult, h8jN] <;> omega)]
      dsimp only [E.eval]; exact bv_reloc_off _ _ _ _ (by decide)
    refine ⟨6, v2, Steps.of_eq (hst1.trans hst2) (by rw [hS1, hS2]) (by rw [hC1, hC2]),
      by omega, hv2pc, hv2_9, ?_, hpr12, hm12⟩
    rw [hv2_13, smallRadList_merkle j h144 (by omega)]
  have hv2pc : v2.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 79) := by
    rw [hv2, SymState.toState_pc]; dsimp only [psH3Sym.res]
    rw [sgEval_ite_false (by
      dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hv1_9, hv1_19, hdiff]
      simp [BitVec.ult, h8jN] <;> omega)]
    dsimp only [E.eval]; exact bv_reloc_off _ _ _ _ (by decide)
  have hv2_18 : v2.getReg .x18 = BitVec.ofNat 64 0xfffac0 := by rw [hpr12 .x18 (by decide), h18]
  obtain ⟨st', w, hrest, hle, hwpc, hw9, hw13, hwpr, hwm⟩ :=
    ps2_sel_h4 hc j hj v2 hv2pc hv2_5 hv2_9 hv2_13 hv2_18 (fun i hi => (hm12 _).trans (htab i hi)) (by omega)
  refine ⟨6 + st', w, Steps.of_eq (hst1.trans (hst2.trans hrest)) (by rw [hS1, hS2]; omega)
      (by rw [hC1, hC2]; omega), by omega,
    hwpc, hw9, hw13, hpr12.sgComp hwpr, fun a => (hwm a).trans (hm12 a)⟩

/-! ### 5. The Horner loop -/

def ps2HornerClob : List Reg := [.x5, .x6, .x7, .x9, .x13, .x28]

theorem ps2_horner_loop {image : Image} (hc : PackSig2Code image) (p : ParsedSig) :
    ∀ (k : Nat) (u : MachineState), k < 181 →
      u.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 64) →
      u.getReg .x9 = BitVec.ofNat 64 (0x1a00 + 8 * k) →
      u.getReg .x13 = BitVec.ofNat 64 (hMul k) →
      u.getReg .x19 = BitVec.ofNat 64 0x1a00 → u.getReg .x23 = BitVec.ofNat 64 0xa92 →
      u.getReg .x21 = BitVec.ofNat 64 0xb43 → u.getReg .x18 = BitVec.ofNat 64 0xfffac0 →
      (∀ i < 11, u.getMem (DATA_BASE + RO_SMALL_HEAD + BitVec.ofNat 64 (8 * i)) =
        BitVec.ofNat 64 (smallHeadRad i)) →
      (Encodable p → ∀ j < 181, DigAt u p j) →
      (Encodable p → leVal u 0xaa2 161 * hMul k = smallRadList.getD k 0 * tailVal p (k + 1)) →
      ∃ st cyc t, Steps image u st cyc t ∧ st ≤ 1144 * (k + 1) ∧ cyc ≤ 1627 * (k + 1) ∧
        t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 88) ∧
        RegsPreserved ps2HornerClob u t ∧
        MemEqOutside [(0x50, 0xb60)] u t ∧
        (∀ x : Word, x.toNat < 0xaa2 → t.getByte x = u.getByte x) ∧
        (Encodable p → leVal t 0xaa2 161 = tailVal p 0) := by
  intro k
  induction k with
  | zero =>
    intro u _ hpc h9 h13 h19 h23 h21 h18 htab hdig hval
    obtain ⟨v, hst, hvpc, hvpr, hvm, hvb, hvval⟩ := ps2_digit hc p 0 (by decide) u hpc h9 h13 h23 h21 hdig hval
    obtain ⟨st2, w, hst2, hst2le, hwpc, hwpr, hwm⟩ := ps2_select_exit hc v hvpc
      ((hvpr .x9 (by decide)).trans h9) ((hvpr .x19 (by decide)).trans h19)
    refine ⟨_, _, w, hst.trans hst2, by omega, by omega, hwpc,
      (hvpr.sgWeaken (by decide)).sgComp (hwpr.sgWeaken (by decide)),
      fun a ha => (hwm a).trans (hvm a ha), fun x hx => ?_, fun hp => ?_⟩
    · rw [← hvb x hx]; unfold MachineState.getByte; rw [hwm]
    · rw [← hvval hp]; exact leVal_congr 161 0xaa2 (fun i _ => by unfold MachineState.getByte; rw [hwm])
  | succ k ih =>
    intro u hk hpc h9 h13 h19 h23 h21 h18 htab hdig hval
    obtain ⟨v, hst, hvpc, hvpr, hvm, hvb, hvval⟩ := ps2_digit hc p (k + 1) hk u hpc h9 h13 h23 h21 hdig hval
    have htabV : ∀ i < 11, v.getMem (DATA_BASE + RO_SMALL_HEAD + BitVec.ofNat 64 (8 * i)) =
        BitVec.ofNat 64 (smallHeadRad i) := by
      intro i hi
      have hN : (DATA_BASE + RO_SMALL_HEAD + BitVec.ofNat 64 (8 * i)).toNat = 0xfffac0 + 8 * i := by
        simp only [DATA_BASE, RO_SMALL_HEAD, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [hvm _ (fun rng hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; right; dsimp only; rw [hN]; omega)]
      exact htab i hi
    obtain ⟨st2, w, hst2, hst2le, hwpc, hw9, hw13, hwpr, hwm⟩ := ps2_select hc k (by omega) v hvpc
      ((hvpr .x9 (by decide)).trans h9) ((hvpr .x19 (by decide)).trans h19)
      ((hvpr .x18 (by decide)).trans h18) htabV
    have hpr : RegsPreserved ps2HornerClob u w :=
      (hvpr.sgWeaken (by decide)).sgComp (hwpr.sgWeaken (by decide))
    have hwr : ∀ r, r ∉ ps2HornerClob → w.getReg r = u.getReg r := hpr
    have hwmem : MemEqOutside [(0x50, 0xb60)] u w := fun a ha => (hwm a).trans (hvm a ha)
    have hmulk : hMul k = smallRadList.getD k 0 := by unfold hMul; rw [if_neg (by omega)]
    obtain ⟨st3, cyc3, t, hst3, hst3le, hcyc3le, htpc, htpr, htm, htb, htval⟩ :=
      ih w (by omega) hwpc hw9 (by rw [hw13, hmulk]) ((hwr .x19 (by decide)).trans h19)
        ((hwr .x23 (by decide)).trans h23) ((hwr .x21 (by decide)).trans h21)
        ((hwr .x18 (by decide)).trans h18)
        (fun i hi => (hwm _).trans (htabV i hi))
        (fun hp j hj => by
          unfold DigAt
          have hjN : (BitVec.ofNat 64 (0x1a00 + 8 * j)).toNat = 0x1a00 + 8 * j := bv_ofNat_toNat_of_lt (by omega)
          rw [hwmem _ (fun rng hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; right; dsimp only; rw [hjN]; omega)]
          exact hdig hp j hj)
        (fun hp => by
          have hl : leVal w 0xaa2 161 = leVal v 0xaa2 161 :=
            leVal_congr 161 0xaa2 (fun i _ => by unfold MachineState.getByte; rw [hwm])
          rw [hmulk, hl, hvval hp, Nat.mul_comm])
    refine ⟨_, _, t, hst.trans (hst2.trans hst3), by rw [Nat.mul_succ]; omega, by rw [Nat.mul_succ]; omega, htpc,
      ?_, hwmem.trans htm, fun x hx => by rw [htb x hx, ← hvb x hx]; unfold MachineState.getByte; rw [hwm], htval⟩
    exact hpr.sgComp htpr

/-! ### 6. Bytes of the small field -/

theorem leVal_byte (s : MachineState) : ∀ (n a i : Nat), i < n →
    (s.getByte (BitVec.ofNat 64 (a + i))).toNat = leVal s a n / 256 ^ i % 256
  | 0, _, _, h => absurd h (by omega)
  | n + 1, a, i, hi => by
    have h28 : (2 : Nat) ^ 8 = 256 := rfl
    have hB := (s.getByte (BitVec.ofNat 64 a)).isLt
    rcases i with _ | i
    · rw [Nat.add_zero, leVal_succ]; simp only [pow_zero, Nat.div_one]; omega
    · rw [leVal_succ, show a + (i + 1) = (a + 1) + i by omega, leVal_byte s n (a + 1) i (by omega), pow_succ,
        Nat.mul_comm (256 ^ i) 256, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by norm_num : 0 < 256),
        Nat.div_eq_of_lt (by omega : (s.getByte (BitVec.ofNat 64 a)).toNat < 256), Nat.zero_add]

theorem encodeSig_small_byte (p : ParsedSig) (q : Nat) (hq : q < 161) :
    (encodeSig p).extractLsb' (8 * (2642 + q)) 8 = BitVec.ofNat 8 (tailVal p 0 / 256 ^ q % 256) := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat]
  simp only [encodeSig, getLsbD_bitVecOfFn,
    show 8 * (2642 + q) + b < 8 * S_BYTES by unfold S_BYTES; omega,
    show ¬ (8 * (2642 + q) + b < BIT_OFF_R1) by unfold BIT_OFF_R1 REGION0_BYTES; omega,
    show ¬ (8 * (2642 + q) + b < BIT_OFF_R2) by unfold BIT_OFF_R2 REGION0_BYTES REGION1_BYTES; omega,
    show ¬ (8 * (2642 + q) + b < BIT_OFF_MID) by unfold BIT_OFF_MID BIT_OFF_R2 REGION0_BYTES REGION1_BYTES; omega,
    show ¬ (8 * (2642 + q) + b < BIT_OFF_SMALL) by
      unfold BIT_OFF_SMALL BIT_OFF_R2 REGION0_BYTES REGION1_BYTES REGION2_BYTES; omega,
    show 8 * (2642 + q) + b - BIT_OFF_SMALL = 8 * q + b by
      unfold BIT_OFF_SMALL BIT_OFF_R2 REGION0_BYTES REGION1_BYTES REGION2_BYTES; omega,
    hb, ↓reduceDIte, decide_true, Bool.true_and]
  rw [show (256 : Nat) = 2 ^ 8 from rfl, ← pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  simp only [hb, decide_true, Bool.true_and]
  unfold tailVal; simp only [List.drop_zero]
  congr 1; omega

theorem sigRange_small (p : ParsedSig) (t : MachineState) (hv : leVal t 0xaa2 161 = tailVal p 0) :
    SigRange t p 2642 2803 := by
  intro k hk1 hk2
  have e := encodeSig_small_byte p (k - 2642) (by omega)
  rw [show 2642 + (k - 2642) = k by omega] at e
  rw [e]
  apply BitVec.eq_of_toNat_eq
  have h28 : (2 : Nat) ^ 8 = 256 := rfl
  rw [show 0x50 + k = 0xaa2 + (k - 2642) by omega, leVal_byte t 161 0xaa2 (k - 2642) (by omega), hv,
    BitVec.toNat_ofNat, h28, Nat.mod_mod]

/-! ### 7. Instructions 59..87 -/

theorem ps2_horner {image : Image} (hc : PackSig2Code image) (p : ParsedSig) (s : MachineState)
    (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 59))
    (h19 : s.getReg .x19 = BitVec.ofNat 64 0x1a00) (h23 : s.getReg .x23 = BitVec.ofNat 64 0xa92)
    (htab : ∀ i < 11, s.getMem (DATA_BASE + RO_SMALL_HEAD + BitVec.ofNat 64 (8 * i)) =
      BitVec.ofNat 64 (smallHeadRad i))
    (hdig : Encodable p → ∀ j < 181, DigAt s p j) :
    ∃ st cyc t, Steps image s st cyc t ∧ st ≤ 207070 ∧ cyc ≤ 294500 ∧
      t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 88) ∧
      RegsPreserved (.x18 :: .x21 :: ps2HornerClob) s t ∧
      MemEqOutside [(0x50, 0xb60)] s t ∧
      (∀ x : Word, x.toNat < 0xaa2 → t.getByte x = s.getByte x) ∧
      (Encodable p → SigRange t p 2642 2803) := by
  -- S (idx 59..63)
  have hst1 := symRun_reloc psSSym psIndepS (CodeAt.sub hc.ps 59 5 (by decide)) s hpc
    (by simp [Result.obligs, psSSym.res, Oblig.all])
  set u := psSSym.res.st.toState s
    (psSSym.res.pc.eval s + ((SG_PC_pack_sig + BitVec.ofNat 64 (4 * 59)) - 0x1000#64)) with hu
  have hupc : u.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 64) := by
    rw [hu, SymState.toState_pc]; dsimp only [psSSym.res, E.eval]; exact bv_reloc_off _ _ _ _ (by decide)
  have hupr : RegsPreserved [.x9, .x13, .x18, .x21] s u := regsPreserved_of_sym psPresS s _
  have hum : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil psMemS s _
  have hu9 : u.getReg .x9 = BitVec.ofNat 64 (0x1a00 + 8 * 180) := by
    rw [hu, SymState.toState_getReg]; dsimp only [psSSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [h19]; all_goals (first | rfl | decide)
  have hu13 : u.getReg .x13 = BitVec.ofNat 64 (hMul 180) := by
    rw [hu, SymState.toState_getReg]; dsimp only [psSSym.res, RegFile.get, E.eval, BinOp.eval]
    all_goals (first | rfl | decide)
  have hu18 : u.getReg .x18 = BitVec.ofNat 64 0xfffac0 := by
    rw [hu, SymState.toState_getReg]; dsimp only [psSSym.res, RegFile.get, E.eval, BinOp.eval]
    all_goals (first | rfl | decide)
  have hu21 : u.getReg .x21 = BitVec.ofNat 64 0xb43 := by
    rw [hu, SymState.toState_getReg]; dsimp only [psSSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [h23]; all_goals (first | rfl | decide)
  obtain ⟨st2, cyc2, t, hst2, hst2le, hcyc2le, htpc, htpr, htm, htb, htval⟩ :=
    ps2_horner_loop hc p 180 u (by decide) hupc hu9 hu13 ((hupr .x19 (by decide)).trans h19)
      ((hupr .x23 (by decide)).trans h23) hu21 hu18 (fun i hi => (hum _).trans (htab i hi))
      (fun hp j hj => by unfold DigAt; rw [hum]; exact hdig hp j hj)
      (fun _ => by simp [hMul, tailVal_181])
  refine ⟨_, _, t, hst1.trans hst2, by first | omega | (simp [psSSym.res] <;> omega),
    by first | omega | (simp [psSSym.res] <;> omega), htpc,
    (hupr.sgWeaken (by decide)).sgComp (htpr.sgWeaken (by decide)),
    fun a ha => (htm a ha).trans (hum a), fun x hx => ?_, fun hp => sigRange_small p t (htval hp)⟩
  rw [htb x hx]; unfold MachineState.getByte; rw [hum]

end ShrincsGolfCandidate.M167_2832.Machine.SgPackSig2
