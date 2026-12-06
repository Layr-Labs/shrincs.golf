import ShrincsGolfCandidate.F5_2871.Machine.UnpackSigMerkle

/-!
# F5_2871 `unpack_sig` Phase 3 & Full Specification (`UnpackSigProof.lean`)

Proves:
- Shared Merkle byte/bit offset functions (`merkleByteOff`, `merkleBitOff`, `merkleCarryP`)
- `us_chain_loop` (`VF_CODE_unpack_sig[140..158]`, 136 chain nodes)
- `us_merkle_dispatch` (`[161..176]`) and `us_merkle_loop` (`[161..226]`, 41 Merkle nodes,
  both uncarried and carried `auth[l][0]` / `auth[3][7]` branches)
- `unpackSig_spec`: full RV64IM refinement of `VF_CODE_unpack_sig` (`sp = DATA_BASE`),
  returning `a0 = 0 ↔ (decodeSig raw).validTail` and establishing `SigInMem t (decodeSig raw)`.
-/

namespace ShrincsGolfCandidate.F5_2871.Machine.SigCodec

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 BigOperators
open ShrincsGolfCandidate.F5_2871.Requests
open ShrincsGolfCandidate.F5_2871.Digits
open ShrincsGolfCandidate.F5_2871.BgsCode
open ShrincsGolfCandidate.F5_2871.Spec
open ShrincsGolfCandidate.F5_2871.Wire
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Images
open ShrincsGolfCandidate.F5_2871.Machine.AutoLayout
open ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Machine.CommonSub

set_option maxRecDepth 8000
set_option exponentiation.threshold 4096
set_option linter.unusedSimpArgs false

/-! ### Joint tables, counters, tail validity -/

private theorem us_jointCol_eq_col (a b c : Nat) (ha : a < 32) (hb : b < 32) (hc : c < 32) :
    JointCode.jointCol a b c = JointNumerics.col a b c := by
  unfold JointCode.jointCol JointNumerics.col JointNumerics.W0 JointNumerics.W1 JointNumerics.W2 JointNumerics.W3
    JointNumerics.THETA
  simp only [ha, hb, hc, if_true, Spec.JOINT_THETA]

private theorem us_jointList_same : JointCode.jointList = JointNumerics.jointList := by
  unfold JointCode.jointList JointNumerics.jointList
  refine List.flatMap_congr fun a ha => List.flatMap_congr fun b hb => List.flatMap_congr fun c hc => ?_
  rw [List.mem_range] at ha hb hc
  rw [us_jointCol_eq_col a b c ha hb hc]

/-- Component `l` of a joint vector `(k0, k1, k2, k3)`. -/
def jcomp (k : Nat × Nat × Nat × Nat) (l : Nat) : Nat :=
  if l = 0 then k.1 else if l = 1 then k.2.1 else if l = 2 then k.2.2.1 else k.2.2.2

theorem jcomp_lt (j l : Nat) (hj : j < JOINT_NA) : jcomp (JointCode.jointUnrank j) l < 32 := by
  obtain ⟨h0, h1, h2, h3, -⟩ := (JointCode.mem_jointList_iff _).1 (JointCode.jointUnrank_mem j hj)
  unfold jcomp; split_ifs <;> omega

/-- JU entry `j`, byte `l` (at `JOINT_JU_BASE + 4 j + l`) is component `l` of `jointUnrank j`. -/
theorem ju_byte (s : MachineState) (hjt : F5d.JointAt s) (j l : Nat) (hj : j < JOINT_NA) (hl : l < 4) :
    s.getByte (BitVec.ofNat 64 (0xfb7a00 + 4 * j + l)) = BitVec.ofNat 8 (jcomp (JointCode.jointUnrank j) l) := by
  have hNA : JOINT_NA = 15290 := rfl
  rw [hNA] at hj
  have hi : 131072 + (4 * j + l) < JOINT_DATA_BYTES := by simp only [JOINT_DATA_BYTES]; omega
  have h := hjt _ hi
  have ha : DENSE_LO + (131072 + (4 * j + l)) = 0xfb7a00 + 4 * j + l := by rw [DENSE_LO_val]; omega
  rw [ha] at h; rw [h]
  have hjs : (JointNumerics.jsWords.flatMap fun w => leBytes 4 w).length = 131072 := by
    rw [length_flatMap_const _ _ 4 (fun w => leBytes_length 4 w), JointNumerics.jsWords_length]
  have hjul : (JointNumerics.juBytes.map fun b => BitVec.ofNat 8 b).length = 61160 := by
    rw [List.length_map, JointNumerics.juBytes_length]
  have hu : JointCover.unrank j = JointCode.jointUnrank j := by
    unfold JointCover.unrank JointCode.jointUnrank; rw [us_jointList_same]
  obtain ⟨e0, e1, e2, e3⟩ := JointCover.juBytes_get j (lt_of_lt_of_eq hj rfl)
  unfold jointData
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [List.length_append, hjs, hjul]; omega),
    List.getElem?_append_right (by rw [hjs]; omega), hjs, Nat.add_sub_cancel_left, List.getElem?_map, ← hu]
  interval_cases l <;> simp [e0, e1, e2, e3, jcomp]

private theorem zext_ofNat64 (w x : Nat) (hx : x < 2 ^ w) (hw : w ≤ 64) :
    (BitVec.ofNat w x).zeroExtend 64 = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq
  have h64 : x < 2 ^ 64 := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hw)
  simp [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt h64]

private theorem decodeSig_ctr (raw : Bytes SIG_BYTES) (l : Fin 4) :
    ((decodeSig raw).ht l).ctr.zeroExtend 64 =
      BitVec.ofNat 64 (jcomp (JointCode.jointUnrank (usMid raw / LABEL_D01 / LABEL_D23 % JOINT_NA)) l.val * 2 ^ 18 +
        ((usTop raw).extractLsb' (107 + 18 * l.val) 18).toNat) := by
  obtain ⟨h0, h1, h2, h3, -⟩ := (JointCode.mem_jointList_iff _).1
    (JointCode.jointUnrank_mem (usMid raw / LABEL_D01 / LABEL_D23 % JOINT_NA) (Nat.mod_lt _ (by decide)))
  rw [decodeSig_eq_sigFromNodes raw]
  rcases l with ⟨_ | _ | _ | _ | n, hl⟩
  · have hb := ((usTop raw).extractLsb' 107 18).isLt
    exact zext_ofNat64 23 _ (by omega) (by decide)
  · have hb := ((usTop raw).extractLsb' 125 18).isLt
    exact zext_ofNat64 23 _ (by omega) (by decide)
  · have hb := ((usTop raw).extractLsb' 143 18).isLt
    exact zext_ofNat64 23 _ (by omega) (by decide)
  · have hb := ((usTop raw).extractLsb' 161 18).isLt
    exact zext_ofNat64 22 _ (by omega) (by decide)
  · omega

private theorem decodeSig_salt (raw : Bytes SIG_BYTES) : (decodeSig raw).salt = (usTop raw).extractLsb' 10 97 := by
  rw [decodeSig_eq_sigFromNodes raw]; rfl

/-! ### Full `unpack_sig` Specification (`unpackSig_spec`) -/

/-- The 36-limb tail load reads bytes `2700..2843` of the 2844-byte buffer at `80`: the 143-byte
    signature tail and the byte after the 2843-byte signature. When that byte is zero,
    its 1152-bit value is the 1144-bit tail of `raw`. -/
private theorem tail1152_toNat_eq (s : MachineState) (raw : Bytes SIG_BYTES)
    (hraw : readBuffer s 80 SIG_BYTES = raw)
    (hpad : s.getByte (BitVec.ofNat 64 (80 + SIG_BYTES)) = 0#8) :
    ((readBuffer s 80 2844).extractLsb' 21600 1152).toNat = (raw.extractLsb' 21600 1144).toNat := by
  have hbv : (readBuffer s 80 2844).extractLsb' 21600 1152 =
      (raw.extractLsb' 21600 1144).setWidth 1152 := by
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hb, decide_true, Bool.true_and]
    rw [readBuffer_getLsbD s 80 2844 (21600 + b) (by omega)]
    by_cases h1144 : b < 1144
    · rw [← hraw, readBuffer_getLsbD s 80 SIG_BYTES (21600 + b) (by unfold SIG_BYTES; omega)]
      simp [h1144]
    · have hidx : (21600 + b) / 8 = SIG_BYTES := by unfold SIG_BYTES; omega
      rw [hidx, hpad]
      simp [h1144]
  have hlt : (raw.extractLsb' 21600 1144).toNat < 2 ^ 1152 :=
    lt_of_lt_of_le (raw.extractLsb' 21600 1144).isLt (Nat.pow_le_pow_right (by decide) (by decide))
  rw [hbv, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt]

def unpackSigClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

/-- The memory `unpack_sig` may write. -/
def usRanges : List (Nat × Nat) :=
  [(ADDR_SALT.toNat, ADDR_QT.toNat + 32),
   (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 128),
   (ADDR_TAIL.toNat, ADDR_TAIL.toNat + 288),
   (ADDR_NARR.toNat, ADDR_NARR.toNat + 32 * N_NODES),
   (US_SP_FRAME.toNat - 16, DATA_BASE.toNat)]

private theorem usRanges_out {a : Word} (ha : ∀ rng ∈ usRanges, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) :
    (a.toNat < 0x10a0 ∨ 0x1100 ≤ a.toNat) ∧ (a.toNat < 0x1800 ∨ 0x1880 ≤ a.toNat) ∧
    (a.toNat < 0x18c0 ∨ 0x19e0 ≤ a.toNat) ∧ (a.toNat < 0x2000 ∨ 0x2000 + 32 * 177 ≤ a.toNat) ∧
    (a.toNat < 0xfffb00 ∨ 0xfffb50 ≤ a.toNat) :=
  by
    simp only [usRanges, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      ADDR_SALT, ADDR_QT, ADDR_MIDBUF, ADDR_TAIL, ADDR_NARR, N_NODES, US_SP_FRAME, DATA_BASE, BitVec.toNat_ofNat] at ha
    obtain ⟨h0, h1, h2, h3, h4⟩ := ha
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

private theorem usRanges_al : ∀ rng ∈ usRanges, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by
  intro rng hrng; simp only [usRanges, List.mem_cons, List.not_mem_nil, or_false] at hrng
  rcases hrng with rfl | rfl | rfl | rfl | rfl <;> decide

/-- Bytes outside `usRanges` (the signature, the tables) are kept. -/
private theorem usRanges_byte {s t : MachineState} (h : MemEqOutside usRanges s t) (a : Nat) (ha1 : a < 0x10a0 ∨
    (0x2000 + 32 * 177 ≤ a ∧ a < 0xfffb00) ∨ (0xfffb50 ≤ a ∧ a < 2 ^ 64)) :
    t.getByte (BitVec.ofNat 64 a) = s.getByte (BitVec.ofNat 64 a) :=
  h.getByte usRanges_al _ (fun rng hrng => by
    have hlt : a < 2 ^ 64 := by omega
    simp only [usRanges, List.mem_cons, List.not_mem_nil, or_false] at hrng
    rw [bv_ofNat_toNat_of_lt hlt]
    rcases hrng with rfl | rfl | rfl | rfl | rfl <;>
      (simp only [ADDR_SALT, ADDR_QT, ADDR_MIDBUF, ADDR_TAIL, ADDR_NARR, N_NODES, US_SP_FRAME, DATA_BASE,
        BitVec.toNat_ofNat]; omega))

private theorem usRanges_raw {s t : MachineState} (h : MemEqOutside usRanges s t) (raw : Bytes SIG_BYTES)
    (hraw : readBuffer s 80 SIG_BYTES = raw) : readBuffer t 80 SIG_BYTES = raw := by
  rw [← hraw]; apply BitVec.eq_of_toNat_eq; rw [readBuffer_toNat, readBuffer_toNat]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.mp hk; unfold SIG_BYTES at hk'
  rw [usRanges_byte h (80 + k) (by omega)]

/-- Full RV64IM refinement of `unpack_sig` (`VF_CODE_unpack_sig` at `0x16c0#64`, `sp = DATA_BASE`, S 2843 tail).
    The 36-limb tail load also reads the byte after the 2843-byte signature (`hpad`: zero); the tail routine reads
    the `HT_PARAMS` field 11 words (`RodataAt`) and the JU table (`JointAt`). -/
theorem unpackSig_spec (s : MachineState) (hpc : s.pc = VF_US_BASE)
    (hsp : s.getReg .x2 = DATA_BASE) (raw : Bytes SIG_BYTES)
    (hraw : readBuffer s 80 SIG_BYTES = raw)
    (hpad : s.getByte (BitVec.ofNat 64 (80 + SIG_BYTES)) = 0#8)
    (hro : RodataAt s) (hjt : F5d.JointAt s) :
    ∃ st cyc t,
      st ≤ 43200 ∧ cyc ≤ 52400 ∧
      Steps verifyImage s st cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (if (decodeSig raw).validTail then 0#64 else 1#64) ∧
      ((decodeSig raw).validTail = true → SigInMem t (decodeSig raw)) ∧
      RegsPreserved unpackSigClob s t ∧
      MemEqOutside usRanges s t := by
  have htail_eq := tail1152_toNat_eq s raw hraw hpad
  obtain ⟨st1, cyc1, s1, hst1_le, hcyc1_le, hst1, hs1_2, hs1_sp0, hs1_sp8, hs1_sp16, hs1_sp24, hs1_sp32, hs1_sp40, hs1_sp48,
    hs1_pc, hs1_tl, hs1_q, hreg1, hmem1⟩ := us_phase1_tail s hpc hsp (readBuffer s 80 2844) rfl
  rw [htail_eq] at hs1_tl hs1_q
  have hR1 : MemEqOutside usRanges s s1 := hmem1.mono (fun a ha rng hrng => by
    obtain ⟨o0, o1, o2, o3, o4⟩ := usRanges_out ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl | rfl <;>
      (simp only [ADDR_TAIL, ADDR_NARR, N_NODES, US_SP_FRAME, DATA_BASE, BitVec.toNat_ofNat]; omega))
  have hval_eq : (decodeSig raw).validTail = decide ((raw.extractLsb' 21600 1144).toNat < TAIL_LIMIT) := rfl
  have hvalid_iff : (raw.extractLsb' 21600 1144).toNat < TAIL_LIMIT ↔
      usMid raw / LABEL_D01 / LABEL_D23 / JOINT_NA < 2 ^ TOP_BITS :=
    TailRadix.tail_valid_iff _
  have hMlt : usMid raw < 2 ^ 1152 :=
    lt_of_le_of_lt (Nat.div_le_self _ _)
      (lt_of_lt_of_le (raw.extractLsb' 21600 1144).isLt (Nat.pow_le_pow_right (by decide) (by decide)))
  have hjN : usMid raw / LABEL_D01 / LABEL_D23 % JOINT_NA < JOINT_NA := Nat.mod_lt _ (by decide)
  have hT1 : ∀ l : Fin 4, s1.getMem (DATA_BASE + BitVec.ofNat 64 (128 * l.val + 88)) = BitVec.ofNat 64 (htT l) :=
    fun l => by
      have hl := l.isLt
      rw [hmem1 _ (fun rng hrng => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
        rcases hrng with rfl | rfl | rfl <;>
          (right; simp only [ADDR_TAIL, ADDR_NARR, N_NODES, US_SP_FRAME, DATA_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
      simpa [htParamField, htT] using hro.htParam l ⟨11, by decide⟩
  have hju1 : ∀ l, l < 4 → s1.getByte (BitVec.ofNat 64 (0xfb7a00 + 4 * (usMid raw / LABEL_D01 / LABEL_D23 % JOINT_NA) + l)) =
      BitVec.ofNat 8 (jcomp (JointCode.jointUnrank (usMid raw / LABEL_D01 / LABEL_D23 % JOINT_NA)) l) := fun l hl => by
    have hjN' : usMid raw / LABEL_D01 / LABEL_D23 % JOINT_NA < 15290 := hjN
    rw [usRanges_byte hR1 _ (by omega)]
    exact ju_byte s hjt _ l hjN hl
  -- `us43_tail` `[51]`: joint index, labels, salt, counters, range check
  obtain ⟨st2, cyc2, s2, hst2_le, hcyc2_le, hst2, hs2_pc, hs2_1, hs2_2, hs2_10, hs2_valid, hreg2, hmem2⟩ :=
    us43_tail_spec s1 (usMid raw) hMlt (fun l => jcomp (JointCode.jointUnrank (usMid raw / LABEL_D01 / LABEL_D23 % JOINT_NA)) l)
      (fun l _ => lt_trans (jcomp_lt _ l hjN) (by decide)) hs1_pc hs1_2 hs1_tl hT1 hju1
  have hR2 : MemEqOutside usRanges s1 s2 := hmem2.mono (fun a ha rng hrng => by
    obtain ⟨o0, o1, o2, o3, o4⟩ := usRanges_out ha
    simp only [us43Ranges, List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl | rfl <;>
      (simp only [ADDR_TAIL, ADDR_SALT, ADDR_QT, US_SP_FRAME, BitVec.toNat_ofNat]; omega))
  have hR02 := hR1.trans hR2
  -- frame words (`US_SP_FRAME + 0..48`) are outside every write after phase 1
  have hframe : ∀ off : Nat, off ≤ 48 → ∀ x : MachineState,
      MemEqOutside [(ADDR_SALT.toNat, ADDR_QT.toNat + 32), (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 128),
        (ADDR_TAIL.toNat, ADDR_TAIL.toNat + 288), (ADDR_NARR.toNat, ADDR_NARR.toNat + 32 * N_NODES),
        (US_SP_FRAME.toNat - 16, US_SP_FRAME.toNat), (US_SP_FRAME.toNat + 56, DATA_BASE.toNat)] s1 x →
      x.getMem (US_SP_FRAME + BitVec.ofNat 64 off) = s1.getMem (US_SP_FRAME + BitVec.ofNat 64 off) :=
    fun off hoff x hx => hx _ (fun rng hrng => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [ADDR_SALT, ADDR_QT, ADDR_MIDBUF, ADDR_TAIL, ADDR_NARR, N_NODES, US_SP_FRAME, DATA_BASE,
          BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
  by_cases hval : (raw.extractLsb' 21600 1144).toNat < TAIL_LIMIT
  · -- Valid tail path
    have hvalT : (decodeSig raw).validTail = true := by rw [hval_eq]; exact decide_eq_true hval
    have htop := hvalid_iff.1 hval
    have hs2_10' : s2.getReg .x10 = 0#64 := by rw [hs2_10, if_pos htop]
    obtain ⟨hs2_21, hs2_salt0, hs2_salt1, hs2_salt2, hs2_ctrs, hs2_qt⟩ := hs2_valid htop
    have hraw2 : readBuffer s2 80 SIG_BYTES = raw := usRanges_raw hR02 raw hraw
    -- Mid copy `[52..139]`
    obtain ⟨st3, cyc3, s3, hst3_le, hcyc3_le, hst3, hs3_pc, hs3_mid, hs3_8, hs3_9, hs3_18, hs3_19, hs3_20, hreg3, hmem3⟩ :=
      us_phase2_mid s2 hs2_pc hs2_10' raw hraw2 ((usTop raw).extractLsb' 0 10) hs2_21
    have hR3 : MemEqOutside usRanges s2 s3 := hmem3.mono (fun a ha rng hrng => by
      obtain ⟨o0, o1, o2, o3, o4⟩ := usRanges_out ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
      subst hrng; simp only [ADDR_MIDBUF, BitVec.toNat_ofNat]; omega)
    have hraw3 : readBuffer s3 80 SIG_BYTES = raw := usRanges_raw hR3 raw hraw2
    -- Chain loop `[140..158]`
    obtain ⟨s4, hst4, hs4_pc, hs4_8, hs4_9, hs4_20, hs4_cnodes, hs4_q, hreg4, hmem4⟩ :=
      us_chain_loop raw (usAllMid raw) rfl N_CHAIN 0 (by decide) (by decide) s3 hs3_pc hraw3 hs3_mid
        (by rw [hs3_8]) (by rw [hs3_9]; simp) (by rw [hs3_18]) hs3_19 (by rw [hs3_20])
    have hR4 : MemEqOutside usRanges s3 s4 := hmem4.mono (fun a ha rng hrng => by
      obtain ⟨o0, o1, o2, o3, o4⟩ := usRanges_out ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
      subst hrng; simp only [ADDR_NARR, N_CHAIN, BitVec.toNat_ofNat]; omega)
    -- Merkle init `[159..160]`
    have hstMI := symRun_reloc usSymMInit usIndepMInit (usSub 159 2 usBlkMInit rfl (by decide)) s4 hs4_pc
      (by simp [Result.obligs, usSymMInit.res, Oblig.all])
    set s5 := usSymMInit.res.st.toState s4 (usSymMInit.res.pc.eval s4 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 159)) - 0x1000#64)) with hs5
    have hs5_pc : s5.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 161) := by
      rw [hs5, SymState.toState_pc]; simp only [usSymMInit.res, E.eval]; decide
    have hregMI : RegsPreserved [.x18, .x19] s4 s5 := SymState.regsPreserved (by decide) s4 _
    have hmemMI : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil usMemNilMInit s4 _
    have hR5 : MemEqOutside usRanges s4 s5 := fun a _ => hmemMI a
    have hs5_2 : s5.getReg .x2 = US_SP_FRAME := by
      rw [hregMI .x2 (by decide), hreg4 .x2 (by decide), hreg3 .x2 (by decide), hs2_2]
    have hraw5 : readBuffer s5 80 SIG_BYTES = raw := usRanges_raw (hR4.trans hR5) raw hraw3
    have hmid5 : MidBufHolds s5 ((usAllMid raw).zeroExtend 1024) := fun k hk => by
      have h1 : s5.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) = s4.getByte (ADDR_MIDBUF + BitVec.ofNat 64 k) := by
        unfold MachineState.getByte; rw [hmemMI]
      rw [h1, hmem4.getByte (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)
        (ADDR_MIDBUF + BitVec.ofNat 64 k) (fun rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng; left
          simp only [ADDR_MIDBUF, ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
      exact hs3_mid k hk
    have hqt5 : ∀ l : Fin 4, s5.getMem (ADDR_QT + BitVec.ofNat 64 (8 * l.val)) = BitVec.ofNat 64 (usQd raw l * htT l) :=
      fun l => by
        have hl := l.isLt
        rw [hmemMI, hmem4 _ (fun rng hrng => by
            simp only [List.mem_singleton] at hrng; subst hrng; left
            simp only [ADDR_QT, ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
          hmem3 _ (fun rng hrng => by
            simp only [List.mem_singleton] at hrng; subst hrng; left
            simp only [ADDR_QT, ADDR_MIDBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
        exact hs2_qt l
    -- Merkle loop `[161..226]`
    obtain ⟨st6, s6, hst6_le, hst6, hs6_pc, hs6_mnodes, hs6_q, hreg6, hmem6⟩ :=
      us_merkle_loop raw (usAllMid raw) rfl N_MERKLE 0 (by decide) (by decide) s5 hs5_pc hs5_2 hraw5 hmid5
        (by rw [hregMI .x8 (by decide), hs4_8]; rfl)
        (by rw [hregMI .x9 (by decide), hs4_9])
        (by rw [hs5, SymState.toState_getReg]; simp [usSymMInit.res, RegFile.get, E.eval])
        (by rw [hs5, SymState.toState_getReg]; simp [usSymMInit.res, RegFile.get, E.eval, N_MERKLE])
        (by rw [hregMI .x20 (by decide), hs4_20]; rfl) hqt5
    have hR6 : MemEqOutside usRanges s5 s6 := hmem6.mono (fun a ha rng hrng => by
      obtain ⟨o0, o1, o2, o3, o4⟩ := usRanges_out ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl <;>
        (simp only [ADDR_NARR, N_CHAIN, N_NODES, US_SP_FRAME, DATA_BASE, BitVec.toNat_ofNat]; omega))
    -- Valid exit `[227..228]` + epilogue `[230..238]`
    have hstVD := symRun_reloc usSymValidDone usIndepValidDone (usSub 227 2 usBlkValidDone rfl (by decide)) s6 hs6_pc
      (by simp [Result.obligs, usSymValidDone.res, Oblig.all])
    set s7 := usSymValidDone.res.st.toState s6 (usSymValidDone.res.pc.eval s6 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 227)) - 0x1000#64)) with hs7
    have hs7_pc : s7.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 230) := by
      rw [hs7, SymState.toState_pc]; simp only [usSymValidDone.res, E.eval]; decide
    have hregVD : RegsPreserved [.x10] s6 s7 := SymState.regsPreserved (by decide) s6 _
    have hmemVD : ∀ a, s7.getMem a = s6.getMem a := SymState.memEq_of_nil usMemNilValidDone s6 _
    have hs7_2 : s7.getReg .x2 = US_SP_FRAME := by rw [hregVD .x2 (by decide), hreg6 .x2 (by decide), hs5_2]
    obtain ⟨t, hstEp, htpc, ht1, ht2, ht8, ht9, ht18, ht19, ht20, ht21, hregEp, hmemEp⟩ :=
      us_epilogue s7 hs7_pc hs7_2
    have hRt : MemEqOutside usRanges s6 t := fun a _ => by rw [hmemEp, hmemVD]
    have hR2t : MemEqOutside usRanges s2 t := ((((hR3.trans hR4).trans hR5).trans hR6).trans hRt)
    -- frame words
    have hmem1t_sp : ∀ off : Nat, off ≤ 48 → t.getMem (US_SP_FRAME + BitVec.ofNat 64 off) = s1.getMem (US_SP_FRAME + BitVec.ofNat 64 off) :=
      fun off hoff => by
        have hx : MemEqOutside [(ADDR_SALT.toNat, ADDR_QT.toNat + 32), (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 128),
            (ADDR_TAIL.toNat, ADDR_TAIL.toNat + 288), (ADDR_NARR.toNat, ADDR_NARR.toNat + 32 * N_NODES),
            (US_SP_FRAME.toNat - 16, US_SP_FRAME.toNat), (US_SP_FRAME.toNat + 56, DATA_BASE.toNat)] s1 t := fun a ha => by
          have g0 := ha (ADDR_SALT.toNat, ADDR_QT.toNat + 32) (by simp)
          have g1 := ha (ADDR_MIDBUF.toNat, ADDR_MIDBUF.toNat + 128) (by simp)
          have g2 := ha (ADDR_TAIL.toNat, ADDR_TAIL.toNat + 288) (by simp)
          have g3 := ha (ADDR_NARR.toNat, ADDR_NARR.toNat + 32 * N_NODES) (by simp)
          have g4 := ha (US_SP_FRAME.toNat - 16, US_SP_FRAME.toNat) (by simp)
          have g5 := ha (US_SP_FRAME.toNat + 56, DATA_BASE.toNat) (by simp)
          simp only [ADDR_SALT, ADDR_QT, ADDR_MIDBUF, ADDR_TAIL, ADDR_NARR, N_NODES, US_SP_FRAME, DATA_BASE,
            BitVec.toNat_ofNat] at g0 g1 g2 g3 g4 g5
          rw [hmemEp, hmemVD,
            hmem6 a (fun rng hrng => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
              rcases hrng with rfl | rfl <;>
                (simp only [ADDR_NARR, N_CHAIN, N_NODES, US_SP_FRAME, DATA_BASE, BitVec.toNat_ofNat]; omega)),
            hmemMI,
            hmem4 a (fun rng hrng => by
              simp only [List.mem_singleton] at hrng; subst hrng
              simp only [ADDR_NARR, N_CHAIN, BitVec.toNat_ofNat]; omega),
            hmem3 a (fun rng hrng => by
              simp only [List.mem_singleton] at hrng; subst hrng
              simp only [ADDR_MIDBUF, BitVec.toNat_ofNat]; omega),
            hmem2 a (fun rng hrng => by
              simp only [us43Ranges, List.mem_cons, List.not_mem_nil, or_false] at hrng
              rcases hrng with rfl | rfl | rfl <;>
                (simp only [ADDR_TAIL, ADDR_SALT, ADDR_QT, US_SP_FRAME, BitVec.toNat_ofNat]; omega))]
        exact hframe off hoff t hx
    -- salt / counters (below `ADDR_QT + 32`) are kept after the tail routine
    have hmem2t_sc : ∀ a : Word, a.toNat < ADDR_QT.toNat + 32 → t.getMem a = s2.getMem a := fun a ha => by
      simp only [ADDR_QT, BitVec.toNat_ofNat] at ha
      rw [hmemEp, hmemVD,
        hmem6 a (fun rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl <;> (simp only [ADDR_SALT, ADDR_CTRS, ADDR_QT, ADDR_MIDBUF, ADDR_TAIL, ADDR_NARR, N_CHAIN, N_NODES, US_SP_FRAME, DATA_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)),
        hmemMI,
        hmem4 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simp only [ADDR_SALT, ADDR_CTRS, ADDR_QT, ADDR_MIDBUF, ADDR_TAIL, ADDR_NARR, N_CHAIN, N_NODES, US_SP_FRAME, DATA_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
        hmem3 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simp only [ADDR_SALT, ADDR_CTRS, ADDR_QT, ADDR_MIDBUF, ADDR_TAIL, ADDR_NARR, N_CHAIN, N_NODES, US_SP_FRAME, DATA_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
    -- quint slots come from phase 1
    have hq_t : ∀ k : Fin N_NODES, t.getMem (ADDR_NARR + BitVec.ofNat 64 (32 * k.val + 16)) =
        BitVec.ofNat 64 ((((raw.extractLsb' 21600 1144).toNat % 35 ^ N_QUINTS) / 35 ^ k.val) % 35) := fun k => by
      have hk := k.isLt; unfold N_NODES at hk
      rw [hmemEp, hmemVD, hs6_q k, hmemMI, hs4_q k,
        hmem3 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; simp only [ADDR_SALT, ADDR_CTRS, ADDR_QT, ADDR_MIDBUF, ADDR_TAIL, ADDR_NARR, N_CHAIN, N_NODES, US_SP_FRAME, DATA_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
        hmem2 _ (fun rng hrng => by
          simp only [us43Ranges, List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl | rfl <;> (simp only [ADDR_SALT, ADDR_CTRS, ADDR_QT, ADDR_MIDBUF, ADDR_TAIL, ADDR_NARR, N_CHAIN, N_NODES, US_SP_FRAME, DATA_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)),
        hs1_q k]
    refine ⟨_, _, t,
      by simp only [usSymMInit.res, usSymValidDone.res, N_CHAIN, N_MERKLE] at hst6_le ⊢; omega,
      by simp only [usSymMInit.res, usSymValidDone.res, N_CHAIN, N_MERKLE] at hst6_le ⊢; omega,
      ((((((hst1.trans hst2).trans hst3).trans hst4).trans hstMI).trans hst6).trans hstVD).trans hstEp,
      by have h0 := hmem1t_sp 0 (by decide); simp only [BitVec.add_zero] at h0; rw [htpc, ← hmemEp, h0, hs1_sp0],
      by rw [hvalT, if_pos rfl, hregEp .x10 (by decide), hs7, SymState.toState_getReg]; simp [usSymValidDone.res, RegFile.get, E.eval],
      ?_, ?_, hR02.trans hR2t⟩
    · intro _
      refine ⟨?_, ?_,
        by rw [hmem2t_sc ADDR_SALT (by decide), hs2_salt0, decodeSig_salt, usTop],
        by rw [hmem2t_sc (ADDR_SALT + 8#64) (by decide), hs2_salt1, decodeSig_salt, usTop],
        by rw [hmem2t_sc (ADDR_SALT + 16#64) (by decide), hs2_salt2],
        fun l => by
          rw [hmem2t_sc _ (by have := l.isLt; simp only [ADDR_SALT, ADDR_CTRS, ADDR_QT, ADDR_MIDBUF, ADDR_TAIL, ADDR_NARR, N_CHAIN, N_NODES, US_SP_FRAME, DATA_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega), hs2_ctrs l, decodeSig_ctr raw l, usTop]⟩
      · intro i
        have hi := i.isLt; unfold N_CHAIN at hi
        have hcn := hs4_cnodes i (Nat.zero_le _)
        refine ⟨?_, ?_, ?_⟩
        · rw [hmemEp, hmemVD, hmem6 _ (fun rng hrng => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
              rcases hrng with rfl | rfl <;> (simp only [ADDR_SALT, ADDR_CTRS, ADDR_QT, ADDR_MIDBUF, ADDR_TAIL, ADDR_NARR, N_CHAIN, N_NODES, US_SP_FRAME, DATA_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)),
            hmemMI, hcn.1]
        · rw [hmemEp, hmemVD, hmem6 _ (fun rng hrng => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
              rcases hrng with rfl | rfl <;> (simp only [ADDR_SALT, ADDR_CTRS, ADDR_QT, ADDR_MIDBUF, ADDR_TAIL, ADDR_NARR, N_CHAIN, N_NODES, US_SP_FRAME, DATA_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)),
            hmemMI, hcn.2]
        · rw [hq_t ⟨i.val, by unfold N_NODES; omega⟩]
          unfold quint64; rw [decodeSig_eq_sigFromNodes raw, sigChainNode_sigFromNodes]; rfl
      · intro j
        have hj := j.isLt; unfold N_MERKLE at hj
        have hmn := hs6_mnodes j (Nat.zero_le _)
        refine ⟨by rw [hmemEp, hmemVD, hmn.1], by rw [hmemEp, hmemVD, hmn.2], ?_⟩
        rw [hq_t ⟨N_CHAIN + j.val, by unfold N_CHAIN N_NODES; omega⟩]
        rw [sigMerkleNode_decodeSig_q raw j]; rfl
    · intro r hr
      by_cases h1 : r = .x1
      · subst h1; have h0 := hmem1t_sp 0 (by decide); simp only [BitVec.add_zero] at h0; rw [ht1, ← hmemEp, h0, hs1_sp0]
      by_cases h2 : r = .x2
      · subst h2; rw [ht2, hsp]
      by_cases h8 : r = .x8
      · subst h8; rw [ht8, ← hmemEp, hmem1t_sp 8 (by decide), hs1_sp8]
      by_cases h9 : r = .x9
      · subst h9; rw [ht9, ← hmemEp, hmem1t_sp 16 (by decide), hs1_sp16]
      by_cases h18 : r = .x18
      · subst h18; rw [ht18, ← hmemEp, hmem1t_sp 24 (by decide), hs1_sp24]
      by_cases h19 : r = .x19
      · subst h19; rw [ht19, ← hmemEp, hmem1t_sp 32 (by decide), hs1_sp32]
      by_cases h20 : r = .x20
      · subst h20; rw [ht20, ← hmemEp, hmem1t_sp 40 (by decide), hs1_sp40]
      by_cases h21 : r = .x21
      · subst h21; rw [ht21, ← hmemEp, hmem1t_sp 48 (by decide), hs1_sp48]
      have hr' : r ∉ [.x1, .x2, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x14, .x15, .x16, .x17, .x18, .x19, .x20, .x21,
          .x28, .x29, .x30, .x31] := by
        revert h1 h2 h8 h9 h18 h19 h20 h21 hr; cases r <;> decide
      rw [hregEp r (fun hm => hr' (reg_mem_of_subset rfl hm)),
        hregVD r (fun hm => hr' (reg_mem_of_subset rfl hm)),
        hreg6 r (fun hm => hr' (reg_mem_of_subset rfl hm)),
        hregMI r (fun hm => hr' (reg_mem_of_subset rfl hm)),
        hreg4 r (fun hm => hr' (reg_mem_of_subset rfl hm)),
        hreg3 r (fun hm => hr' (reg_mem_of_subset rfl hm)),
        hreg2 r (fun hm => hr' (reg_mem_of_subset rfl hm)),
        hreg1 r (fun hm => hr' (reg_mem_of_subset rfl hm))]
  · -- Invalid tail path (`[52]` → `[229]` + epilogue)
    have hvalF : (decodeSig raw).validTail = false := by rw [hval_eq]; exact decide_eq_false hval
    have htopF : ¬ usMid raw / LABEL_D01 / LABEL_D23 / JOINT_NA < 2 ^ TOP_BITS := fun h => hval (hvalid_iff.2 h)
    have hs2_10' : s2.getReg .x10 ≠ 0#64 := by rw [hs2_10, if_neg htopF]; decide
    have hstI := us_invalid52 s2 hs2_pc hs2_10'
    set s3 := s2.setPC (VF_US_BASE + BitVec.ofNat 64 (4 * 229)) with hs3
    have hs3_pc : s3.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 229) := rfl
    have hstID := symRun_reloc usSymInvalidDone usIndepInvalidDone (usSub 229 1 usBlkInvalidDone rfl (by decide)) s3 hs3_pc
      (by simp [Result.obligs, usSymInvalidDone.res, Oblig.all])
    set s4 := usSymInvalidDone.res.st.toState s3 (usSymInvalidDone.res.pc.eval s3 + ((VF_US_BASE + BitVec.ofNat 64 (4 * 229)) - 0x1000#64)) with hs4
    have hs4_pc : s4.pc = VF_US_BASE + BitVec.ofNat 64 (4 * 230) := by
      rw [hs4, SymState.toState_pc]; simp only [usSymInvalidDone.res, E.eval]; decide
    have hregID : RegsPreserved [.x10] s3 s4 := SymState.regsPreserved (by decide) s3 _
    have hmemID : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil usMemNilInvalidDone s3 _
    have hs4_2 : s4.getReg .x2 = US_SP_FRAME := by rw [hregID .x2 (by decide), hs3, MachineState.getReg_setPC, hs2_2]
    obtain ⟨t, hstEp, htpc, ht1, ht2, ht8, ht9, ht18, ht19, ht20, ht21, hregEp, hmemEp⟩ := us_epilogue s4 hs4_pc hs4_2
    have hmemS : ∀ a, t.getMem a = s2.getMem a := fun a => by rw [hmemEp, hmemID, hs3, MachineState.getMem_setPC]
    have hsp2 : ∀ off : Nat, off ≤ 48 → t.getMem (US_SP_FRAME + BitVec.ofNat 64 off) = s1.getMem (US_SP_FRAME + BitVec.ofNat 64 off) :=
      fun off hoff => by
        rw [hmemS, hmem2 _ (fun rng hrng => by
          simp only [us43Ranges, List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl | rfl <;> (simp only [ADDR_SALT, ADDR_CTRS, ADDR_QT, ADDR_MIDBUF, ADDR_TAIL, ADDR_NARR, N_CHAIN, N_NODES, US_SP_FRAME, DATA_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
    have hsp0 : t.getMem US_SP_FRAME = s.getReg .x1 := by
      have h0 := hsp2 0 (by decide); simp only [BitVec.add_zero] at h0; rw [h0, hs1_sp0]
    refine ⟨_, _, t,
      by simp only [usSymInvalidDone.res]; omega,
      by simp only [usSymInvalidDone.res]; omega,
      (((hst1.trans hst2).trans hstI).trans hstID).trans hstEp,
      by rw [htpc, ← hmemEp, hsp0],
      by rw [hvalF]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hregEp .x10 (by decide), hs4, SymState.toState_getReg]; simp [usSymInvalidDone.res, RegFile.get, E.eval],
      (fun h => by rw [hvalF] at h; cases h), ?_, hR02.trans (fun a _ => hmemS a)⟩
    intro r hr
    by_cases h1 : r = .x1
    · subst h1; rw [ht1, ← hmemEp, hsp0]
    by_cases h2 : r = .x2
    · subst h2; rw [ht2, hsp]
    by_cases h8 : r = .x8
    · subst h8; rw [ht8, ← hmemEp, hsp2 8 (by decide), hs1_sp8]
    by_cases h9 : r = .x9
    · subst h9; rw [ht9, ← hmemEp, hsp2 16 (by decide), hs1_sp16]
    by_cases h18 : r = .x18
    · subst h18; rw [ht18, ← hmemEp, hsp2 24 (by decide), hs1_sp24]
    by_cases h19 : r = .x19
    · subst h19; rw [ht19, ← hmemEp, hsp2 32 (by decide), hs1_sp32]
    by_cases h20 : r = .x20
    · subst h20; rw [ht20, ← hmemEp, hsp2 40 (by decide), hs1_sp40]
    by_cases h21 : r = .x21
    · subst h21; rw [ht21, ← hmemEp, hsp2 48 (by decide), hs1_sp48]
    have hr' : r ∉ [.x1, .x2, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x14, .x15, .x16, .x17, .x18, .x19, .x20, .x21,
        .x28, .x29, .x30, .x31] := by
      revert h1 h2 h8 h9 h18 h19 h20 h21 hr; cases r <;> decide
    rw [hregEp r (fun hm => hr' (reg_mem_of_subset rfl hm)),
      hregID r (fun hm => hr' (reg_mem_of_subset rfl hm)), hs3, MachineState.getReg_setPC,
      hreg2 r (fun hm => hr' (reg_mem_of_subset rfl hm)),
      hreg1 r (fun hm => hr' (reg_mem_of_subset rfl hm))]

end ShrincsGolfCandidate.F5_2871.Machine.SigCodec
