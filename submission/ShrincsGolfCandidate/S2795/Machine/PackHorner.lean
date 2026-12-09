import ShrincsGolfCandidate.S2795.Machine.PackBase

/-! # `pack_sig`: the mixed-radix number (`CODE_pack_sig[150..179]`) -/

namespace ShrincsGolfCandidate.S2795.Machine.PackSig

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.CodecBits ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.LeafByteSpecs
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### The number from digit `k` on -/

def tailVal (p : ParsedSig) (k : Nat) : Nat := FracCodec.encode (smallRad.drop k) ((smallDigits p).drop k)

theorem smallDigits_lt_rad {p : ParsedSig} (hp : Encodable p) (k : Nat) (hk : k < 180) : (smallDigits p).getD k 0 < smallRad.getD k 0 := by
  have h := (FracCodec.valid_iff_getD smallRad (smallDigits p)).mp (valid_smallDigits hp)
  exact h.2 k (by rw [smallDigits_length]; exact hk)

theorem tailVal_step (p : ParsedSig) (k : Nat) (hk : k < 180) : tailVal p k = (smallDigits p).getD k 0 + smallRad.getD k 0 * tailVal p (k + 1) := by
  have hrl : k < smallRad.length := by rw [smallRad_length]; exact hk
  have hxl : k < (smallDigits p).length := by rw [smallDigits_length]; exact hk
  unfold tailVal
  rw [List.drop_eq_getElem_cons hrl, List.drop_eq_getElem_cons hxl, FracCodec.encode_cons, List.getD_eq_getElem _ _ hrl, List.getD_eq_getElem _ _ hxl]

theorem tailVal_180 (p : ParsedSig) : tailVal p 180 = 0 := by
  unfold tailVal; rw [List.drop_eq_nil_of_le (by rw [smallRad_length]), FracCodec.encode_nil_left]

theorem tailVal_lt {p : ParsedSig} (hp : Encodable p) : ∀ k, k ≤ 180 → tailVal p k < 2 ^ (32 * 44) := by
  have h0 : tailVal p 0 < 2 ^ (32 * 44) :=
    lt_of_lt_of_le (lt_of_lt_of_le (FracCodec.encode_lt (valid_smallDigits hp)) smallRad_prod) (Nat.pow_le_pow_right (by decide) (by decide))
  intro k
  induction k with
  | zero => exact fun _ => h0
  | succ k ih =>
    intro hk
    refine lt_of_le_of_lt ?_ (ih (by omega))
    have hr := smallDigits_lt_rad hp k (by omega)
    rw [tailVal_step p k (by omega)]
    exact le_trans (Nat.le_mul_of_pos_left _ (by omega)) (Nat.le_add_left _ _)

/-- Base radix (positions 0 and 1) of triple `j` (digits `12 + 3 j` to `14 + 3 j`). -/
def triR (j : Nat) : Nat := if 45 ≤ j then 70 else 140
/-- Third radix (position 2) of triple `j`. -/
def triR2 (j : Nat) : Nat := if 44 ≤ j then 70 else 140
theorem rad_tri0 : ∀ j < 56, smallRad.getD (12 + 3 * j) 0 = triR j := by decide +kernel
theorem rad_tri1 : ∀ j < 56, smallRad.getD (12 + 3 * j + 1) 0 = triR j := by decide +kernel
theorem rad_tri2 : ∀ j < 56, smallRad.getD (12 + 3 * j + 2) 0 = triR2 j := by decide +kernel
theorem rad_head_le : ∀ k < 12, smallRad.getD k 0 ≤ 2 ^ 32 := by decide +kernel

/-! ### Blocks -/

private def tA : List (BitVec 32) := (CODE_pack_sig.drop 152).take 3
private def tB : List (BitVec 32) := (CODE_pack_sig.drop 155).take 1
private def tC : List (BitVec 32) := (CODE_pack_sig.drop 156).take 9
private def tD : List (BitVec 32) := (CODE_pack_sig.drop 166).take 3
private def tI : List (BitVec 32) := (CODE_pack_sig.drop 150).take 2
private def hI : List (BitVec 32) := (CODE_pack_sig.drop 169).take 3
private def hA : List (BitVec 32) := (CODE_pack_sig.drop 172).take 5
private def hD : List (BitVec 32) := (CODE_pack_sig.drop 178).take 2
shrincs_block tASym := symRun {} tA 0x1000#64 10
shrincs_block tBSym := symRun {} tB 0x1000#64 10
shrincs_block tCSym := symRun {} tC 0x1000#64 20
shrincs_block tDSym := symRun {} tD 0x1000#64 10
shrincs_block tISym := symRun {} tI 0x1000#64 10
shrincs_block hISym := symRun {} hI 0x1000#64 10
shrincs_block hASym := symRun {} hA 0x1000#64 10
shrincs_block hDSym := symRun {} hD 0x1000#64 10
private theorem tAi : allPcIndep tA = true := rfl
private theorem tBi : allPcIndep tB = true := rfl
private theorem tCi : allPcIndep tC = true := rfl
private theorem tDi : allPcIndep tD = true := rfl
private theorem tIi : allPcIndep tI = true := rfl
private theorem hIi : allPcIndep hI = true := rfl
private theorem hAi : allPcIndep hA = true := rfl
private theorem hDi : allPcIndep hD = true := rfl
shrincs_block tmASym := symRun {} (CODE_sg_tri_muladd.take 2) SG_PC_tri_muladd 5
shrincs_block tmBSym := symRun {} ((CODE_sg_tri_muladd.drop 2).take 2) (SG_PC_tri_muladd + 8#64) 5
shrincs_block tmCSym := symRun {} ((CODE_sg_tri_muladd.drop 3).take 1) (SG_PC_tri_muladd + 12#64) 5

/-- Call `sg_tri_muladd` at `CODE_pack_sig[165]`: shifts `a0` right by 1 for triple 44, then tail-calls `muladd_limbs32`. -/
private theorem ps_call_tri_muladd
    (j carry : Nat) (hj : j < 56) (ls : List Nat) (hcarry : carry < 2 ^ 32)
    (hfit : FracCodec.ofLimbs ls * (triR j * triR j * triR2 j) + carry < 2 ^ (32 * 44))
    (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 165))
    (h9 : s.getReg .x9 = BitVec.ofNat 64 j)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 (triR j * triR j * triR j))
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 carry)
    (hls : LimbsAt s ls) :
    ∃ (ls' : List Nat) (t : MachineState) (k c : Nat),
      k ≤ 407 ∧ c ≤ 539 ∧ Steps signImage s k c t ∧
      t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 166) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x28, .x29] s t ∧
      MemEqOutside [(0x1800, 0x1960)] s t ∧
      LimbsAt t ls' ∧
      FracCodec.ofLimbs ls' = FracCodec.ofLimbs ls * (triR j * triR j * triR2 j) + carry := by
  obtain ⟨s1, hjal, hs1pc, hs1r, hs1m, hra⟩ := pk_call codeAt_SG_pack_sig 165 0x0f0000ef#32 0x0f0#21 SG_PC_tri_muladd rfl rfl (by decide) s hpc
  have s1_9 : s1.getReg .x9 = BitVec.ofNat 64 j := (hs1r .x9 (by decide)).trans h9
  have s1_10 : s1.getReg .x10 = BitVec.ofNat 64 (triR j * triR j * triR j) := (hs1r .x10 (by decide)).trans ha0
  have s1_11 : s1.getReg .x11 = BitVec.ofNat 64 carry := (hs1r .x11 (by decide)).trans ha1
  have hA := symRun_sound tmASym (CodeAt.sub codeAt_SG_tri_muladd 0 2 (by decide)) s1 hs1pc (by trivial)
  set s2 := tmASym.res.toState s1 with hs2
  have s2r : RegsPreserved [.x5] s1 s2 := SymState.regsPreserved (by decide) s1 _
  have s2m : ∀ a, s2.getMem a = s1.getMem a := fun _ => rfl
  have hmid : ∃ s3 k0, k0 ≤ 4 ∧ Steps signImage s1 k0 k0 s3 ∧ s3.pc = SG_PC_muladd_limbs32 ∧
      RegsPreserved [.x5, .x10] s1 s3 ∧ (∀ a, s3.getMem a = s1.getMem a) ∧
      s3.getReg .x10 = BitVec.ofNat 64 (triR j * triR j * triR2 j) := by
    by_cases h44 : j = 44
    · subst h44
      have s2p : s2.pc = SG_PC_tri_muladd + 8#64 := by
        simp only [s2, Result.toState_pc, tmASym.res, E.eval, CmpOp.eval, s1_9]; rfl
      have hB := symRun_sound tmBSym (CodeAt.sub codeAt_SG_tri_muladd 2 2 (by decide)) s2 s2p (by trivial)
      refine ⟨tmBSym.res.toState s2, _, by dsimp only [tmASym.res, tmBSym.res]; omega, hA.trans hB, rfl,
        (s2r.pkWeaken (by decide)).pkComp ((SymState.regsPreserved (clob := [.x10]) (by decide) s2 _).pkWeaken (by decide)),
        fun a => s2m a, ?_⟩
      simp only [Result.toState_getReg, tmBSym.res, RegFile.get, E.eval, BinOp.eval, s2r .x10 (by decide), s1_10]; decide
    · have hne : (BitVec.ofNat 64 j == 44#64) = false := by
        rw [beq_eq_false_iff_ne]; intro e
        have := congrArg BitVec.toNat e
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact h44 this
      have s2p : s2.pc = SG_PC_tri_muladd + 12#64 := by
        simp only [s2, Result.toState_pc, tmASym.res, E.eval, CmpOp.eval, s1_9, bne, hne]; rfl
      have hC := symRun_sound tmCSym (CodeAt.sub codeAt_SG_tri_muladd 3 1 (by decide)) s2 s2p (by trivial)
      have hreq : triR2 j = triR j := by unfold triR triR2; split_ifs <;> omega
      refine ⟨tmCSym.res.toState s2, _, by dsimp only [tmASym.res, tmCSym.res]; omega, hA.trans hC, rfl,
        (s2r.pkWeaken (by decide)).pkComp ((SymState.regsPreserved (clob := []) (by decide) s2 _).pkWeaken (by decide)),
        fun a => s2m a, ?_⟩
      rw [hreq, show (tmCSym.res.toState s2).getReg .x10 = s2.getReg .x10 from rfl, s2r .x10 (by decide), s1_10]
  obtain ⟨s3, k0, hk0, hst0, hs3pc, hs3r, hs3m, hs3_10⟩ := hmid
  have hD : triR j * triR j * triR2 j ≤ 2 ^ 32 := by unfold triR triR2; split_ifs <;> decide
  obtain ⟨t, hst, htpc, htpr, htm, htls⟩ := muladdLimbs32_spec codeAt_SG_muladd_limbs32 (triR j * triR j * triR2 j) carry ls hD hcarry s3 hs3pc
    hs3_10 ((hs3r .x11 (by decide)).trans s1_11) (hls.of_memEq (fun a => (hs3m a).trans (hs1m a)))
  have hsp := FracCodec.mulAddLimbs32_spec (triR j * triR j * triR2 j) ls carry
  rw [hls.1] at hsp
  have hc0 : (FracCodec.mulAddLimbs32 (triR j * triR j * triR2 j) ls carry).2 = 0 := by
    by_contra hne
    have hge : 2 ^ (32 * 44) ≤ 2 ^ (32 * 44) * (FracCodec.mulAddLimbs32 (triR j * triR j * triR2 j) ls carry).2 :=
      Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hne)
    omega
  rw [hc0, Nat.mul_zero, Nat.add_zero] at hsp
  refine ⟨(FracCodec.mulAddLimbs32 (triR j * triR j * triR2 j) ls carry).1, t, _, _, by omega, by omega,
    (hjal.trans hst0).trans hst, by rw [htpc, hs3r .x1 (by decide), hra], fun r hr => ?_,
    fun a ha => (htm a ha).trans ((hs3m a).trans (hs1m a)), htls, hsp⟩
  rw [htpr r (fun h => hr (by revert h; cases r <;> decide)), hs3r r (fun h => hr (by revert h; cases r <;> decide)),
    hs1r r (fun h => hr (h ▸ List.mem_cons_self ..))]

/-- Head of a pass: the radix. -/
private theorem tri_rad (j : Nat) (hj : j < 56) (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 152))
    (h9 : s.getReg .x9 = BitVec.ofNat 64 j) :
    ∃ t k, k ≤ 4 ∧ Steps signImage s k k t ∧ t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 156) ∧ t.getReg .x6 = BitVec.ofNat 64 (triR j) ∧
      RegsPreserved [.x5, .x6] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have s1 := symRun_reloc tASym tAi (CodeAt.sub codeAt_SG_pack_sig 152 3 (by decide)) s hpc (by trivial)
  set u := tASym.res.st.toState s _ with hu
  have ur : RegsPreserved [.x5, .x6] s u := regsPreserved_of_sym rfl s _
  have um : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  by_cases h : 45 ≤ j
  · refine ⟨u, _, by decide, s1, ?_, ?_, ur, um⟩
    · rw [hu, SymState.toState_pc]; dsimp only [tASym.res]
      rw [pkIte_true (by dsimp only [CmpOp.eval, E.eval]; rw [h9, bv_uge_eq, show (BitVec.ofNat 64 j).toNat = j from bv_ofNat_toNat_of_lt (by omega)]; exact decide_eq_true h)]
      dsimp only [E.eval]; exact bv_reloc_off _ _ _ _ rfl
    · rw [hu, SymState.toState_getReg, triR, if_pos h]; rfl
  · have up : u.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 155) := by
      rw [hu, SymState.toState_pc]; dsimp only [tASym.res]
      rw [pkIte_false (by dsimp only [CmpOp.eval, E.eval]; rw [h9, bv_uge_eq, show (BitVec.ofNat 64 j).toNat = j from bv_ofNat_toNat_of_lt (by omega)]; exact decide_eq_false h)]
      dsimp only [E.eval]; exact bv_reloc_off _ _ _ _ rfl
    have s2 := symRun_reloc tBSym tBi (CodeAt.sub codeAt_SG_pack_sig 155 1 (by decide)) u up (by trivial)
    refine ⟨_, _, by decide, s1.trans s2, ?_, ?_, ur.pkComp (regsPreserved_of_sym rfl u _), fun a => (SymState.memEq_of_nil rfl u _ a).trans (um a)⟩
    · rw [SymState.toState_pc]; dsimp only [tBSym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
    · rw [SymState.toState_getReg, triR, if_neg h]; rfl

/-- One pass of `ps_tri`: three digits. -/
private theorem tri_step (p : ParsedSig) (hp : Encodable p) (j : Nat) (hj : j < 56) (ls : List Nat) (s : MachineState)
    (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 152)) (hdg : SmallDigsAt s p) (hls : LimbsAt s ls)
    (hval : FracCodec.ofLimbs ls = tailVal p (12 + 3 * (j + 1))) (h9 : s.getReg .x9 = BitVec.ofNat 64 j)
    (h18 : s.getReg .x18 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (12 + 3 * j))) :
    ∃ ls' t k c, k ≤ 424 ∧ c ≤ 580 ∧ Steps signImage s k c t ∧ t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * (if 0 < j then 152 else 169)) ∧
      t.getReg .x9 = BitVec.ofNat 64 j + 0xffffffffffffffff#64 ∧ t.getReg .x18 = s.getReg .x18 + 0xffffffffffffffe8#64 ∧
      RegsPreserved (.x9 :: .x18 :: callerClob) s t ∧ MemEqOutside [(0x1800, 0x1960)] s t ∧
      LimbsAt t ls' ∧ FracCodec.ofLimbs ls' = tailVal p (12 + 3 * j) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  obtain ⟨u, k0, hk0, s1, up, u6, ur, um⟩ := tri_rad j hj s hpc h9
  have u18 := (ur .x18 (by decide)).trans h18
  have hoff : ∀ i < 3, ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (12 + 3 * j)) + BitVec.ofNat 64 (8 * i) =
      ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (12 + 3 * j + i)) := fun i _ => by rw [BitVec.add_assoc, bv_ofNat_add, ← Nat.mul_add]
  have hN : ∀ i < 3, (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (12 + 3 * j + i))).toNat = 0x1a00 + 8 * (12 + 3 * j + i) := fun i _ => by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_DIGS]; omega
  have hacc : ∀ i < 3, accessValid (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (12 + 3 * j)) + BitVec.ofNat 64 (8 * i)) 8 = true := fun i hi => by
    rw [hoff i hi]; exact pkAcc (by rw [hN i hi]; omega) (by rw [hN i hi]; omega)
  have hd : ∀ i < 3, u.getMem (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (12 + 3 * j)) + BitVec.ofNat 64 (8 * i)) =
      BitVec.ofNat 64 ((smallDigits p).getD (12 + 3 * j + i) 0) := fun i hi => by rw [hoff i hi, um]; exact hdg _ (by omega)
  have hR : triR j ≤ 140 := by unfold triR; split_ifs <;> omega
  have hR2 : triR2 j ≤ triR j := by unfold triR triR2; split_ifs <;> omega
  have l0 : (smallDigits p).getD (12 + 3 * j + 0) 0 < triR j := by
    rw [Nat.add_zero, ← rad_tri0 j hj]; exact smallDigits_lt_rad hp _ (by omega)
  have l1 : (smallDigits p).getD (12 + 3 * j + 1) 0 < triR j := by
    rw [← rad_tri1 j hj]; exact smallDigits_lt_rad hp _ (by omega)
  have l2 : (smallDigits p).getD (12 + 3 * j + 2) 0 < triR j := by
    have := smallDigits_lt_rad hp (12 + 3 * j + 2) (by omega); rw [rad_tri2 j hj] at this; omega
  have htv : tailVal p (12 + 3 * j) = tailVal p (12 + 3 * (j + 1)) * (triR j * triR j * triR2 j) +
      (((smallDigits p).getD (12 + 3 * j + 2) 0 * triR j + (smallDigits p).getD (12 + 3 * j + 1) 0) * triR j + (smallDigits p).getD (12 + 3 * j + 0) 0) := by
    rw [tailVal_step p (12 + 3 * j) (by omega), tailVal_step p (12 + 3 * j + 1) (by omega),
      show 12 + 3 * j + 1 + 1 = 12 + 3 * j + 2 by omega, tailVal_step p (12 + 3 * j + 2) (by omega),
      rad_tri1 j hj, rad_tri2 j hj, rad_tri0 j hj,
      show 12 + 3 * (j + 1) = 12 + 3 * j + 2 + 1 by omega, Nat.add_zero]
    ring
  have d0 := hd 0 (by decide); have d1 := hd 1 (by decide); have d2 := hd 2 (by decide)
  have a0 := hacc 0 (by decide); have a1 := hacc 1 (by decide); have a2 := hacc 2 (by decide)
  generalize (smallDigits p).getD (12 + 3 * j + 0) 0 = e0 at *
  generalize (smallDigits p).getD (12 + 3 * j + 1) 0 = e1 at *
  generalize (smallDigits p).getD (12 + 3 * j + 2) 0 = e2 at *
  simp only [Nat.mul_zero, Nat.mul_one, show 8 * 2 = 16 from rfl, BitVec.add_zero] at a0 a1 a2 d0 d1 d2
  have s2 := symRun_reloc tCSym tCi (CodeAt.sub codeAt_SG_pack_sig 156 9 (by decide)) u up
    (by dsimp only [Result.obligs, Oblig.all, tCSym.res, Oblig.holds, Addr.eval, E.eval]
        rw [u18]; simp only [BitVec.add_zero]; exact ⟨a0, a1, a2⟩)
  set v := tCSym.res.st.toState u _ with hv
  have vp : v.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 165) := by
    rw [hv, SymState.toState_pc]; dsimp only [tCSym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  have vr : RegsPreserved [.x7, .x10, .x11] u v := regsPreserved_of_sym rfl u _
  have vm : ∀ a, v.getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
  have v9 : v.getReg .x9 = BitVec.ofNat 64 j := (vr .x9 (by decide)).trans ((ur .x9 (by decide)).trans h9)
  have v10 : v.getReg .x10 = BitVec.ofNat 64 (triR j * triR j * triR j) := by
    rw [hv, SymState.toState_getReg]; dsimp only [tCSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [u6]; simp only [bv_ofNat_mul]
  have v11 : v.getReg .x11 = BitVec.ofNat 64 ((e2 * triR j + e1) * triR j + e0) := by
    rw [hv, SymState.toState_getReg]; dsimp only [tCSym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
    rw [u18, u6]
    rw [d0, d1, d2]; simp only [bv_ofNat_mul, bv_ofNat_add]
  have hC : (e2 * triR j + e1) * triR j + e0 ≤ (140 * 140 + 140) * 140 + 140 :=
    Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add (Nat.mul_le_mul (by omega) hR) (by omega)) hR) (by omega)
  obtain ⟨ls', w, k3, c3, hk3, hc3, s3, wp, wr, wm, wls, wval⟩ :=
    ps_call_tri_muladd j ((e2 * triR j + e1) * triR j + e0) hj ls (by omega)
      (by rw [hval, ← htv]; exact tailVal_lt hp _ (by omega)) v vp v9 v10 v11 ((hls.of_memEq um).of_memEq vm)
  have hw : RegsPreserved callerClob s w := ((ur.pkWeaken (by decide)).pkComp (vr.pkWeaken (by decide))).pkComp (wr.pkWeaken (by decide))
  have s4 := symRun_reloc tDSym tDi (CodeAt.sub codeAt_SG_pack_sig 166 3 (by decide)) w wp (by trivial)
  set t := tDSym.res.st.toState w _ with ht
  have tr : RegsPreserved [.x9, .x18] w t := regsPreserved_of_sym rfl w _
  have tm : ∀ a, t.getMem a = w.getMem a := SymState.memEq_of_nil rfl w _
  have w9 := (hw .x9 (by decide)).trans h9
  refine ⟨ls', t, _, _, ?_, ?_, ((s1.trans s2).trans s3).trans s4, ?_, ?_, ?_, (hw.pkWeaken (by decide)).pkComp (tr.pkWeaken (by decide)),
    fun a ha => (tm a).trans ((wm a ha).trans ((vm a).trans (um a))), wls.of_memEq tm, by rw [wval, hval, htv]⟩
  · dsimp only [tCSym.res, tDSym.res]; omega
  · dsimp only [tCSym.res, tDSym.res]; omega
  · rw [ht, SymState.toState_pc]; dsimp only [tDSym.res]
    cases j with
    | zero =>
      rw [pkIte_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [w9]; decide)]
      dsimp only [E.eval]; exact bv_reloc_off _ _ _ _ rfl
    | succ j' =>
      rw [pkIte_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [w9, bv_dec]; exact bv_not_slt_zero (by omega)), if_pos (Nat.succ_pos _)]
      dsimp only [E.eval]; exact bv_reloc_off _ _ _ _ rfl
  · rw [ht, SymState.toState_getReg]; dsimp only [tDSym.res, RegFile.get, E.eval, BinOp.eval]; rw [w9]
  · rw [ht, SymState.toState_getReg]; dsimp only [tDSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hw .x18 (by decide)]

theorem smallDigsAt_limbs {s t : MachineState} {p : ParsedSig} (h : SmallDigsAt s p) (hm : MemEqOutside [(0x1800, 0x1960)] s t) : SmallDigsAt t p :=
  h.of_memEqOutside hm (fun r hr => by simp at hr; subst hr; right; decide)

private theorem bv_sub24 (n : Nat) : BitVec.ofNat 64 (n + 24) + 0xffffffffffffffe8#64 = BitVec.ofNat 64 n := by
  rw [← bv_ofNat_add, BitVec.add_assoc, show (BitVec.ofNat 64 24 + 0xffffffffffffffe8#64 : Word) = 0#64 from by decide, BitVec.add_zero]

private theorem tri_loop (p : ParsedSig) (hp : Encodable p) : ∀ j, j < 56 → ∀ (ls : List Nat) (s : MachineState),
    s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 152) → SmallDigsAt s p → LimbsAt s ls → FracCodec.ofLimbs ls = tailVal p (12 + 3 * (j + 1)) →
    s.getReg .x9 = BitVec.ofNat 64 j → s.getReg .x18 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (12 + 3 * j)) →
    ∃ ls' t k c, k ≤ 424 * (j + 1) ∧ c ≤ 580 * (j + 1) ∧ Steps signImage s k c t ∧ t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 169) ∧
      RegsPreserved (.x9 :: .x18 :: callerClob) s t ∧ MemEqOutside [(0x1800, 0x1960)] s t ∧
      LimbsAt t ls' ∧ FracCodec.ofLimbs ls' = tailVal p 12 := by
  intro j; induction j with
  | zero =>
    intro hj ls s hpc hdg hls hval h9 h18
    obtain ⟨ls', t, k, c, hk, hc, st, tp, -, -, tr, tm, tl, tv⟩ := tri_step p hp 0 hj ls s hpc hdg hls hval h9 h18
    exact ⟨ls', t, k, c, hk, hc, st, tp, tr, tm, tl, tv⟩
  | succ j ih =>
    intro hj ls s hpc hdg hls hval h9 h18
    obtain ⟨l1, u, k, c, hk, hc, st, up, u9, u18, ur, um, ul, uv⟩ := tri_step p hp (j + 1) hj ls s hpc hdg hls hval h9 h18
    obtain ⟨ls', t, k', c', hk', hc', st', tp, tr, tm, tl, tv⟩ := ih (by omega) l1 u up (smallDigsAt_limbs hdg um) ul uv (u9.trans (bv_dec j))
      (by rw [u18, h18, BitVec.add_assoc, show 8 * (12 + 3 * (j + 1)) = 8 * (12 + 3 * j) + 24 by omega, bv_sub24])
    exact ⟨ls', t, _, _, by omega, by omega, st.trans st', tp, ur.pkComp tr, um.trans tm, tl, tv⟩

/-! ### The twelve head digits -/

theorem roHead_at {s : MachineState} (h : RodataAt s) (k : Nat) (hk : k < 12) :
    s.getMem (BitVec.ofNat 64 RO_HEAD + BitVec.ofNat 64 (8 * k)) = BitVec.ofNat 64 (smallRad.getD k 0) := by
  have e : BitVec.ofNat 64 RO_HEAD + BitVec.ofNat 64 (8 * k) = BitVec.ofNat 64 (RODATA_LO + 8 * (72 + k)) := by
    rw [bv_ofNat_add, show RO_HEAD + 8 * k = RODATA_LO + 8 * (72 + k) by simp only [RO_HEAD, RODATA_LO]; omega]
  rw [e, h (72 + k) (by omega)]
  have : ∀ k < 12, roWords.getD (72 + k) 0 = BitVec.ofNat 64 (smallRad.getD k 0) := by decide +kernel
  exact this k hk

private theorem head_step (p : ParsedSig) (hp : Encodable p) (j : Nat) (hj : j < 12) (ls : List Nat) (s : MachineState)
    (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 172)) (hro : RodataAt s) (hdg : SmallDigsAt s p) (hls : LimbsAt s ls)
    (hval : FracCodec.ofLimbs ls = tailVal p (j + 1)) (h9 : s.getReg .x9 = BitVec.ofNat 64 j)
    (h18 : s.getReg .x18 = BitVec.ofNat 64 RO_HEAD) (h19 : s.getReg .x19 = ADDR_SMALL_DIGS) :
    ∃ ls' t, Steps signImage s 410 542 t ∧ t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * (if 0 < j then 172 else 180)) ∧
      t.getReg .x9 = BitVec.ofNat 64 j + 0xffffffffffffffff#64 ∧
      RegsPreserved (.x9 :: callerClob) s t ∧ MemEqOutside [(0x1800, 0x1960)] s t ∧ LimbsAt t ls' ∧ FracCodec.ofLimbs ls' = tailVal p j := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hsh : BitVec.ofNat 64 j <<< ((3#64 : Word).toNat % 64) = BitVec.ofNat 64 (8 * j) := by
    rw [show (3#64 : Word).toNat % 64 = 3 from rfl, bv_shl_ofNat_eq j 3 (by decide) (by omega), Nat.mul_comm j, show 2 ^ 3 = 8 from rfl]
  have hroN : (BitVec.ofNat 64 RO_HEAD + BitVec.ofNat 64 (8 * j)).toNat = RO_HEAD + 8 * j := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, RO_HEAD]; omega
  have hdgN : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * j)).toNat = 0x1a00 + 8 * j := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_DIGS]; omega
  have s1 := symRun_reloc hASym hAi (CodeAt.sub codeAt_SG_pack_sig 172 5 (by decide)) s hpc
    (by dsimp only [Result.obligs, Oblig.all, hASym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
        rw [h18, h19, h9, hsh]; simp only [BitVec.add_zero]
        exact ⟨pkAcc (by rw [hdgN]; omega) (by rw [hdgN]; omega), pkAcc (by rw [hroN]; simp only [RO_HEAD]; omega) (by rw [hroN]; simp only [RO_HEAD]; omega)⟩)
  set u := hASym.res.st.toState s _ with hu
  have up : u.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 177) := by
    rw [hu, SymState.toState_pc]; dsimp only [hASym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  have ur : RegsPreserved [.x5, .x6, .x10, .x11] s u := regsPreserved_of_sym rfl s _
  have um : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have htv : tailVal p j = tailVal p (j + 1) * smallRad.getD j 0 + (smallDigits p).getD j 0 := by rw [tailVal_step p j (by omega)]; ring
  have hr := rad_head_le j hj
  have hd := smallDigits_lt_rad hp j (by omega)
  obtain ⟨ls', w, s3, wp, wr, wm, wls, wval⟩ :=
    ps_call_muladd 177 0xa88ff0ef#32 0x1ff288#21 rfl rfl (by decide) (smallRad.getD j 0) ((smallDigits p).getD j 0) ls hr (by omega)
      (by rw [hval, ← htv]; exact tailVal_lt hp _ (by omega)) u up
      (by rw [hu, SymState.toState_getReg]; dsimp only [hASym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
          rw [h18, h9, hsh]; exact roHead_at hro j hj)
      (by rw [hu, SymState.toState_getReg]; dsimp only [hASym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
          rw [h19, h9, hsh]; exact hdg j (by omega)) (hls.of_memEq um)
  have hw : RegsPreserved callerClob s w := (ur.pkWeaken (by decide)).pkComp (wr.pkWeaken (by decide))
  have w9 := (hw .x9 (by decide)).trans h9
  have s4 := symRun_reloc hDSym hDi (CodeAt.sub codeAt_SG_pack_sig 178 2 (by decide)) w wp (by trivial)
  set t := hDSym.res.st.toState w _ with ht
  have tr : RegsPreserved [.x9] w t := regsPreserved_of_sym rfl w _
  have tm : ∀ a, t.getMem a = w.getMem a := SymState.memEq_of_nil rfl w _
  refine ⟨ls', t, Steps.of_eq ((s1.trans s3).trans s4) rfl rfl, ?_, ?_, (hw.pkWeaken (by decide)).pkComp (tr.pkWeaken (by decide)),
    fun a ha => (tm a).trans ((wm a ha).trans (um a)), wls.of_memEq tm, by rw [wval, hval, htv]⟩
  · rw [ht, SymState.toState_pc]; dsimp only [hDSym.res]
    cases j with
    | zero =>
      rw [pkIte_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [w9]; decide)]
      dsimp only [E.eval]; exact bv_reloc_off _ _ _ _ rfl
    | succ j' =>
      rw [pkIte_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [w9, bv_dec]; exact bv_not_slt_zero (by omega)), if_pos (Nat.succ_pos _)]
      dsimp only [E.eval]; exact bv_reloc_off _ _ _ _ rfl
  · rw [ht, SymState.toState_getReg]; dsimp only [hDSym.res, RegFile.get, E.eval, BinOp.eval]; rw [w9]

private theorem head_loop (p : ParsedSig) (hp : Encodable p) : ∀ j, j < 12 → ∀ (ls : List Nat) (s : MachineState),
    s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 172) → RodataAt s → SmallDigsAt s p → LimbsAt s ls → FracCodec.ofLimbs ls = tailVal p (j + 1) →
    s.getReg .x9 = BitVec.ofNat 64 j → s.getReg .x18 = BitVec.ofNat 64 RO_HEAD → s.getReg .x19 = ADDR_SMALL_DIGS →
    ∃ ls' t, Steps signImage s (410 * (j + 1)) (542 * (j + 1)) t ∧ t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 180) ∧
      RegsPreserved (.x9 :: callerClob) s t ∧ MemEqOutside [(0x1800, 0x1960)] s t ∧ LimbsAt t ls' ∧ FracCodec.ofLimbs ls' = tailVal p 0 := by
  intro j; induction j with
  | zero =>
    intro hj ls s hpc hro hdg hls hval h9 h18 h19
    obtain ⟨ls', t, st, tp, -, tr, tm, tl, tv⟩ := head_step p hp 0 hj ls s hpc hro hdg hls hval h9 h18 h19
    exact ⟨ls', t, st, tp, tr, tm, tl, tv⟩
  | succ j ih =>
    intro hj ls s hpc hro hdg hls hval h9 h18 h19
    obtain ⟨l1, u, st, up, u9, ur, um, ul, uv⟩ := head_step p hp (j + 1) hj ls s hpc hro hdg hls hval h9 h18 h19
    obtain ⟨ls', t, st', tp, tr, tm, tl, tv⟩ := ih (by omega) l1 u up (rodataAt_of_memEqOutside hro um (fun r hr => by simp at hr; subst hr; decide))
      (smallDigsAt_limbs hdg um) ul uv (u9.trans (bv_dec j)) ((ur .x18 (by decide)).trans h18) ((ur .x19 (by decide)).trans h19)
    exact ⟨ls', t, Steps.of_eq (st.trans st') (by omega) (by omega), tp, ur.pkComp tr, um.trans tm, tl, tv⟩

/-- `CODE_pack_sig[150..179]`: all 180 digits. -/
theorem ps_horner_spec (p : ParsedSig) (hp : Encodable p) (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 150))
    (hro : RodataAt s) (hdg : SmallDigsAt s p) (hls : LimbsAt s (List.replicate 44 0)) (h19 : s.getReg .x19 = ADDR_SMALL_DIGS) :
    ∃ ls' t k c, k ≤ 29000 ∧ c ≤ 39000 ∧ Steps signImage s k c t ∧ t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 180) ∧
      RegsPreserved (.x9 :: .x18 :: callerClob) s t ∧ MemEqOutside [(0x1800, 0x1960)] s t ∧
      LimbsAt t ls' ∧ FracCodec.ofLimbs ls' = FracCodec.encode smallRad (smallDigits p) := by
  have s0 := symRun_reloc tISym tIi (CodeAt.sub codeAt_SG_pack_sig 150 2 (by decide)) s hpc (by trivial)
  set u := tISym.res.st.toState s _ with hu
  have up : u.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 152) := by
    rw [hu, SymState.toState_pc]; dsimp only [tISym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  have ur : RegsPreserved [.x9, .x18] s u := regsPreserved_of_sym rfl s _
  have um : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  obtain ⟨l1, v, k1, c1, hk1, hc1, s1, vp, vr, vm, vl, vv⟩ := tri_loop p hp 55 (by decide) _ u up (fun k hk => (um _).trans (hdg k hk)) (hls.of_memEq um)
    (by rw [show 12 + 3 * (55 + 1) = 180 from rfl, tailVal_180]; rfl) (by rw [hu, SymState.toState_getReg]; rfl)
    (by rw [hu, SymState.toState_getReg]; dsimp only [tISym.res, RegFile.get, E.eval, BinOp.eval]; rw [h19])
  have vm' : MemEqOutside [(0x1800, 0x1960)] s v := fun a ha => (vm a ha).trans (um a)
  have vr' : RegsPreserved (.x9 :: .x18 :: callerClob) s v := (ur.pkWeaken (by decide)).pkComp vr
  have s2 := symRun_reloc hISym hIi (CodeAt.sub codeAt_SG_pack_sig 169 3 (by decide)) v vp (by trivial)
  set w := hISym.res.st.toState v _ with hw
  have wp : w.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 172) := by
    rw [hw, SymState.toState_pc]; dsimp only [hISym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  have wr : RegsPreserved [.x9, .x18] v w := regsPreserved_of_sym rfl v _
  have wm : ∀ a, w.getMem a = v.getMem a := SymState.memEq_of_nil rfl v _
  have wm' : MemEqOutside [(0x1800, 0x1960)] s w := fun a ha => (wm a).trans (vm' a ha)
  have wr' : RegsPreserved (.x9 :: .x18 :: callerClob) s w := vr'.pkComp (wr.pkWeaken (by decide))
  obtain ⟨ls', t, s3, tp, tr, tm, tl, tv⟩ := head_loop p hp 11 (by decide) l1 w wp
    (rodataAt_of_memEqOutside hro wm' (fun r hr => by simp at hr; subst hr; decide)) (smallDigsAt_limbs hdg wm') (vl.of_memEq wm) vv
    (by rw [hw, SymState.toState_getReg]; rfl) (by rw [hw, SymState.toState_getReg]; rfl)
    ((wr' .x19 (by decide)).trans h19)
  refine ⟨ls', t, _, _, ?_, ?_, ((s0.trans s1).trans s2).trans s3, tp, wr'.pkComp (tr.pkWeaken (by decide)), wm'.trans tm, tl, tv⟩
  · dsimp only [tISym.res, hISym.res]; omega
  · dsimp only [tISym.res, hISym.res]; omega

end ShrincsGolfCandidate.S2795.Machine.PackSig
