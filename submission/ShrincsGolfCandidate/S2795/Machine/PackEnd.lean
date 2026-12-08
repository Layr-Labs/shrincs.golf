import ShrincsGolfCandidate.S2795.Machine.PackHorner
import ShrincsGolfCandidate.S2795.Machine.PackR1

/-! # `pack_sig`: prologue, first digits, limbs to bytes, return -/

namespace ShrincsGolfCandidate.S2795.Machine.PackSig

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.CodecBits ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.LeafByteSpecs
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

private def eD : List (BitVec 32) := (CODE_pack_sig.drop 0).take 29
private def eI : List (BitVec 32) := (CODE_pack_sig.drop 170).take 4
private def eA : List (BitVec 32) := (CODE_pack_sig.drop 174).take 3
private def eN : List (BitVec 32) := (CODE_pack_sig.drop 178).take 3
private def eL : List (BitVec 32) := (CODE_pack_sig.drop 181).take 3
private def eJ : List (BitVec 32) := (CODE_pack_sig.drop 185).take 1
shrincs_block eDSym := symRun {} eD 0x1000#64 40
shrincs_block eISym := symRun {} eI 0x1000#64 10
shrincs_block eASym := symRun {} eA 0x1000#64 10
shrincs_block eNSym := symRun {} eN 0x1000#64 10
shrincs_block eLSym := symRun {} eL 0x1000#64 10
shrincs_block eJSym := symRun {} eJ 0x1000#64 2
private theorem eDi : allPcIndep eD = true := rfl
private theorem eIi : allPcIndep eI = true := rfl
private theorem eAi : allPcIndep eA = true := rfl
private theorem eNi : allPcIndep eN = true := rfl
private theorem eLi : allPcIndep eL = true := rfl
private theorem eJi : allPcIndep eJ = true := rfl

/-! ### Digits 0 to 8 -/

private theorem memC_eq {s : MachineState} {a o : Word} {v : E} {m : SymMem} (h : a = o) : memEval s (({ base := none, off := o }, v) :: m) a = v.eval s :=
  pkMem_cons_eq h
private theorem memC_ne {s : MachineState} {a o : Word} {v : E} {m : SymMem} (h : a ≠ o) :
    memEval s (({ base := none, off := o }, v) :: m) a = memEval s m a := pkMem_cons_ne h

theorem ps_digs (p : ParsedSig) (hp : Encodable p) (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 0)) (hs : SigInMem s p) :
    ∃ t, Steps signImage s 29 29 t ∧ t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 29) ∧ t.getReg .x19 = ADDR_SMALL_DIGS ∧
      RegsPreserved [.x5, .x6, .x19] s t ∧ MemEqOutside [(0x1800, 0x1fa0)] s t ∧ Digs t p 0 9 := by
  have r1 := symRun_reloc eDSym eDi (CodeAt.sub codeAt_SG_pack_sig 0 29 (by decide)) s hpc (by trivial)
  refine ⟨_, r1, by rw [SymState.toState_pc]; dsimp only [eDSym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl, rfl, regsPreserved_of_sym rfl s _, ?_, ?_⟩
  · apply SymState.memEqOutside; intro kv hkv a ha
    have ha := ha _ (List.mem_singleton.2 rfl); dsimp only at ha
    dsimp only [eDSym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [Addr.eval]; intro e; subst e; revert ha; decide)
  · have hc : ∀ c < 5, p.carried c < 2 ^ 128 := by
      intro c hc
      have h1 := hp.2.1; have h2 := hp.2.2.1
      have b : ∀ l : Fin 4, htAuth0HiRadix l.val * 2 ^ 104 ≤ 2 ^ 128 := by decide
      rcases c with _ | c
      · exact lt_of_lt_of_le h1 (by decide)
      · have := carried_succ p ⟨c, by omega⟩; dsimp only at this; rw [this]; exact lt_of_lt_of_le (h2 _) (b _)
    have hd : ∀ c < 5, s.getMem (BitVec.ofNat 64 (0x1098 + 16 * c)) >>> 40 = BitVec.ofNat 64 (p.carried c / 2 ^ 104) := fun c h => by
      have e : ADDR_CARRY + BitVec.ofNat 64 (16 * c) + 8#64 = BitVec.ofNat 64 (0x1098 + 16 * c) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_CARRY]; omega
      have := hc c h
      rw [← e, (hs.carried c h).2, bv_srli_toNat, bv_ofNat_toNat_of_lt (by omega), Nat.div_div_eq_div_mul]; rfl
    intro k _ hk
    rw [SymState.toState_getMem, dig_head p (show k < 12 by omega)]; dsimp only [eDSym.res]
    interval_cases k
    · rw [memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_eq (by decide)]; exact hs.ctr 0
    · rw [memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_eq (by decide)]; exact hs.ctr 1
    · rw [memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_eq (by decide)]; exact hs.ctr 2
    · rw [memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_eq (by decide)]; exact hs.ctr 3
    · rw [memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_eq (by decide)]; exact hd 0 (by decide)
    · rw [memC_ne (by decide), memC_ne (by decide), memC_ne (by decide), memC_eq (by decide)]; exact hd 1 (by decide)
    · rw [memC_ne (by decide), memC_ne (by decide), memC_eq (by decide)]; exact hd 2 (by decide)
    · rw [memC_ne (by decide), memC_eq (by decide)]; exact hd 3 (by decide)
    · rw [memC_eq (by decide)]; exact hd 4 (by decide)

/-! ### Limbs to bytes -/

private theorem ofLimbs_testBit (ls : List Nat) (hok : FracCodec.LimbsOK ls) :
    ∀ (k b : Nat), k < ls.length → b < 32 →
      (FracCodec.ofLimbs ls).testBit (32 * k + b) = (ls.getD k 0).testBit b := by
  induction ls with
  | nil => intro _ _ hk; simp at hk
  | cons l rest ih =>
    intro k b hk hb
    have hl : l < 2 ^ 32 := hok l (List.mem_cons_self ..)
    have hrest : FracCodec.LimbsOK rest := fun x hx => hok x (List.mem_cons_of_mem _ hx)
    rw [FracCodec.ofLimbs_cons, Nat.mul_comm (2 ^ 32)]
    have hsplit : ∀ m, (l + FracCodec.ofLimbs rest * 2 ^ 32).testBit m =
        if m < 32 then l.testBit m else (FracCodec.ofLimbs rest).testBit (m - 32) := by
      intro m
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      by_cases hm : m < 32
      · rw [if_pos hm]
        have hdiv : (l + FracCodec.ofLimbs rest * 2 ^ 32) / 2 ^ m =
            l / 2 ^ m + FracCodec.ofLimbs rest * 2 ^ (32 - m) := by
          have hpow : (2 : Nat) ^ 32 = 2 ^ (32 - m) * 2 ^ m := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
          rw [hpow, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (by positivity)]
        rw [hdiv]
        have hev : (FracCodec.ofLimbs rest * 2 ^ (32 - m)) % 2 = 0 := by
          have : 2 ∣ 2 ^ (32 - m) := dvd_pow_self 2 (by omega)
          exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right this _)
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_comm 1,
          Nat.and_one_is_mod, Nat.and_one_is_mod,
          show (l / 2 ^ m + FracCodec.ofLimbs rest * 2 ^ (32 - m)) % 2 = (l / 2 ^ m) % 2 by omega]
      · rw [if_neg hm]
        have hpow : (2 : Nat) ^ m = 2 ^ 32 * 2 ^ (m - 32) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by positivity),
          Nat.div_eq_of_lt hl, Nat.zero_add, Nat.testBit, Nat.shiftRight_eq_div_pow]
    rw [hsplit]
    cases k with
    | zero => simp [hb]
    | succ k' =>
      rw [if_neg (by omega), show 32 * (k' + 1) + b - 32 = 32 * k' + b by omega]
      exact ih hrest k' b (by simpa using hk) hb

theorem enc_limb {p : ParsedSig} {ls : List Nat} (hl : ls.length = 44) (hok : FracCodec.LimbsOK ls)
    (hv : FracCodec.ofLimbs ls = FracCodec.encode smallRad (smallDigits p)) {i k : Nat} (hk : k < 32) (h : 32 * i + k < 1296) :
    (encodeSig p).getLsbD (8 * (2627 + 4 * i) + k) = (BitVec.ofNat 64 (ls.getD i 0)).getLsbD k := by
  obtain ⟨o1, o2, o3, o4, -, -⟩ := offs
  rw [bits_encode p (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    show 8 * (2627 + 4 * i) + k - OFF_SMALL = 32 * i + k by omega, ← hv, ofLimbs_testBit ls hok i k (by omega) hk, ofNat_bit _ (by omega)]

structure InvL (p : ParsedSig) (ls : List Nat) (i : Nat) (s : MachineState) : Prop where
  pc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * (if i < 40 then 174 else 181))
  x8 : s.getReg .x8 = 0x50#64 + BitVec.ofNat 64 (2627 + 4 * i)
  x9 : s.getReg .x9 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)
  x18 : s.getReg .x18 = 0x1940#64
  out : SigBytesAt s p (2627 + 4 * i)
  limbs : LimbsAt s ls

theorem limbA {i : Nat} (h : i < 44) : (ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i)).toNat = 0x1800 + 8 * i := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_LIMBS]; omega

theorem LimbsAt.buf {s t : MachineState} {ls : List Nat} (h : LimbsAt s ls) (hm : MemEqOutside [(0x50, 0xb38)] s t) : LimbsAt t ls :=
  ⟨h.1, h.2.1, fun i hi => (hm _ fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; right; rw [limbA hi]; dsimp only; omega).trans (h.2.2 i hi)⟩

private theorem limb_step (p : ParsedSig) (ls : List Nat) (hv : FracCodec.ofLimbs ls = FracCodec.encode smallRad (smallDigits p)) :
    ∀ i < 40, ∀ s, InvL p ls i s → ∃ t k, k ≤ 25 ∧ Steps signImage s k k t ∧ InvL p ls (i + 1) t ∧ Fr s t := by
  intro i hi s h
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hpc := h.pc; rw [if_pos hi] at hpc
  have r1 := symRun_reloc eASym eAi (CodeAt.sub codeAt_SG_pack_sig 174 3 (by decide)) s hpc
    (by dsimp only [Result.obligs, Oblig.all, eASym.res, Oblig.holds, Addr.eval, E.eval]
        rw [h.x9, BitVec.add_zero]; exact pkAcc (by rw [limbA (by omega)]; omega) (by rw [limbA (by omega)]; omega))
  set u := eASym.res.st.toState s _ with hu
  have ur : RegsPreserved [.x10, .x11, .x12] s u := regsPreserved_of_sym rfl s _
  have um : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  obtain ⟨v, r2, vp, vr, vm, vb⟩ := ps_store p 177 0xa70ff0ef#32 0x1ff270#21 rfl rfl (by decide) u
    (by rw [hu, SymState.toState_pc]; dsimp only [eASym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl) (2627 + 4 * i) 4 (BitVec.ofNat 64 (ls.getD i 0))
    (by decide) (by decide) (by omega) (by rw [hu, SymState.toState_getReg]; exact h.x8)
    (by rw [hu, SymState.toState_getReg]; dsimp only [eASym.res, RegFile.get, E.eval]; rw [h.x9]; exact h.limbs.2.2 i (by omega)) rfl (h.out.memEq um)
    (fun k hk => enc_limb h.limbs.1 h.limbs.2.1 hv hk (by omega))
  have vr' : RegsPreserved callerClob s v := (ur.pkWeaken (by decide)).pkComp vr
  have v9 := (vr' .x9 (by decide)).trans h.x9
  have r3 := symRun_reloc eNSym eNi (CodeAt.sub codeAt_SG_pack_sig 178 3 (by decide)) v vp (by trivial)
  set t := eNSym.res.st.toState v _ with ht
  have tr : RegsPreserved [.x8, .x9] v t := regsPreserved_of_sym rfl v _
  have tm : ∀ a, t.getMem a = v.getMem a := SymState.memEq_of_nil rfl v _
  have h9 : ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * i) + 8#64 = ADDR_SMALL_LIMBS + BitVec.ofNat 64 (8 * (i + 1)) := by
    rw [BitVec.add_assoc]; exact congrArg (ADDR_SMALL_LIMBS + ·) (bv_ofNat_add (8 * i) 8)
  refine ⟨t, _, by decide, (r1.trans r2).trans r3, ⟨?_, ?_, ?_, ?_, vb.memEq tm, ((h.limbs.of_memEq um).buf vm).of_memEq tm⟩,
    (Fr.mk' ur (by decide) um).trans ((fr_of_buf vr (by decide) vm).trans (Fr.mk' tr (by decide) tm))⟩
  · rw [ht, SymState.toState_pc]; dsimp only [eNSym.res]
    have hc : CmpOp.eval .ltu (v.getReg .x9 + 8#64) (v.getReg .x18) = decide (i + 1 < 40) := by
      dsimp only [CmpOp.eval]; rw [v9, vr' .x18 (by decide), h.x18, h9, BitVec.ult, limbA (by omega)]
      exact decide_eq_decide.2 (by show _ < 0x1940 ↔ _; omega)
    by_cases h6 : i + 1 < 40
    · rw [pkIte_true (by dsimp only [E.eval, BinOp.eval]; rw [hc]; exact decide_eq_true h6), if_pos h6]; dsimp only [E.eval]; exact bv_reloc_off _ _ _ _ rfl
    · rw [pkIte_false (by dsimp only [E.eval, BinOp.eval]; rw [hc]; exact decide_eq_false h6), if_neg h6]; dsimp only [E.eval]; exact bv_reloc_off _ _ _ _ rfl
  · rw [ht, SymState.toState_getReg]; dsimp only [eNSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [vr' .x8 (by decide), h.x8, BitVec.add_assoc]; exact congrArg (0x50#64 + ·) (bv_ofNat_add (2627 + 4 * i) 4)
  · rw [ht, SymState.toState_getReg]; dsimp only [eNSym.res, RegFile.get, E.eval, BinOp.eval]; rw [v9, h9]
  · rw [tr .x18 (by decide), vr' .x18 (by decide), h.x18]

/-- `CODE_pack_sig[170..184]`. -/
theorem ps_limbs (p : ParsedSig) (ls : List Nat) (hv : FracCodec.ofLimbs ls = FracCodec.encode smallRad (smallDigits p)) (s : MachineState)
    (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 170)) (h8 : s.getReg .x8 = 0x50#64 + BitVec.ofNat 64 2627) (hb : SigBytesAt s p 2627) (hl : LimbsAt s ls) :
    ∃ t k, k ≤ 1022 ∧ Steps signImage s k k t ∧ t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 185) ∧ SigBytesAt t p 2789 ∧ Fr s t := by
  have r1 := symRun_reloc eISym eIi (CodeAt.sub codeAt_SG_pack_sig 170 4 (by decide)) s hpc (by trivial)
  set u := eISym.res.st.toState s _ with hu
  have ur : RegsPreserved [.x9, .x18] s u := regsPreserved_of_sym rfl s _
  have um : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  obtain ⟨v, k, hk, r2, h, vF⟩ := loop_run (Inv := InvL p ls) 40 25 (limb_step p ls hv) u
    ⟨by rw [hu, SymState.toState_pc]; dsimp only [eISym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl, (ur .x8 (by decide)).trans h8, rfl, rfl, hb.memEq um, hl.of_memEq um⟩
  have r3 := symRun_reloc eLSym eLi (CodeAt.sub codeAt_SG_pack_sig 181 3 (by decide)) v h.pc
    (by dsimp only [Result.obligs, Oblig.all, eLSym.res, Oblig.holds, Addr.eval, E.eval]; rw [h.x9]; decide)
  set w := eLSym.res.st.toState v _ with hw
  have wr : RegsPreserved [.x10, .x11, .x12] v w := regsPreserved_of_sym rfl v _
  have wm : ∀ a, w.getMem a = v.getMem a := SymState.memEq_of_nil rfl v _
  obtain ⟨t, r4, tp, tr, tm, tb⟩ := ps_store p 184 0xa54ff0ef#32 0x1ff254#21 rfl rfl (by decide) w
    (by rw [hw, SymState.toState_pc]; dsimp only [eLSym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl) (2627 + 4 * 40) 2 (BitVec.ofNat 64 (ls.getD 40 0))
    (by decide) (by decide) (by omega) (by rw [hw, SymState.toState_getReg]; exact h.x8)
    (by rw [hw, SymState.toState_getReg]; dsimp only [eLSym.res, RegFile.get, E.eval]; rw [h.x9]; exact h.limbs.2.2 40 (by omega)) rfl (h.out.memEq wm)
    (fun k hk => enc_limb h.limbs.1 h.limbs.2.1 hv (by omega) (by omega))
  exact ⟨t, _, by dsimp only [eISym.res, eLSym.res]; omega, ((r1.trans r2).trans r3).trans r4, tp, tb,
    ((Fr.mk' ur (by decide) um).trans vF).trans ((Fr.mk' wr (by decide) wm).trans (fr_of_buf tr (by decide) tm))⟩

/-! ### Exit -/

/-- The last instruction jumps to the halt of the main program (`sg_start[185]`): `pack_sig` is the last call of
sign, so it keeps no frame and does not return through `ra`. -/
theorem ps_exit (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 185)) :
    ∃ t, Steps signImage s 1 1 t ∧ t.pc = SG_PC_sg_start + BitVec.ofNat 64 (4 * 185) ∧ ∀ a, t.getMem a = s.getMem a := by
  have r1 := symRun_reloc eJSym eJi (CodeAt.sub codeAt_SG_pack_sig 185 1 (by decide)) s hpc (by trivial)
  exact ⟨_, r1, by rw [SymState.toState_pc]; dsimp only [eJSym.res, E.eval]; rfl, SymState.memEq_of_nil rfl s _⟩

theorem readBuffer_of_sigBytesAt {t : MachineState} {p : ParsedSig} (hsig : SigBytesAt t p 2789) : readBuffer t 80 S_BYTES = encodeSig p := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi' : i < 8 * 2789 := hi
  rw [readBuffer_getLsbD t 80 S_BYTES i hi, ← bv_ofNat_add, show BitVec.ofNat 64 80 + BitVec.ofNat 64 (i / 8) = 0x50#64 + BitVec.ofNat 64 (i / 8) from rfl,
    hsig (i / 8) (by omega), BitVec.getLsbD_extractLsb', decide_eq_true (Nat.mod_lt i (by decide)), Bool.true_and, show 8 * (i / 8) + i % 8 = i by omega]

/-! ### The whole routine -/

theorem packSig (s : MachineState) (hpc : s.pc = SG_PC_pack_sig) (p : ParsedSig) (hp : Encodable p) (hro : RodataAt s) (hsig : SigInMem s p) :
    ∃ t k cyc, k ≤ 80000 ∧ cyc ≤ 80000 ∧ Steps signImage s k cyc t ∧ t.pc = SG_PC_sg_start + BitVec.ofNat 64 (4 * 185) ∧
      readBuffer t 80 S_BYTES = encodeSig p := by
  obtain ⟨b, r2, bp, b19, br, bm, bd⟩ := ps_digs p hp s (hpc.trans (by decide)) hsig
  obtain ⟨c, kc, hkc, r3, cI, cF⟩ := ps_chains p b bp (sigInMem_of_memEqOutside hsig bm (by decide) (by decide)) b19 bd
  obtain ⟨d, kd, hkd, r4, dI, dF⟩ := ps_nodes p hp c cI
  obtain ⟨e, ke, hke, r5, eI, eF⟩ := ps_rems p d dI
  obtain ⟨f, kf, hkf, r6, fI, fF⟩ := ps_salt p e eI
  have bf : Fr b f := ((cF.trans dF).trans eF).trans fF
  obtain ⟨ls, g, kg, cg, hkg, hcg, r7, gp, gr, gm, gl, gv⟩ := ps_horner_spec p hp f fI.pc (bf.ro (rodataAt_of_memEqOutside hro bm (by decide))) fI.digs fI.limbs fI.x19
  obtain ⟨h, kh, hkh, r8, hp', hb, hF⟩ := ps_limbs p ls gv g gp ((gr .x8 (by decide)).trans fI.x8) (fI.out.of_memEqOutside (by decide) gm (by decide)) gl
  obtain ⟨t, r9, tp, tm⟩ := ps_exit h hp'
  refine ⟨t, _, _, ?_, ?_, ((((((r2.trans r3).trans r4).trans r5).trans r6).trans r7).trans r8).trans r9, tp, readBuffer_of_sigBytesAt (hb.memEq tm)⟩
  · omega
  · omega

end ShrincsGolfCandidate.S2795.Machine.PackSig
