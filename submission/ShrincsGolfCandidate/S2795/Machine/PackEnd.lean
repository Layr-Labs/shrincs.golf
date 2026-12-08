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

private def eP : List (BitVec 32) := CODE_pack_sig.take 10
private def eD : List (BitVec 32) := (CODE_pack_sig.drop 10).take 29
private def eI : List (BitVec 32) := (CODE_pack_sig.drop 180).take 4
private def eA : List (BitVec 32) := (CODE_pack_sig.drop 184).take 3
private def eN : List (BitVec 32) := (CODE_pack_sig.drop 188).take 3
private def eL : List (BitVec 32) := (CODE_pack_sig.drop 191).take 3
private def eJ : List (BitVec 32) := (CODE_pack_sig.drop 195).take 2
private def eR : List (BitVec 32) := (CODE_restore.drop 4).take 10
shrincs_block ePSym := symRun {} eP 0x1000#64 20
shrincs_block eDSym := symRun {} eD 0x1000#64 40
shrincs_block eISym := symRun {} eI 0x1000#64 10
shrincs_block eASym := symRun {} eA 0x1000#64 10
shrincs_block eNSym := symRun {} eN 0x1000#64 10
shrincs_block eLSym := symRun {} eL 0x1000#64 10
shrincs_block eJSym := symRun {} eJ 0x1000#64 2
shrincs_block eRSym := symRun {} eR 0x1000#64 20
private theorem ePi : allPcIndep eP = true := rfl
private theorem eDi : allPcIndep eD = true := rfl
private theorem eIi : allPcIndep eI = true := rfl
private theorem eAi : allPcIndep eA = true := rfl
private theorem eNi : allPcIndep eN = true := rfl
private theorem eLi : allPcIndep eL = true := rfl
private theorem eJi : allPcIndep eJ = true := rfl
private theorem eRi : allPcIndep eR = true := rfl

/-! ### Digits 0 to 8 -/

private theorem memC_eq {s : MachineState} {a o : Word} {v : E} {m : SymMem} (h : a = o) : memEval s (({ base := none, off := o }, v) :: m) a = v.eval s :=
  pkMem_cons_eq h
private theorem memC_ne {s : MachineState} {a o : Word} {v : E} {m : SymMem} (h : a ≠ o) :
    memEval s (({ base := none, off := o }, v) :: m) a = memEval s m a := pkMem_cons_ne h

theorem ps_digs (p : ParsedSig) (hp : Encodable p) (s : MachineState) (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 10)) (hs : SigInMem s p) :
    ∃ t, Steps signImage s 29 29 t ∧ t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 39) ∧ t.getReg .x19 = ADDR_SMALL_DIGS ∧
      RegsPreserved [.x5, .x6, .x19] s t ∧ MemEqOutside [(0x1800, 0x1fa0)] s t ∧ Digs t p 0 9 := by
  have r1 := symRun_reloc eDSym eDi (CodeAt.sub codeAt_SG_pack_sig 10 29 (by decide)) s hpc (by trivial)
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
  pc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * (if i < 40 then 184 else 191))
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
  have r1 := symRun_reloc eASym eAi (CodeAt.sub codeAt_SG_pack_sig 184 3 (by decide)) s hpc
    (by dsimp only [Result.obligs, Oblig.all, eASym.res, Oblig.holds, Addr.eval, E.eval]
        rw [h.x9, BitVec.add_zero]; exact pkAcc (by rw [limbA (by omega)]; omega) (by rw [limbA (by omega)]; omega))
  set u := eASym.res.st.toState s _ with hu
  have ur : RegsPreserved [.x10, .x11, .x12] s u := regsPreserved_of_sym rfl s _
  have um : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  obtain ⟨v, r2, vp, vr, vm, vb⟩ := ps_store p 187 0xa34ff0ef#32 0x1ff234#21 rfl rfl (by decide) u
    (by rw [hu, SymState.toState_pc]; dsimp only [eASym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl) (2627 + 4 * i) 4 (BitVec.ofNat 64 (ls.getD i 0))
    (by decide) (by decide) (by omega) (by rw [hu, SymState.toState_getReg]; exact h.x8)
    (by rw [hu, SymState.toState_getReg]; dsimp only [eASym.res, RegFile.get, E.eval]; rw [h.x9]; exact h.limbs.2.2 i (by omega)) rfl (h.out.memEq um)
    (fun k hk => enc_limb h.limbs.1 h.limbs.2.1 hv hk (by omega))
  have vr' : RegsPreserved callerClob s v := (ur.pkWeaken (by decide)).pkComp vr
  have v9 := (vr' .x9 (by decide)).trans h.x9
  have r3 := symRun_reloc eNSym eNi (CodeAt.sub codeAt_SG_pack_sig 188 3 (by decide)) v vp (by trivial)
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

/-- `CODE_pack_sig[180..194]`. -/
theorem ps_limbs (p : ParsedSig) (ls : List Nat) (hv : FracCodec.ofLimbs ls = FracCodec.encode smallRad (smallDigits p)) (s : MachineState)
    (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 180)) (h8 : s.getReg .x8 = 0x50#64 + BitVec.ofNat 64 2627) (hb : SigBytesAt s p 2627) (hl : LimbsAt s ls) :
    ∃ t k, k ≤ 1022 ∧ Steps signImage s k k t ∧ t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 195) ∧ SigBytesAt t p 2789 ∧ Fr s t := by
  have r1 := symRun_reloc eISym eIi (CodeAt.sub codeAt_SG_pack_sig 180 4 (by decide)) s hpc (by trivial)
  set u := eISym.res.st.toState s _ with hu
  have ur : RegsPreserved [.x9, .x18] s u := regsPreserved_of_sym rfl s _
  have um : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  obtain ⟨v, k, hk, r2, h, vF⟩ := loop_run (Inv := InvL p ls) 40 25 (limb_step p ls hv) u
    ⟨by rw [hu, SymState.toState_pc]; dsimp only [eISym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl, (ur .x8 (by decide)).trans h8, rfl, rfl, hb.memEq um, hl.of_memEq um⟩
  have r3 := symRun_reloc eLSym eLi (CodeAt.sub codeAt_SG_pack_sig 191 3 (by decide)) v h.pc
    (by dsimp only [Result.obligs, Oblig.all, eLSym.res, Oblig.holds, Addr.eval, E.eval]; rw [h.x9]; decide)
  set w := eLSym.res.st.toState v _ with hw
  have wr : RegsPreserved [.x10, .x11, .x12] v w := regsPreserved_of_sym rfl v _
  have wm : ∀ a, w.getMem a = v.getMem a := SymState.memEq_of_nil rfl v _
  obtain ⟨t, r4, tp, tr, tm, tb⟩ := ps_store p 194 0xa18ff0ef#32 0x1ff218#21 rfl rfl (by decide) w
    (by rw [hw, SymState.toState_pc]; dsimp only [eLSym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl) (2627 + 4 * 40) 2 (BitVec.ofNat 64 (ls.getD 40 0))
    (by decide) (by decide) (by omega) (by rw [hw, SymState.toState_getReg]; exact h.x8)
    (by rw [hw, SymState.toState_getReg]; dsimp only [eLSym.res, RegFile.get, E.eval]; rw [h.x9]; exact h.limbs.2.2 40 (by omega)) rfl (h.out.memEq wm)
    (fun k hk => enc_limb h.limbs.1 h.limbs.2.1 hv (by omega) (by omega))
  exact ⟨t, _, by dsimp only [eISym.res, eLSym.res]; omega, ((r1.trans r2).trans r3).trans r4, tp, tb,
    ((Fr.mk' ur (by decide) um).trans vF).trans ((Fr.mk' wr (by decide) wm).trans (fr_of_buf tr (by decide) tm))⟩

/-! ### Prologue and return -/

/-- Registers saved at `N`. -/
def Saved (s t : MachineState) (N : Nat) : Prop :=
  t.getMem (BitVec.ofNat 64 (N + 0)) = s.getReg .x1 ∧
  t.getMem (BitVec.ofNat 64 (N + 8)) = s.getReg .x8 ∧
  t.getMem (BitVec.ofNat 64 (N + 16)) = s.getReg .x9 ∧
  t.getMem (BitVec.ofNat 64 (N + 24)) = s.getReg .x18 ∧
  t.getMem (BitVec.ofNat 64 (N + 32)) = s.getReg .x19 ∧
  t.getMem (BitVec.ofNat 64 (N + 40)) = s.getReg .x20 ∧
  t.getMem (BitVec.ofNat 64 (N + 48)) = s.getReg .x21 ∧
  t.getMem (BitVec.ofNat 64 (N + 56)) = s.getReg .x22 ∧
  t.getMem (BitVec.ofNat 64 (N + 64)) = s.getReg .x23

theorem sp_adr {x : Word} {N : Nat} (hx : x = BitVec.ofNat 64 (N + 80)) (o : Nat) (c : Word) (hc : BitVec.ofNat 64 80 + c = BitVec.ofNat 64 o) :
    x + c = BitVec.ofNat 64 (N + o) := by rw [hx, ← bv_ofNat_add, BitVec.add_assoc, hc, bv_ofNat_add]

theorem ps_prologue (s : MachineState) (hpc : s.pc = SG_PC_pack_sig) (N : Nat) (hN8 : N % 8 = 0) (hN : N + 80 ≤ 0x1000000)
    (hx : s.getReg .x2 = BitVec.ofNat 64 (N + 80)) :
    ∃ t, Steps signImage s 10 10 t ∧ t.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 10) ∧ t.getReg .x2 = BitVec.ofNat 64 N ∧
      RegsPreserved [.x2] s t ∧ MemEqOutside [(N, N + 80)] s t ∧ Saved s t N := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hT : ∀ o ≤ 80, (BitVec.ofNat 64 (N + o)).toNat = N + o := fun o ho => bv_ofNat_toNat_of_lt (by omega)
  have hA : ∀ o ≤ 64, o % 8 = 0 → accessValid (BitVec.ofNat 64 (N + o)) 8 = true := fun o ho h8 => pkAcc (by rw [hT o (by omega)]; omega) (by rw [hT o (by omega)]; omega)
  have a0 := sp_adr hx 0 18446744073709551536#64 (by decide)
  have a8 := sp_adr hx 8 18446744073709551544#64 (by decide)
  have a16 := sp_adr hx 16 18446744073709551552#64 (by decide)
  have a24 := sp_adr hx 24 18446744073709551560#64 (by decide)
  have a32 := sp_adr hx 32 18446744073709551568#64 (by decide)
  have a40 := sp_adr hx 40 18446744073709551576#64 (by decide)
  have a48 := sp_adr hx 48 18446744073709551584#64 (by decide)
  have a56 := sp_adr hx 56 18446744073709551592#64 (by decide)
  have a64 := sp_adr hx 64 18446744073709551600#64 (by decide)
  have r1 := symRun_reloc ePSym ePi (CodeAt.sub codeAt_SG_pack_sig 0 10 (by decide)) s (hpc.trans (BitVec.add_zero _).symm)
    (by dsimp only [Result.obligs, Oblig.all, ePSym.res, Oblig.holds, Addr.eval, E.eval]
        rw [a0, a8, a16, a24, a32, a40, a48, a56, a64]
        exact ⟨hA 64 (by decide) rfl, hA 56 (by decide) rfl, hA 48 (by decide) rfl, hA 40 (by decide) rfl, hA 32 (by decide) rfl, hA 24 (by decide) rfl,
          hA 16 (by decide) rfl, hA 8 (by decide) rfl, hA 0 (by decide) rfl⟩)
  have ne : ∀ a b, a ≤ 80 → b ≤ 80 → a ≠ b → BitVec.ofNat 64 (N + a) ≠ BitVec.ofNat 64 (N + b) := fun a b ha hb h e => by
    have := congrArg BitVec.toNat e; rw [hT a ha, hT b hb] at this; omega
  refine ⟨_, r1, ?_, ?_, regsPreserved_of_sym rfl s _, ?_, ?_⟩
  · rw [SymState.toState_pc]; dsimp only [ePSym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  · rw [SymState.toState_getReg]; dsimp only [ePSym.res, RegFile.get, E.eval, BinOp.eval]; rw [a0, Nat.add_zero]
  · apply SymState.memEqOutside; intro kv hkv a ha
    have ha := ha _ (List.mem_singleton.2 rfl); dsimp only at ha
    dsimp only [ePSym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · dsimp only [Addr.eval, E.eval]; rw [a64]; intro e; rw [e, hT 64 (by decide)] at ha; omega
    · dsimp only [Addr.eval, E.eval]; rw [a56]; intro e; rw [e, hT 56 (by decide)] at ha; omega
    · dsimp only [Addr.eval, E.eval]; rw [a48]; intro e; rw [e, hT 48 (by decide)] at ha; omega
    · dsimp only [Addr.eval, E.eval]; rw [a40]; intro e; rw [e, hT 40 (by decide)] at ha; omega
    · dsimp only [Addr.eval, E.eval]; rw [a32]; intro e; rw [e, hT 32 (by decide)] at ha; omega
    · dsimp only [Addr.eval, E.eval]; rw [a24]; intro e; rw [e, hT 24 (by decide)] at ha; omega
    · dsimp only [Addr.eval, E.eval]; rw [a16]; intro e; rw [e, hT 16 (by decide)] at ha; omega
    · dsimp only [Addr.eval, E.eval]; rw [a8]; intro e; rw [e, hT 8 (by decide)] at ha; omega
    · dsimp only [Addr.eval, E.eval]; rw [a0]; intro e; rw [e, hT 0 (by decide)] at ha; omega
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [SymState.toState_getMem] <;> dsimp only [ePSym.res]
    · rw [pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a64]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a56]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a48]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a40]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a32]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a24]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a16]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a8]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [a0])]; rfl
    · rw [pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a64]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a56]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a48]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a40]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a32]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a24]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a16]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [a8])]; rfl
    · rw [pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a64]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a56]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a48]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a40]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a32]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a24]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [a16])]; rfl
    · rw [pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a64]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a56]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a48]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a40]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a32]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [a24])]; rfl
    · rw [pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a64]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a56]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a48]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a40]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [a32])]; rfl
    · rw [pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a64]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a56]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a48]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [a40])]; rfl
    · rw [pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a64]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a56]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [a48])]; rfl
    · rw [pkMem_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [a64]; exact ne _ _ (by decide) (by decide) (by decide)),
        pkMem_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [a56])]; rfl
    · rw [pkMem_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [a64])]; rfl

/-- `restore_s7`. -/
theorem ps_restore (s0 s : MachineState) (hpc : s.pc = SG_PC_pack_sig + BitVec.ofNat 64 (4 * 195)) (N : Nat) (hN8 : N % 8 = 0) (hN : N + 80 ≤ 0x1000000)
    (hx : s.getReg .x2 = BitVec.ofNat 64 N) (hs : Saved s0 s N) (h0 : s0.getReg .x2 = BitVec.ofNat 64 (N + 80))
    (hr : RegsPreserved (.x2 :: .x19 :: bodyClob) s0 s) :
    ∃ t, Steps signImage s 13 13 t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved callerClob s0 t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hA : ∀ o ≤ 64, o % 8 = 0 → accessValid (BitVec.ofNat 64 (N + o)) 8 = true := fun o ho h8 => by
    have : (BitVec.ofNat 64 (N + o)).toNat = N + o := bv_ofNat_toNat_of_lt (by omega)
    exact pkAcc (by rw [this]; omega) (by rw [this]; omega)
  have r1 := symRun_reloc eJSym eJi (CodeAt.sub codeAt_SG_pack_sig 195 2 (by decide)) s hpc (by trivial)
  set u := eJSym.res.st.toState s _ with hu
  have ur : RegsPreserved [.x5] s u := regsPreserved_of_sym rfl s _
  have um : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have u2 := (ur .x2 (by decide)).trans hx
  have u5 : u.getReg .x5 = BitVec.ofNat 64 (N + 80) := by
    rw [hu, SymState.toState_getReg]; dsimp only [eJSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hx]; exact bv_ofNat_add N 80
  have up : u.pc = SG_PC_restore + BitVec.ofNat 64 (4 * 4) := by rw [hu, SymState.toState_pc]; dsimp only [eJSym.res, E.eval]; rfl
  have b0 : u.getReg .x2 + 0#64 = BitVec.ofNat 64 (N + 0) := by rw [u2]; exact bv_ofNat_add N 0
  have b8 : u.getReg .x2 + 8#64 = BitVec.ofNat 64 (N + 8) := by rw [u2]; exact bv_ofNat_add N 8
  have b16 : u.getReg .x2 + 16#64 = BitVec.ofNat 64 (N + 16) := by rw [u2]; exact bv_ofNat_add N 16
  have b24 : u.getReg .x2 + 24#64 = BitVec.ofNat 64 (N + 24) := by rw [u2]; exact bv_ofNat_add N 24
  have b32 : u.getReg .x2 + 32#64 = BitVec.ofNat 64 (N + 32) := by rw [u2]; exact bv_ofNat_add N 32
  have b40 : u.getReg .x2 + 40#64 = BitVec.ofNat 64 (N + 40) := by rw [u2]; exact bv_ofNat_add N 40
  have b48 : u.getReg .x2 + 48#64 = BitVec.ofNat 64 (N + 48) := by rw [u2]; exact bv_ofNat_add N 48
  have b56 : u.getReg .x2 + 56#64 = BitVec.ofNat 64 (N + 56) := by rw [u2]; exact bv_ofNat_add N 56
  have b64 : u.getReg .x2 + 64#64 = BitVec.ofNat 64 (N + 64) := by rw [u2]; exact bv_ofNat_add N 64
  have r2 := symRun_reloc eRSym eRi (CodeAt.sub codeAt_SG_restore 4 10 (by decide)) u up
    (by dsimp only [Result.obligs, Oblig.all, eRSym.res, Oblig.holds, Addr.eval, E.eval]
        rw [b0, b8, b16, b24, b32, b40, b48, b56, b64]
        exact ⟨hA 0 (by decide) rfl, hA 8 (by decide) rfl, hA 16 (by decide) rfl, hA 24 (by decide) rfl, hA 32 (by decide) rfl, hA 40 (by decide) rfl,
          hA 48 (by decide) rfl, hA 56 (by decide) rfl, hA 64 (by decide) rfl⟩)
  set v := eRSym.res.st.toState u _ with hv
  have vr : RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23] u v := regsPreserved_of_sym rfl u _
  have vm : ∀ a, v.getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
  have vp : v.pc = SG_PC_restore + BitVec.ofNat 64 (4 * 14) := by rw [hv, SymState.toState_pc]; dsimp only [eRSym.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  obtain ⟨m0, m8, m16, m24, m32, m40, m48, m56, m64⟩ := hs
  have v0 : v.getReg .x1 = s0.getReg .x1 := by
    rw [hv, SymState.toState_getReg]; dsimp only [eRSym.res, RegFile.get, E.eval]; rw [u2, um]; exact m0
  have v8 : v.getReg .x8 = s0.getReg .x8 := by
    rw [hv, SymState.toState_getReg]; dsimp only [eRSym.res, RegFile.get, E.eval, BinOp.eval]; rw [b8, um]; exact m8
  have v16 : v.getReg .x9 = s0.getReg .x9 := by
    rw [hv, SymState.toState_getReg]; dsimp only [eRSym.res, RegFile.get, E.eval, BinOp.eval]; rw [b16, um]; exact m16
  have v24 : v.getReg .x18 = s0.getReg .x18 := by
    rw [hv, SymState.toState_getReg]; dsimp only [eRSym.res, RegFile.get, E.eval, BinOp.eval]; rw [b24, um]; exact m24
  have v32 : v.getReg .x19 = s0.getReg .x19 := by
    rw [hv, SymState.toState_getReg]; dsimp only [eRSym.res, RegFile.get, E.eval, BinOp.eval]; rw [b32, um]; exact m32
  have v40 : v.getReg .x20 = s0.getReg .x20 := by
    rw [hv, SymState.toState_getReg]; dsimp only [eRSym.res, RegFile.get, E.eval, BinOp.eval]; rw [b40, um]; exact m40
  have v48 : v.getReg .x21 = s0.getReg .x21 := by
    rw [hv, SymState.toState_getReg]; dsimp only [eRSym.res, RegFile.get, E.eval, BinOp.eval]; rw [b48, um]; exact m48
  have v56 : v.getReg .x22 = s0.getReg .x22 := by
    rw [hv, SymState.toState_getReg]; dsimp only [eRSym.res, RegFile.get, E.eval, BinOp.eval]; rw [b56, um]; exact m56
  have v64 : v.getReg .x23 = s0.getReg .x23 := by
    rw [hv, SymState.toState_getReg]; dsimp only [eRSym.res, RegFile.get, E.eval, BinOp.eval]; rw [b64, um]; exact m64
  have v2 : v.getReg .x2 = s0.getReg .x2 := by rw [hv, SymState.toState_getReg]; dsimp only [eRSym.res, RegFile.get, E.eval]; rw [u5, h0]
  have r3 := Steps.of_ret codeAt_SG_restore 14 rfl v vp
  refine ⟨_, (r1.trans r2).trans r3, by rw [← v0]; rfl, fun r h => ?_, fun a => (vm a).trans (um a)⟩
  rw [MachineState.getReg_setPC]
  by_cases h1 : r ∈ [Reg.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · rw [vr r (by revert h h1; cases r <;> decide), ur r (by revert h h1; cases r <;> decide), hr r (by revert h h1; cases r <;> decide)]

theorem readBuffer_of_sigBytesAt {t : MachineState} {p : ParsedSig} (hsig : SigBytesAt t p 2789) : readBuffer t 80 S_BYTES = encodeSig p := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi' : i < 8 * 2789 := hi
  rw [readBuffer_getLsbD t 80 S_BYTES i hi, ← bv_ofNat_add, show BitVec.ofNat 64 80 + BitVec.ofNat 64 (i / 8) = 0x50#64 + BitVec.ofNat 64 (i / 8) from rfl,
    hsig (i / 8) (by omega), BitVec.getLsbD_extractLsb', decide_eq_true (Nat.mod_lt i (by decide)), Bool.true_and, show 8 * (i / 8) + i % 8 = i by omega]

/-! ### The whole routine -/

theorem packSig (s : MachineState) (hpc : s.pc = SG_PC_pack_sig) (p : ParsedSig) (hp : Encodable p) (hro : RodataAt s) (hsig : SigInMem s p)
    (hsp : StackOK s 80) (hhi : (s.getReg .x2).toNat ≤ RODATA_LO) :
    ∃ t k cyc, k ≤ 80000 ∧ cyc ≤ 80000 ∧ Steps signImage s k cyc t ∧ Ret s t callerClob [(80, 2872), (0x1800, 0x1fa0), stk s 80] ∧
      readBuffer t 80 S_BYTES = encodeSig p := by
  obtain ⟨h8, hlo, -⟩ := hsp
  have hhi' : (s.getReg .x2).toNat ≤ 0xfffb20 := hhi
  obtain ⟨N, hN⟩ : ∃ N, (s.getReg .x2).toNat = N + 80 := ⟨(s.getReg .x2).toNat - 80, by omega⟩
  have hx : s.getReg .x2 = BitVec.ofNat 64 (N + 80) := by rw [← hN, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hstk : stk s 80 = (N, N + 80) := by unfold stk; rw [hN, Nat.add_sub_cancel]
  obtain ⟨a, r1, ap, a2, ar, am, as⟩ := ps_prologue s hpc N (by omega) (by omega) hx
  have aS : SigInMem a p := sigInMem_of_memEqOutside hsig am (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; left; dsimp only; omega)
    (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; left; dsimp only; omega)
  have aO : RodataAt a := rodataAt_of_memEqOutside hro am (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; show N + 80 ≤ 0xfffb20; omega)
  obtain ⟨b, r2, bp, b19, br, bm, bd⟩ := ps_digs p hp a ap aS
  obtain ⟨c, kc, hkc, r3, cI, cF⟩ := ps_chains p b bp (sigInMem_of_memEqOutside aS bm (by decide) (by decide)) b19 bd
  obtain ⟨d, kd, hkd, r4, dI, dF⟩ := ps_nodes p hp c cI
  obtain ⟨e, ke, hke, r5, eI, eF⟩ := ps_rems p d dI
  obtain ⟨f, kf, hkf, r6, fI, fF⟩ := ps_salt p e eI
  have bf : Fr b f := ((cF.trans dF).trans eF).trans fF
  obtain ⟨ls, g, kg, cg, hkg, hcg, r7, gp, gr, gm, gl, gv⟩ := ps_horner_spec p hp f fI.pc (bf.ro (rodataAt_of_memEqOutside aO bm (by decide))) fI.digs fI.limbs fI.x19
  have gF : Fr f g := ⟨gr.pkWeaken (by decide), gm.pkWeaken (by decide)⟩
  obtain ⟨h, kh, hkh, r8, hp', hb, hF⟩ := ps_limbs p ls gv g gp ((gr .x8 (by decide)).trans fI.x8) (fI.out.of_memEqOutside (by decide) gm (by decide)) gl
  have bh : Fr b h := (bf.trans gF).trans hF
  have ah : MemEqOutside bodyRange a h := (bm.pkWeaken (by decide)).trans bh.2
  have far : ∀ o ≤ 64, h.getMem (BitVec.ofNat 64 (N + o)) = a.getMem (BitVec.ofNat 64 (N + o)) := fun o ho => ah _ fun r hr => by
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp only [bodyRange, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> (right; dsimp only; omega)
  have hS : Saved s h N := by
    obtain ⟨m0, m8, m16, m24, m32, m40, m48, m56, m64⟩ := as
    exact ⟨(far 0 (by decide)).trans m0, (far 8 (by decide)).trans m8, (far 16 (by decide)).trans m16, (far 24 (by decide)).trans m24, (far 32 (by decide)).trans m32,
      (far 40 (by decide)).trans m40, (far 48 (by decide)).trans m48, (far 56 (by decide)).trans m56, (far 64 (by decide)).trans m64⟩
  obtain ⟨t, r9, tp, tr, tm⟩ := ps_restore s h hp' N (by omega) (by omega) ((bh.1 .x2 (by decide)).trans ((br .x2 (by decide)).trans a2)) hS hx
    (((ar.pkWeaken (by decide)).pkComp (br.pkWeaken (by decide))).pkComp (bh.1.pkWeaken (by decide)))
  refine ⟨t, _, _, ?_, ?_, (((((((r1.trans r2).trans r3).trans r4).trans r5).trans r6).trans r7).trans r8).trans r9, ⟨tp, tr, ?_⟩,
    readBuffer_of_sigBytesAt (hb.memEq tm)⟩
  · omega
  · omega
  · rw [hstk]; intro x hx
    rw [tm, ah x fun r hr => hx r (by revert hr; simp only [bodyRange, List.mem_cons, List.not_mem_nil, or_false]; tauto), am x fun r hr => hx r (by
      simp only [List.mem_singleton] at hr; subst hr; simp)]

end ShrincsGolfCandidate.S2795.Machine.PackSig
