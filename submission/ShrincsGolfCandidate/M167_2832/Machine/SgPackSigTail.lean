import ShrincsGolfCandidate.M167_2832.Machine.Rodata
import ShrincsGolfCandidate.M167_2832.Machine.SgPackSigFields

/-!
# `M167_2832` `pack_sig` Merkle-Digit Groups (`SgPackSigTail.lean`)

Pure facts about the digit list, the call of `muladd_limbs32`, the homogeneous packing helper
`ps2_pack_homog` (`CODE_SG_ps_horner_body[102..109]`), and `ps_mix_spec`
(`CODE_SG_ps_horner_body[0..53]`): the 9 homogeneous Merkle groups covering digits `180..144`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgPackSigTail

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsSignR11
open ShrincsGolfCandidate.M167_2832.Machine.SgHtLeafSkipProof
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSubtreeBase
open ShrincsGolfCandidate.M167_2832.Machine.SgPackSigCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgPackSigR0
open ShrincsGolfCandidate.M167_2832.Machine.SgPackSigFields

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Pure Mixed-Radix & `muladd_limbs32` Call Helper -/

theorem bv_not_slt_zero {n : Nat} (hn : n < 2 ^ 63) :
    (!(BitVec.ofNat 64 n).slt 0#64) = true := by
  simp only [BitVec.slt, BitVec.toInt_eq_toNat_cond, bv_ofNat_toNat_of_lt (by omega : n < 2 ^ 64),
    show (0#64 : Word).toNat = 0 from rfl, Bool.not_eq_true', decide_eq_false_iff_not]
  split_ifs <;> omega

def tailVal (p : ParsedSig) (k : Nat) : Nat :=
  FracCodec.encode (smallRadList.drop k) ((smallDigitsOf p).drop k)

theorem smallRadList_getD_val :
    (∀ k < 11, smallRadList.getD k 0 = smallHeadRad k ∧ smallHeadRad k ≤ 1111186) ∧
    (∀ k, 11 ≤ k → k < 19 → smallRadList.getD k 0 = 143) ∧
    (∀ k, 19 ≤ k → k < 144 → smallRadList.getD k 0 = 135) := by
  have hget : ∀ (l1 l2 : List Nat) (k : Nat),
      (l1 ++ l2).getD k 0 = if k < l1.length then l1.getD k 0 else l2.getD (k - l1.length) 0 := by
    intro l1 l2 k; simp only [List.getD_eq_getElem?_getD, List.getElem?_append]; split_ifs <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · intro k hk; refine ⟨rfl, ?_⟩
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k' <;> first | omega | decide
  · intro k hk1 hk2; unfold smallRadList
    rw [hget]; simp only [List.length_cons, List.length_nil, show ¬ (k < 11) by omega, ↓reduceIte]
    rw [hget]; simp only [List.length_replicate, N_STEP1, show k - 11 < 8 by omega, ↓reduceIte]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, N_STEP1, show k - 11 < 8 by omega, ↓reduceIte, Option.getD_some, HI_1]
  · intro k hk1 hk2; unfold smallRadList
    rw [hget]; simp only [List.length_cons, List.length_nil, show ¬ (k < 11) by omega, ↓reduceIte]
    rw [hget]; simp only [List.length_replicate, N_STEP1, show ¬ (k - 11 < 8) by omega, ↓reduceIte]
    rw [hget]; simp only [List.length_replicate, N_CHAINS, show k - 11 - 8 < 125 by omega, ↓reduceIte]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, N_CHAINS, show k - 11 - 8 < 125 by omega, ↓reduceIte, Option.getD_some, HI_A]

theorem smallDigitsOf_len {p : ParsedSig} (hp : Encodable p) :
    (smallDigitsOf p).length = 181 := by
  have h := FracCodec.valid_length (smallDigitsOf_valid hp)
  rw [smallRadList_length] at h; exact h

theorem smallDigitsOf_lt_rad {p : ParsedSig} (hp : Encodable p) (k : Nat) (hk : k < 181) :
    (smallDigitsOf p).getD k 0 < smallRadList.getD k 0 := by
  have h := (FracCodec.valid_iff_getD smallRadList (smallDigitsOf p)).mp (smallDigitsOf_valid hp)
  exact h.2 k (by rw [smallDigitsOf_len hp]; exact hk)

theorem tailVal_step {p : ParsedSig} (hp : Encodable p) (k : Nat) (hk : k < 181) :
    tailVal p k = (smallDigitsOf p).getD k 0 + smallRadList.getD k 0 * tailVal p (k + 1) := by
  have hrl : k < smallRadList.length := by rw [smallRadList_length]; exact hk
  have hxl : k < (smallDigitsOf p).length := by rw [smallDigitsOf_len hp]; exact hk
  unfold tailVal
  rw [List.drop_eq_getElem_cons hrl, List.drop_eq_getElem_cons hxl, FracCodec.encode_cons]
  simp [List.getD_eq_getElem?_getD, hrl, hxl]

theorem tailVal_181 (p : ParsedSig) : tailVal p 181 = 0 := by
  unfold tailVal; rw [List.drop_eq_nil_of_le (by rw [smallRadList_length])]; rfl

set_option exponentiation.threshold 2048 in
theorem two_pow_small_le : 2 ^ (8 * SMALL_BYTES) ≤ 2 ^ (32 * 44) :=
  Nat.pow_le_pow_right (by decide) (by decide)

theorem tailVal_lt {p : ParsedSig} (hp : Encodable p) (k : Nat) (hk : k ≤ 181) :
    tailVal p k < 2 ^ (8 * SMALL_BYTES) := by
  have hsub : ∀ {rs xs : List Nat}, FracCodec.valid rs xs = true →
      ∀ j ≤ rs.length, FracCodec.encode (rs.drop j) (xs.drop j) < (rs.drop j).prod ∧
        (rs.drop j).prod ≤ rs.prod := by
    intro rs xs hv; induction rs generalizing xs with
    | nil => cases xs with
      | nil => intro j hj; simp at hj; subst hj; simp
      | cons _ _ => simp [FracCodec.valid] at hv
    | cons r rs ih => cases xs with
      | nil => simp [FracCodec.valid] at hv
      | cons x xs =>
        obtain ⟨hx, hv'⟩ := FracCodec.valid_cons.mp hv
        intro j hj
        cases j with
        | zero => exact ⟨FracCodec.encode_lt (FracCodec.valid_cons.mpr ⟨hx, hv'⟩), le_rfl⟩
        | succ j' =>
          obtain ⟨h1, h2⟩ := ih hv' j' (by simpa using hj)
          refine ⟨h1, le_trans h2 ?_⟩
          rw [List.prod_cons]; exact Nat.le_mul_of_pos_left _ (by omega)
  have h1 := hsub (smallDigitsOf_valid hp) k (by rw [smallRadList_length]; exact hk)
  exact lt_trans (lt_of_lt_of_le h1.1 h1.2) smallRadList_prod_lt

/-- Value of a homogeneous block of `cnt` digits starting at `baseIdx` with radix `rad`. -/
def homogVal (p : ParsedSig) (baseIdx rad : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (smallDigitsOf p).getD baseIdx 0 + rad * homogVal p (baseIdx + 1) rad k

theorem homogVal_succ_right (p : ParsedSig) (rad : Nat) :
    ∀ (k baseIdx : Nat),
      homogVal p baseIdx rad (k + 1) =
        homogVal p baseIdx rad k + (smallDigitsOf p).getD (baseIdx + k) 0 * rad ^ k
  | 0, baseIdx => by simp [homogVal]
  | k + 1, baseIdx => by
    conv_lhs => unfold homogVal
    conv_rhs => rw [homogVal]
    rw [homogVal_succ_right p rad k (baseIdx + 1), show baseIdx + 1 + k = baseIdx + (k + 1) by omega]
    ring

theorem homogVal_lt {p : ParsedSig} (hp : Encodable p) (rad : Nat) :
    ∀ (cnt baseIdx : Nat), baseIdx + cnt ≤ 181 →
      (∀ j < cnt, smallRadList.getD (baseIdx + j) 0 = rad) →
      homogVal p baseIdx rad cnt < rad ^ cnt
  | 0, _, _, _ => by simp [homogVal]
  | cnt + 1, baseIdx, hb, hr => by
    simp only [homogVal]
    have hd : (smallDigitsOf p).getD baseIdx 0 < rad := by
      have h := smallDigitsOf_lt_rad hp baseIdx (by omega)
      have hr0 := hr 0 (by omega); rw [Nat.add_zero] at hr0; rwa [hr0] at h
    have hrest : homogVal p (baseIdx + 1) rad cnt < rad ^ cnt :=
      homogVal_lt hp rad cnt (baseIdx + 1) (by omega) (fun j hj => by
        have h := hr (j + 1) (by omega); rwa [show baseIdx + (j + 1) = baseIdx + 1 + j by omega] at h)
    have hmul : rad * (homogVal p (baseIdx + 1) rad cnt + 1) ≤ rad * rad ^ cnt :=
      Nat.mul_le_mul_left rad hrest
    rw [Nat.mul_add, Nat.mul_one] at hmul
    rw [Nat.pow_succ']
    omega

theorem tailVal_homog {p : ParsedSig} (hp : Encodable p) (rad : Nat) :
    ∀ (cnt baseIdx : Nat), baseIdx + cnt ≤ 181 →
      (∀ j < cnt, smallRadList.getD (baseIdx + j) 0 = rad) →
      tailVal p baseIdx = tailVal p (baseIdx + cnt) * rad ^ cnt + homogVal p baseIdx rad cnt
  | 0, baseIdx, _, _ => by simp [homogVal]
  | cnt + 1, baseIdx, hb, hr => by
    rw [tailVal_step hp baseIdx (by omega)]
    have hr0 := hr 0 (by omega); rw [Nat.add_zero] at hr0; rw [hr0]
    have hih := tailVal_homog hp rad cnt (baseIdx + 1) (by omega) (fun j hj => by
      have h := hr (j + 1) (by omega); rwa [show baseIdx + (j + 1) = baseIdx + 1 + j by omega] at h)
    rw [hih, show baseIdx + 1 + cnt = baseIdx + (cnt + 1) by omega]
    simp only [homogVal]
    ring

/-- One `jal muladd_limbs32`. The value part is conditional, so the same lemma serves the untracked run. -/
theorem ps_call_muladd_cond {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcd : CodeAt image base code) (hmal : CodeAt image SG_PC_muladd_limbs32 CODE_muladd_limbs32)
    (idx : Nat) (w : BitVec 32) (imm : BitVec 21)
    (hw : code[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 imm)))
    (htgt : base + BitVec.ofNat 64 (4 * idx) + signExtend21 imm = SG_PC_muladd_limbs32)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx))
    (D carry : Nat) (ls : List Nat) (good : Prop)
    (hgood : good → D ≤ 2 ^ 32 ∧ carry < 2 ^ 32 ∧ FracCodec.ofLimbs ls * D + carry < 2 ^ (32 * 44) ∧
      s.getReg .x10 = BitVec.ofNat 64 D ∧ s.getReg .x11 = BitVec.ofNat 64 carry ∧ LimbsAt s ls) :
    ∃ t : MachineState,
      Steps image s 403 535 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x28, .x29] s t ∧
      MemEqOutside [(0x1800, 0x1960)] s t ∧
      (good → ∃ ls', LimbsAt t ls' ∧ FracCodec.ofLimbs ls' = FracCodec.ofLimbs ls * D + carry) := by
  have hjal := sg_jal hcd idx w imm hw hdec s hpc
  set s1 := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 imm)
  have hs1pc : s1.pc = SG_PC_muladd_limbs32 := by dsimp only [s1, MachineState.setPC]; rw [hpc, htgt]
  have hs1r : ∀ r, r ≠ .x1 → s1.getReg r = s.getReg r := fun r hr => by
    dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  have hs1m : ∀ a, s1.getMem a = s.getMem a := fun a => by
    dsimp only [s1]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hret : s1.getReg .x1 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * (idx + 1)) := by
    dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc]
    have h4 : base + BitVec.ofNat 64 (4 * idx) + 4#64 = base + BitVec.ofNat 64 (4 * (idx + 1)) := by
      rw [BitVec.add_assoc]; exact congrArg (base + ·) (by rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add, show 4 * idx + 4 = 4 * (idx + 1) by omega])
    rw [h4]; exact bv_ret_align hcd (idx + 1)
  have hregs : ∀ t : MachineState, RegsPreserved [.x5, .x6, .x7, .x28, .x29] s1 t →
      RegsPreserved [.x1, .x5, .x6, .x7, .x28, .x29] s t := fun t htpr r hr => by
    have hne1 : r ≠ .x1 := fun h => hr (h ▸ List.mem_cons_self ..)
    rw [htpr r (fun h => hr (List.mem_cons_of_mem _ h)), hs1r r hne1]
  by_cases hg : good
  · obtain ⟨hD, hcarry, hfit, ha0, ha1, hls⟩ := hgood hg
    obtain ⟨t, hst, htpc, htpr, htm, htls⟩ := muladdLimbs32_spec hmal D carry ls hD hcarry s1 hs1pc
      ((hs1r .x10 (by decide)).trans ha0) ((hs1r .x11 (by decide)).trans ha1)
      ⟨hls.1, hls.2.1, fun i hi => (hs1m _).trans (hls.2.2 i hi)⟩
    have hsp := FracCodec.mulAddLimbs32_spec D ls carry
    rw [hls.1] at hsp
    have hc0 : (FracCodec.mulAddLimbs32 D ls carry).2 = 0 := by
      by_contra hne
      have hge : 2 ^ (32 * 44) ≤ 2 ^ (32 * 44) * (FracCodec.mulAddLimbs32 D ls carry).2 :=
        Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hne)
      omega
    rw [hc0, Nat.mul_zero, Nat.add_zero] at hsp
    exact ⟨t, Steps.of_eq (hjal.trans hst) (by decide) (by decide), htpc.trans hret, hregs t htpr,
      fun a ha => (htm a ha).trans (hs1m a), fun _ => ⟨_, htls, hsp⟩⟩
  · obtain ⟨t, hst, htpc, htpr, htm⟩ := muladdLimbs32_steps_any hmal s1 hs1pc
    exact ⟨t, Steps.of_eq (hjal.trans hst) (by decide) (by decide), htpc.trans hret, hregs t htpr,
      fun a ha => (htm a ha).trans (hs1m a), fun h => absurd h hg⟩

/-- What a tracked run knows before and after each digit/group. -/
def TailGood (p : ParsedSig) (k : Nat) (s : MachineState) : Prop :=
  Encodable p ∧ SmallDigsAt s p ∧ ∃ ls, LimbsAt s ls ∧ FracCodec.ofLimbs ls = tailVal p k

theorem smallDigsAt_limbs {s t : MachineState} {p : ParsedSig} (h : SmallDigsAt s p)
    (hm : MemEqOutside [(0x1800, 0x1960)] s t) : SmallDigsAt t p :=
  h.of_memEqOutside hm (fun r hr => by simp at hr; subst hr; right; decide)

theorem LimbsAt.of_memEq {s t : MachineState} {ls : List Nat} (h : LimbsAt s ls)
    (hm : ∀ a, t.getMem a = s.getMem a) : LimbsAt t ls :=
  ⟨h.1, h.2.1, fun i hi => (hm _).trans (h.2.2 i hi)⟩

/-! ### `ps2_pack_homog` (`CODE_SG_ps_horner_body[102..109]`) -/

private def phInit : List (BitVec 32) := (CODE_SG_ps_horner_body.drop 102).take 1
private def phBody : List (BitVec 32) := (CODE_SG_ps_horner_body.drop 103).take 6

shrincs_block phInitSym := symRun {} phInit 0x1000#64 3
shrincs_block phBodySym := symRun {} phBody 0x1000#64 10

private theorem phIndepInit : allPcIndep phInit = true := rfl
private theorem phIndepBody : allPcIndep phBody = true := rfl

private theorem phPresInit : regFilePreserved [.x11] phInitSym.res.st.regs = true := rfl
private theorem phPresBody : regFilePreserved [.x5, .x7, .x11, .x14] phBodySym.res.st.regs = true := rfl

private theorem phMemInit : phInitSym.res.st.mem = [] := rfl
private theorem phMemBody : phBodySym.res.st.mem = [] := rfl

private theorem ps2_ph_loop {image : Image} (hc : PackSigCode image) (p : ParsedSig)
    (baseIdx rad : Nat) (hrad : 1 ≤ rad) (hradLt : rad < 2 ^ 32) (good : Prop) :
    ∀ (rem acc : Nat), rem > 0 → baseIdx + rem ≤ 181 →
    (good → acc * rad ^ rem + homogVal p baseIdx rad rem < 2 ^ 32) →
    ∀ (s : MachineState),
      s.pc = SG_PC_ps_horner_body + BitVec.ofNat 64 (4 * 103) →
      s.getReg .x5 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (baseIdx + rem - 1)) →
      s.getReg .x13 = BitVec.ofNat 64 rad →
      s.getReg .x14 = BitVec.ofNat 64 rem →
      (good → SmallDigsAt s p ∧ s.getReg .x11 = BitVec.ofNat 64 acc) →
      ∃ t : MachineState,
        Steps image s (6 * rem) (9 * rem) t ∧
        t.pc = SG_PC_ps_horner_body + BitVec.ofNat 64 (4 * 109) ∧
        RegsPreserved [.x5, .x7, .x11, .x14] s t ∧
        (∀ a, t.getMem a = s.getMem a) ∧
        (good → t.getReg .x11 = BitVec.ofNat 64 (acc * rad ^ rem + homogVal p baseIdx rad rem)) := by
  intro rem; induction rem with
  | zero => intro _ hpos; omega
  | succ rem' ih =>
    intro acc _ hbound hfit s hpc h5 h13 h14 hgood
    have hms : MEMORY_BYTES = 0x1000000 := rfl
    set base := SG_PC_ps_horner_body
    have hidx : baseIdx + (rem' + 1) - 1 = baseIdx + rem' := by omega
    have hptrN : (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (baseIdx + (rem' + 1) - 1))).toNat =
        0x1a00 + 8 * (baseIdx + rem') := by
      rw [hidx]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SMALL_DIGS]; omega
    have hst := symRun_reloc phBodySym phIndepBody (CodeAt.sub hc.horner 103 6 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, phBodySym.res, Oblig.holds, Addr.eval, E.eval]
          rw [h5, BitVec.add_zero]
          exact bgsAccessValid8 (by rw [hptrN]; omega) (by rw [hptrN]; omega))
    set s1 := phBodySym.res.st.toState s (phBodySym.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 103)) - 0x1000#64))
    have hs1pr : RegsPreserved [.x5, .x7, .x11, .x14] s s1 := regsPreserved_of_sym phPresBody s _
    have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil phMemBody s _
    set d := (smallDigitsOf p).getD (baseIdx + rem') 0
    have hacc' : good → acc * rad + d < 2 ^ 32 ∧
        (acc * rad + d) * rad ^ rem' + homogVal p baseIdx rad rem' =
          acc * rad ^ (rem' + 1) + homogVal p baseIdx rad (rem' + 1) := fun hg => by
      have hid : (acc * rad + d) * rad ^ rem' + homogVal p baseIdx rad rem' =
          acc * rad ^ (rem' + 1) + homogVal p baseIdx rad (rem' + 1) := by
        rw [homogVal_succ_right p rad rem' baseIdx]; dsimp only [d]; ring
      have hpow : 1 ≤ rad ^ rem' := Nat.one_le_pow rem' rad hrad
      have hle : acc * rad + d ≤ (acc * rad + d) * rad ^ rem' := Nat.le_mul_of_pos_right _ hpow
      have hlt := hfit hg
      exact ⟨by omega, hid⟩
    have hs1_11 : good → s1.getReg .x11 = BitVec.ofNat 64 (acc * rad + d) := fun hg => by
      obtain ⟨hdg, h11⟩ := hgood hg
      obtain ⟨hlt, _⟩ := hacc' hg
      have haccLt : acc < 2 ^ 32 := by
        have : acc ≤ acc * rad := Nat.le_mul_of_pos_right acc hrad
        omega
      have hdLt : d < 2 ^ 32 := by omega
      rw [SymState.toState_getReg]; dsimp only [phBodySym.res, RegFile.get, E.eval, BinOp.eval, Addr.eval]
      rw [h11, h13, h5, hidx, hdg (baseIdx + rem') (by unfold SMALL_DIGITS; omega)]
      apply BitVec.eq_of_toNat_eq
      have hmulLt : acc * rad < 2 ^ 64 := by omega
      have hsumLt : acc * rad + d < 2 ^ 64 := by omega
      rw [BitVec.toNat_add, BitVec.toNat_mul,
        bv_ofNat_toNat_of_lt (by omega : acc < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : rad < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by omega : d < 2 ^ 64),
        bv_ofNat_toNat_of_lt hsumLt,
        Nat.mod_eq_of_lt hmulLt, Nat.mod_eq_of_lt hsumLt]
    cases rem' with
    | zero =>
      have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 109) := by
        rw [SymState.toState_pc]; dsimp only [phBodySym.res]
        rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [h14]; decide)]
        dsimp only [E.eval]; exact bv_reloc_off base _ _ _ rfl
      refine ⟨s1, Steps.of_eq hst (by dsimp only [phBodySym.res]) (by dsimp only [phBodySym.res]),
        hs1pc, hs1pr, hs1m, fun hg => ?_⟩
      rw [hs1_11 hg]; congr 1
      have h := (hacc' hg).2
      simpa only [Nat.pow_zero, Nat.mul_one, homogVal, Nat.add_zero] using h
    | succ rem'' =>
      have hdec14 : BitVec.ofNat 64 (rem'' + 2) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (rem'' + 1) := by
        rw [show BitVec.ofNat 64 (rem'' + 2) = BitVec.ofNat 64 (rem'' + 1) + 1#64 from (bv_ofNat_add (rem'' + 1) 1).symm,
          BitVec.add_assoc, show (1#64 + 0xffffffffffffffff#64 : Word) = 0#64 from by decide, BitVec.add_zero]
      have hne0 : (BitVec.ofNat 64 (rem'' + 1) != 0#64) = true := by
        rw [bne_iff_ne]; intro heq; have htn := congrArg BitVec.toNat heq
        rw [bv_ofNat_toNat_of_lt (by omega), show (0#64 : Word).toNat = 0 from rfl] at htn; omega
      have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 103) := by
        rw [SymState.toState_pc]; dsimp only [phBodySym.res]
        rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [h14, hdec14, hne0])]
        dsimp only [E.eval]; exact bv_reloc_off base _ _ _ rfl
      have hs1_5 : s1.getReg .x5 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (baseIdx + (rem'' + 1) - 1)) := by
        rw [SymState.toState_getReg]; dsimp only [phBodySym.res, RegFile.get, E.eval, BinOp.eval]
        rw [h5, BitVec.add_assoc]
        have h8 : 8 * (baseIdx + (rem'' + 1 + 1) - 1) = 8 * (baseIdx + (rem'' + 1) - 1) + 8 := by omega
        rw [h8, ← bv_ofNat_add, BitVec.add_assoc,
          show (BitVec.ofNat 64 8 + 0xfffffffffffffff8#64 : Word) = 0#64 from by decide, BitVec.add_zero]
      have hs1_14 : s1.getReg .x14 = BitVec.ofNat 64 (rem'' + 1) := by
        rw [SymState.toState_getReg]; dsimp only [phBodySym.res, RegFile.get, E.eval, BinOp.eval]; rw [h14, hdec14]
      obtain ⟨t, hst2, htpc, htpr, htm2, ht11⟩ := ih (acc * rad + d) (by omega) (by omega)
        (fun hg => by rw [(hacc' hg).2]; exact hfit hg) s1 hs1pc hs1_5
        ((hs1pr .x13 (by simp)).trans h13) hs1_14
        (fun hg => ⟨fun k hk => (hs1m _).trans ((hgood hg).1 k hk), hs1_11 hg⟩)
      refine ⟨t, Steps.of_eq (hst.trans hst2) (by dsimp only [phBodySym.res]; omega) (by dsimp only [phBodySym.res]; omega),
        htpc, hs1pr.sgComp htpr, fun a => (htm2 a).trans (hs1m a), fun hg => ?_⟩
      rw [ht11 hg, (hacc' hg).2]

private theorem ps2_pack_homog_spec {image : Image} (hc : PackSigCode image) (p : ParsedSig)
    (baseIdx rad cnt : Nat) (hcnt : cnt > 0) (hrad : 1 ≤ rad) (hb : baseIdx + cnt ≤ 181)
    (hpowLt : rad ^ cnt < 2 ^ 32)
    (hr : ∀ j < cnt, smallRadList.getD (baseIdx + j) 0 = rad)
    (s : MachineState) (hpc : s.pc = SG_PC_ps_horner_body + BitVec.ofNat 64 (4 * 102))
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 (rad ^ cnt))
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 rad)
    (ha4 : s.getReg .x14 = BitVec.ofNat 64 cnt)
    (ht0 : s.getReg .x5 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (baseIdx + cnt - 1))) :
    ∃ t : MachineState,
      Steps image s (404 + 6 * cnt) (536 + 9 * cnt) t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x11, .x14, .x28, .x29] s t ∧
      MemEqOutside [(0x1800, 0x1960)] s t ∧
      (TailGood p (baseIdx + cnt) s → TailGood p baseIdx t) := by
  set base := SG_PC_ps_horner_body
  have hstI := symRun_reloc phInitSym phIndepInit (CodeAt.sub hc.horner 102 1 (by decide)) s hpc (by trivial)
  set s1 := phInitSym.res.st.toState s (phInitSym.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 102)) - 0x1000#64))
  have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 103) := by
    rw [SymState.toState_pc]; dsimp only [phInitSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hs1pr : RegsPreserved [.x11] s s1 := regsPreserved_of_sym phPresInit s _
  have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil phMemInit s _
  have hfit0 : TailGood p (baseIdx + cnt) s → 0 * rad ^ cnt + homogVal p baseIdx rad cnt < 2 ^ 32 := fun hg => by
    rw [Nat.zero_mul, Nat.zero_add]; exact lt_trans (homogVal_lt hg.1 rad cnt baseIdx hb hr) hpowLt
  have hradLt : rad < 2 ^ 32 := lt_of_le_of_lt (Nat.le_self_pow (by omega) rad) hpowLt
  obtain ⟨s2, hstL, hs2pc, hs2pr1, hs2m1, hs2_11⟩ :=
    ps2_ph_loop hc p baseIdx rad hrad hradLt (TailGood p (baseIdx + cnt) s) cnt 0 hcnt hb hfit0 s1 hs1pc
      ((hs1pr .x5 (by simp)).trans ht0) ((hs1pr .x13 (by simp)).trans ha3) ((hs1pr .x14 (by simp)).trans ha4)
      (fun hg => ⟨fun k hk => (hs1m _).trans (hg.2.1 k hk), by rw [SymState.toState_getReg]; rfl⟩)
  have hs2pr : RegsPreserved [.x5, .x7, .x11, .x14] s s2 := (hs1pr.sgWeaken (by decide)).sgComp hs2pr1
  have hs2m : ∀ a, s2.getMem a = s.getMem a := fun a => (hs2m1 a).trans (hs1m a)
  have hj := hts_j hc.horner 109 0xc30fe06f#32 0x1fe430#21 rfl rfl s2 hs2pc
  set s3 := s2.setPC (s2.pc + signExtend21 0x1fe430#21)
  have hs3pc : s3.pc = SG_PC_muladd_limbs32 := by dsimp only [s3, MachineState.setPC]; rw [hs2pc]; decide
  have hs3r : ∀ r, s3.getReg r = s2.getReg r := fun r => MachineState.getReg_setPC
  have hs3m : ∀ a, s3.getMem a = s.getMem a := fun a => (MachineState.getMem_setPC ..).trans (hs2m a)
  by_cases hg : TailGood p (baseIdx + cnt) s
  · obtain ⟨hp, hdg, ls, hls, hval⟩ := hg
    have hchunkLt : homogVal p baseIdx rad cnt < 2 ^ 32 :=
      lt_trans (homogVal_lt hp rad cnt baseIdx hb hr) hpowLt
    obtain ⟨t, hstM, htpc, htpr3, htm3, htls⟩ :=
      muladdLimbs32_spec hc.mal (rad ^ cnt) (homogVal p baseIdx rad cnt) ls (by omega) hchunkLt s3 hs3pc
        ((hs3r .x10).trans ((hs2pr .x10 (by simp)).trans ha0))
        (by rw [hs3r .x11, hs2_11 ⟨hp, hdg, ls, hls, hval⟩, Nat.zero_mul, Nat.zero_add])
        (LimbsAt.of_memEq hls hs3m)
    have htv := tailVal_homog hp rad cnt baseIdx hb hr
    have hsp := FracCodec.mulAddLimbs32_spec (rad ^ cnt) ls (homogVal p baseIdx rad cnt)
    rw [hls.1] at hsp
    have hfitL : FracCodec.ofLimbs ls * rad ^ cnt + homogVal p baseIdx rad cnt < 2 ^ (32 * 44) := by
      rw [hval, ← htv]; exact lt_of_lt_of_le (tailVal_lt hp baseIdx (by omega)) two_pow_small_le
    have hc0 : (FracCodec.mulAddLimbs32 (rad ^ cnt) ls (homogVal p baseIdx rad cnt)).2 = 0 := by
      by_contra hne
      have hge : 2 ^ (32 * 44) ≤ 2 ^ (32 * 44) * (FracCodec.mulAddLimbs32 (rad ^ cnt) ls (homogVal p baseIdx rad cnt)).2 :=
        Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hne)
      omega
    rw [hc0, Nat.mul_zero, Nat.add_zero] at hsp
    have htm : MemEqOutside [(0x1800, 0x1960)] s t := fun a ha => (htm3 a ha).trans (hs3m a)
    refine ⟨t, Steps.of_eq (((hstI.trans hstL).trans hj).trans hstM) (by dsimp only [phInitSym.res]; omega) (by dsimp only [phInitSym.res]; omega),
      by rw [htpc, hs3r .x1, hs2pr .x1 (by simp)],
      fun r hr => by rw [htpr3 r (fun h => hr (by revert h; cases r <;> decide)), hs3r r, hs2pr r (fun h => hr (by revert h; cases r <;> decide))],
      htm, fun _ => ⟨hp, smallDigsAt_limbs hdg htm, _, htls, by rw [hsp, hval, ← htv]⟩⟩
  · obtain ⟨t, hstM, htpc, htpr3, htm3⟩ := muladdLimbs32_steps_any hc.mal s3 hs3pc
    refine ⟨t, Steps.of_eq (((hstI.trans hstL).trans hj).trans hstM) (by dsimp only [phInitSym.res]; omega) (by dsimp only [phInitSym.res]; omega),
      by rw [htpc, hs3r .x1, hs2pr .x1 (by simp)],
      fun r hr => by rw [htpr3 r (fun h => hr (by revert h; cases r <;> decide)), hs3r r, hs2pr r (fun h => hr (by revert h; cases r <;> decide))],
      fun a ha => (htm3 a ha).trans (hs3m a), fun h => absurd h hg⟩

private theorem ps_call_homog {image : Image} (hc : PackSigCode image) (p : ParsedSig)
    (idx : Nat) (w : BitVec 32) (imm : BitVec 21)
    (hw : CODE_SG_ps_horner_body[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x1 imm)))
    (htgt : SG_PC_ps_horner_body + BitVec.ofNat 64 (4 * idx) + signExtend21 imm = SG_PC_ps_horner_body + BitVec.ofNat 64 (4 * 102))
    (baseIdx rad cnt : Nat) (hcnt : cnt > 0) (hrad : 1 ≤ rad) (hb : baseIdx + cnt ≤ 181)
    (hpowLt : rad ^ cnt < 2 ^ 32)
    (hr : ∀ j < cnt, smallRadList.getD (baseIdx + j) 0 = rad)
    (s : MachineState) (hpc : s.pc = SG_PC_ps_horner_body + BitVec.ofNat 64 (4 * idx))
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 (rad ^ cnt))
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 rad)
    (ha4 : s.getReg .x14 = BitVec.ofNat 64 cnt)
    (ht0 : s.getReg .x5 = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (baseIdx + cnt - 1))) :
    ∃ t : MachineState,
      Steps image s (405 + 6 * cnt) (537 + 9 * cnt) t ∧
      t.pc = SG_PC_ps_horner_body + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      RegsPreserved callerClob s t ∧
      MemEqOutside [(0x1800, 0x1960)] s t ∧
      (TailGood p (baseIdx + cnt) s → TailGood p baseIdx t) := by
  have hjal := sg_jal hc.horner idx w imm hw hdec s hpc
  set s1 := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 imm)
  have hs1pc : s1.pc = SG_PC_ps_horner_body + BitVec.ofNat 64 (4 * 102) := by
    dsimp only [s1, MachineState.setPC]; rw [hpc, htgt]
  have hs1r : ∀ r, r ≠ .x1 → s1.getReg r = s.getReg r := fun r hr' => by
    dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr'.symm]
  have hs1m : ∀ a, s1.getMem a = s.getMem a := fun a => by
    dsimp only [s1]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  obtain ⟨t, hst, htpc, htpr, htm, hG⟩ :=
    ps2_pack_homog_spec hc p baseIdx rad cnt hcnt hrad hb hpowLt hr s1 hs1pc
      ((hs1r .x10 (by decide)).trans ha0) ((hs1r .x13 (by decide)).trans ha3)
      ((hs1r .x14 (by decide)).trans ha4) ((hs1r .x5 (by decide)).trans ht0)
  have hret : s1.getReg .x1 &&& ~~~1#64 = SG_PC_ps_horner_body + BitVec.ofNat 64 (4 * (idx + 1)) := by
    dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc]
    have h4 : SG_PC_ps_horner_body + BitVec.ofNat 64 (4 * idx) + 4#64 =
        SG_PC_ps_horner_body + BitVec.ofNat 64 (4 * (idx + 1)) := by
      rw [BitVec.add_assoc]; exact congrArg (SG_PC_ps_horner_body + ·) (by
        rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add, show 4 * idx + 4 = 4 * (idx + 1) by omega])
    rw [h4]; exact bv_ret_align hc.horner (idx + 1)
  refine ⟨t, Steps.of_eq (hjal.trans hst) (by omega) (by omega), htpc.trans hret,
    fun r hr' => by rw [htpr r (fun h => hr' (by revert h; cases r <;> decide)), hs1r r (fun h => hr' (by subst h; decide))],
    fun a ha => (htm a ha).trans (hs1m a), fun hg => ?_⟩
  obtain ⟨hp, hdg, ls, hls, hv⟩ := hg
  exact hG ⟨hp, fun k hk => (hs1m _).trans (hdg k hk), ls, LimbsAt.of_memEq hls hs1m, hv⟩

/-! ### 9 Homogeneous Merkle Groups (`CODE_SG_ps_horner_body[0..53]`) -/

private def phGrp0 : List (BitVec 32) := (CODE_SG_ps_horner_body.drop 0).take 5
private def phGrp1 : List (BitVec 32) := (CODE_SG_ps_horner_body.drop 6).take 5
private def phGrp2 : List (BitVec 32) := (CODE_SG_ps_horner_body.drop 12).take 5
private def phGrp3 : List (BitVec 32) := (CODE_SG_ps_horner_body.drop 18).take 5
private def phGrp4 : List (BitVec 32) := (CODE_SG_ps_horner_body.drop 24).take 5
private def phGrp5 : List (BitVec 32) := (CODE_SG_ps_horner_body.drop 30).take 5
private def phGrp6 : List (BitVec 32) := (CODE_SG_ps_horner_body.drop 36).take 5
private def phGrp7 : List (BitVec 32) := (CODE_SG_ps_horner_body.drop 42).take 5
private def phGrp8 : List (BitVec 32) := (CODE_SG_ps_horner_body.drop 48).take 5

shrincs_block phGrp0Sym := symRun {} phGrp0 0x1000#64 8
shrincs_block phGrp1Sym := symRun {} phGrp1 0x1000#64 8
shrincs_block phGrp2Sym := symRun {} phGrp2 0x1000#64 8
shrincs_block phGrp3Sym := symRun {} phGrp3 0x1000#64 8
shrincs_block phGrp4Sym := symRun {} phGrp4 0x1000#64 8
shrincs_block phGrp5Sym := symRun {} phGrp5 0x1000#64 8
shrincs_block phGrp6Sym := symRun {} phGrp6 0x1000#64 8
shrincs_block phGrp7Sym := symRun {} phGrp7 0x1000#64 8
shrincs_block phGrp8Sym := symRun {} phGrp8 0x1000#64 8

private theorem phIndepGrp0 : allPcIndep phGrp0 = true := rfl
private theorem phIndepGrp1 : allPcIndep phGrp1 = true := rfl
private theorem phIndepGrp2 : allPcIndep phGrp2 = true := rfl
private theorem phIndepGrp3 : allPcIndep phGrp3 = true := rfl
private theorem phIndepGrp4 : allPcIndep phGrp4 = true := rfl
private theorem phIndepGrp5 : allPcIndep phGrp5 = true := rfl
private theorem phIndepGrp6 : allPcIndep phGrp6 = true := rfl
private theorem phIndepGrp7 : allPcIndep phGrp7 = true := rfl
private theorem phIndepGrp8 : allPcIndep phGrp8 = true := rfl

private theorem phPresGrp0 : regFilePreserved [.x5, .x10, .x13, .x14] phGrp0Sym.res.st.regs = true := rfl
private theorem phPresGrp1 : regFilePreserved [.x5, .x10, .x13, .x14] phGrp1Sym.res.st.regs = true := rfl
private theorem phPresGrp2 : regFilePreserved [.x5, .x10, .x13, .x14] phGrp2Sym.res.st.regs = true := rfl
private theorem phPresGrp3 : regFilePreserved [.x5, .x10, .x13, .x14] phGrp3Sym.res.st.regs = true := rfl
private theorem phPresGrp4 : regFilePreserved [.x5, .x10, .x13, .x14] phGrp4Sym.res.st.regs = true := rfl
private theorem phPresGrp5 : regFilePreserved [.x5, .x10, .x13, .x14] phGrp5Sym.res.st.regs = true := rfl
private theorem phPresGrp6 : regFilePreserved [.x5, .x10, .x13, .x14] phGrp6Sym.res.st.regs = true := rfl
private theorem phPresGrp7 : regFilePreserved [.x5, .x10, .x13, .x14] phGrp7Sym.res.st.regs = true := rfl
private theorem phPresGrp8 : regFilePreserved [.x5, .x10, .x13, .x14] phGrp8Sym.res.st.regs = true := rfl

private theorem phMemGrp0 : phGrp0Sym.res.st.mem = [] := rfl
private theorem phMemGrp1 : phGrp1Sym.res.st.mem = [] := rfl
private theorem phMemGrp2 : phGrp2Sym.res.st.mem = [] := rfl
private theorem phMemGrp3 : phGrp3Sym.res.st.mem = [] := rfl
private theorem phMemGrp4 : phGrp4Sym.res.st.mem = [] := rfl
private theorem phMemGrp5 : phGrp5Sym.res.st.mem = [] := rfl
private theorem phMemGrp6 : phGrp6Sym.res.st.mem = [] := rfl
private theorem phMemGrp7 : phGrp7Sym.res.st.mem = [] := rfl
private theorem phMemGrp8 : phGrp8Sym.res.st.mem = [] := rfl

private theorem merkleRad_grps :
    (∀ j < 3, smallRadList.getD (178 + j) 0 = 68) ∧
    (∀ j < 4, smallRadList.getD (174 + j) 0 = 68) ∧
    (∀ j < 4, smallRadList.getD (170 + j) 0 = 45) ∧
    (∀ j < 4, smallRadList.getD (166 + j) 0 = 68) ∧
    (∀ j < 5, smallRadList.getD (161 + j) 0 = 45) ∧
    (∀ j < 4, smallRadList.getD (157 + j) 0 = 68) ∧
    (∀ j < 5, smallRadList.getD (152 + j) 0 = 45) ∧
    (∀ j < 4, smallRadList.getD (148 + j) 0 = 68) ∧
    (∀ j < 4, smallRadList.getD (144 + j) 0 = 45) := by decide +kernel

private theorem ps_run_grp {image : Image} (hc : PackSigCode image) (p : ParsedSig)
    (g baseIdx rad cnt : Nat) (hcnt : cnt > 0) (hrad : 1 ≤ rad) (hb : baseIdx + cnt ≤ 181)
    (hpowLt : rad ^ cnt < 2 ^ 32)
    (hr : ∀ j < cnt, smallRadList.getD (baseIdx + j) 0 = rad)
    {r : Result}
    (hrun : symRun {} ((CODE_SG_ps_horner_body.drop (6 * g)).take 5) 0x1000#64 8 = some r)
    (hind : allPcIndep ((CODE_SG_ps_horner_body.drop (6 * g)).take 5) = true)
    (hpres : regFilePreserved [.x5, .x10, .x13, .x14] r.st.regs = true)
    (hmem : r.st.mem = [])
    (hob : ∀ s : MachineState, r.obligs s)
    (hst5 : r.steps = 5 ∧ r.cycles = 5)
    (hpc5 : ∀ s : MachineState, r.pc.eval s = 0x1014#64)
    (ha0 : ∀ s : MachineState, (r.st.regs.get .x10).eval s = BitVec.ofNat 64 (rad ^ cnt))
    (ha3 : ∀ s : MachineState, (r.st.regs.get .x13).eval s = BitVec.ofNat 64 rad)
    (ha4 : ∀ s : MachineState, (r.st.regs.get .x14).eval s = BitVec.ofNat 64 cnt)
    (ht0 : ∀ s : MachineState, s.getReg .x19 = ADDR_SMALL_DIGS →
      (r.st.regs.get .x5).eval s = ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (baseIdx + cnt - 1)))
    (w : BitVec 32) (imm : BitVec 21)
    (hsub : 6 * g + 5 ≤ CODE_SG_ps_horner_body.length)
    (hw : CODE_SG_ps_horner_body[6 * g + 5]? = some w)
    (hdec : decodeInstruction w = some (.base (.JAL .x1 imm)))
    (htgt : SG_PC_ps_horner_body + BitVec.ofNat 64 (4 * (6 * g + 5)) + signExtend21 imm =
      SG_PC_ps_horner_body + BitVec.ofNat 64 (4 * 102))
    (s : MachineState) (hpc : s.pc = SG_PC_ps_horner_body + BitVec.ofNat 64 (4 * (6 * g)))
    (h19 : s.getReg .x19 = ADDR_SMALL_DIGS) :
    ∃ t : MachineState,
      Steps image s (410 + 6 * cnt) (542 + 9 * cnt) t ∧
      t.pc = SG_PC_ps_horner_body + BitVec.ofNat 64 (4 * (6 * (g + 1))) ∧
      RegsPreserved callerClob s t ∧
      MemEqOutside [(0x1800, 0x1960)] s t ∧
      (TailGood p (baseIdx + cnt) s → TailGood p baseIdx t) := by
  set base := SG_PC_ps_horner_body
  have hstP := symRun_reloc hrun hind (CodeAt.sub hc.horner (6 * g) 5 hsub) s hpc (hob s)
  set s1 := r.st.toState s (r.pc.eval s + ((base + BitVec.ofNat 64 (4 * (6 * g))) - 0x1000#64))
  have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * (6 * g + 5)) := by
    rw [SymState.toState_pc, hpc5 s]
    apply BitVec.eq_of_toNat_eq
    have h6g : 6 * g < 110 := by have : CODE_SG_ps_horner_body.length = 110 := rfl; omega
    simp only [base, SG_PC_ps_horner_body, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hs1pr : RegsPreserved [.x5, .x10, .x13, .x14] s s1 := regsPreserved_of_sym hpres s _
  have hs1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil hmem s _
  obtain ⟨t, hstC, htpc, htpr, htm, hG⟩ :=
    ps_call_homog hc p (6 * g + 5) w imm hw hdec htgt baseIdx rad cnt hcnt hrad hb hpowLt hr s1 hs1pc
      (by rw [SymState.toState_getReg]; exact ha0 s)
      (by rw [SymState.toState_getReg]; exact ha3 s)
      (by rw [SymState.toState_getReg]; exact ha4 s)
      (by rw [SymState.toState_getReg]; exact ht0 s h19)
  refine ⟨t, Steps.of_eq (hstP.trans hstC) (by rw [hst5.1]; omega) (by rw [hst5.2]; omega),
    by simpa [show 6 * g + 5 + 1 = 6 * (g + 1) by omega] using htpc,
    (hs1pr.sgWeaken (by decide)).sgComp htpr,
    fun a ha => (htm a ha).trans (hs1m a), fun hg => ?_⟩
  obtain ⟨hp, hdg, ls, hls, hv⟩ := hg
  exact hG ⟨hp, fun k hk => (hs1m _).trans (hdg k hk), ls, LimbsAt.of_memEq hls hs1m, hv⟩

/-- `CODE_SG_ps_horner_body[0..53]`: packs all 37 Merkle digits (`180..144`) in 9 homogeneous groups. -/
theorem ps_mix_spec {image : Image} (hc : PackSigCode image) (p : ParsedSig)
    (s : MachineState) (hpc : s.pc = SG_PC_ps_horner_body) (h19 : s.getReg .x19 = ADDR_SMALL_DIGS) :
    ∃ t : MachineState,
      Steps image s 3912 5211 t ∧
      t.pc = SG_PC_ps_horner_body + BitVec.ofNat 64 (4 * 54) ∧
      RegsPreserved callerClob s t ∧
      MemEqOutside [(0x1800, 0x1960)] s t ∧
      (TailGood p 181 s → TailGood p 144 t) := by
  have hmr := merkleRad_grps
  obtain ⟨s1, hst1, hs1pc, hs1pr, hs1m, hs1G⟩ := ps_run_grp hc p 0 178 68 3 (by decide) (by decide) (by decide) (by decide) hmr.1
    phGrp0Sym phIndepGrp0 phPresGrp0 phMemGrp0 (fun _ => trivial) ⟨rfl, rfl⟩ (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun u hu => by dsimp only [phGrp0Sym.res, RegFile.get, E.eval, BinOp.eval]; rw [hu])
    0x184000ef#32 0x184#21 (by decide) rfl rfl (by decide) s (by simpa using hpc) h19
  obtain ⟨s2, hst2, hs2pc, hs2pr, hs2m, hs2G⟩ := ps_run_grp hc p 1 174 68 4 (by decide) (by decide) (by decide) (by decide) hmr.2.1
    phGrp1Sym phIndepGrp1 phPresGrp1 phMemGrp1 (fun _ => trivial) ⟨rfl, rfl⟩ (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun u hu => by dsimp only [phGrp1Sym.res, RegFile.get, E.eval, BinOp.eval]; rw [hu])
    0x16c000ef#32 0x16c#21 (by decide) rfl rfl (by decide) s1 hs1pc ((hs1pr .x19 (by decide)).trans h19)
  obtain ⟨s3, hst3, hs3pc, hs3pr, hs3m, hs3G⟩ := ps_run_grp hc p 2 170 45 4 (by decide) (by decide) (by decide) (by decide) hmr.2.2.1
    phGrp2Sym phIndepGrp2 phPresGrp2 phMemGrp2 (fun _ => trivial) ⟨rfl, rfl⟩ (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun u hu => by dsimp only [phGrp2Sym.res, RegFile.get, E.eval, BinOp.eval]; rw [hu])
    0x154000ef#32 0x154#21 (by decide) rfl rfl (by decide) s2 hs2pc ((hs2pr .x19 (by decide)).trans ((hs1pr .x19 (by decide)).trans h19))
  obtain ⟨s4, hst4, hs4pc, hs4pr, hs4m, hs4G⟩ := ps_run_grp hc p 3 166 68 4 (by decide) (by decide) (by decide) (by decide) hmr.2.2.2.1
    phGrp3Sym phIndepGrp3 phPresGrp3 phMemGrp3 (fun _ => trivial) ⟨rfl, rfl⟩ (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun u hu => by dsimp only [phGrp3Sym.res, RegFile.get, E.eval, BinOp.eval]; rw [hu])
    0x13c000ef#32 0x13c#21 (by decide) rfl rfl (by decide) s3 hs3pc
    ((hs3pr .x19 (by decide)).trans ((hs2pr .x19 (by decide)).trans ((hs1pr .x19 (by decide)).trans h19)))
  have h19_4 : s4.getReg .x19 = ADDR_SMALL_DIGS :=
    (hs4pr .x19 (by decide)).trans ((hs3pr .x19 (by decide)).trans ((hs2pr .x19 (by decide)).trans ((hs1pr .x19 (by decide)).trans h19)))
  obtain ⟨s5, hst5, hs5pc, hs5pr, hs5m, hs5G⟩ := ps_run_grp hc p 4 161 45 5 (by decide) (by decide) (by decide) (by decide) hmr.2.2.2.2.1
    phGrp4Sym phIndepGrp4 phPresGrp4 phMemGrp4 (fun _ => trivial) ⟨rfl, rfl⟩ (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun u hu => by dsimp only [phGrp4Sym.res, RegFile.get, E.eval, BinOp.eval]; rw [hu])
    0x124000ef#32 0x124#21 (by decide) rfl rfl (by decide) s4 hs4pc h19_4
  obtain ⟨s6, hst6, hs6pc, hs6pr, hs6m, hs6G⟩ := ps_run_grp hc p 5 157 68 4 (by decide) (by decide) (by decide) (by decide) hmr.2.2.2.2.2.1
    phGrp5Sym phIndepGrp5 phPresGrp5 phMemGrp5 (fun _ => trivial) ⟨rfl, rfl⟩ (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun u hu => by dsimp only [phGrp5Sym.res, RegFile.get, E.eval, BinOp.eval]; rw [hu])
    0x10c000ef#32 0x10c#21 (by decide) rfl rfl (by decide) s5 hs5pc ((hs5pr .x19 (by decide)).trans h19_4)
  obtain ⟨s7, hst7, hs7pc, hs7pr, hs7m, hs7G⟩ := ps_run_grp hc p 6 152 45 5 (by decide) (by decide) (by decide) (by decide) hmr.2.2.2.2.2.2.1
    phGrp6Sym phIndepGrp6 phPresGrp6 phMemGrp6 (fun _ => trivial) ⟨rfl, rfl⟩ (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun u hu => by dsimp only [phGrp6Sym.res, RegFile.get, E.eval, BinOp.eval]; rw [hu])
    0x0f4000ef#32 0xf4#21 (by decide) rfl rfl (by decide) s6 hs6pc ((hs6pr .x19 (by decide)).trans ((hs5pr .x19 (by decide)).trans h19_4))
  obtain ⟨s8, hst8, hs8pc, hs8pr, hs8m, hs8G⟩ := ps_run_grp hc p 7 148 68 4 (by decide) (by decide) (by decide) (by decide) hmr.2.2.2.2.2.2.2.1
    phGrp7Sym phIndepGrp7 phPresGrp7 phMemGrp7 (fun _ => trivial) ⟨rfl, rfl⟩ (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun u hu => by dsimp only [phGrp7Sym.res, RegFile.get, E.eval, BinOp.eval]; rw [hu])
    0x0dc000ef#32 0xdc#21 (by decide) rfl rfl (by decide) s7 hs7pc
    ((hs7pr .x19 (by decide)).trans ((hs6pr .x19 (by decide)).trans ((hs5pr .x19 (by decide)).trans h19_4)))
  obtain ⟨t, hst9, htpc, htpr, htm, htG⟩ := ps_run_grp hc p 8 144 45 4 (by decide) (by decide) (by decide) (by decide) hmr.2.2.2.2.2.2.2.2
    phGrp8Sym phIndepGrp8 phPresGrp8 phMemGrp8 (fun _ => trivial) ⟨rfl, rfl⟩ (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun u hu => by dsimp only [phGrp8Sym.res, RegFile.get, E.eval, BinOp.eval]; rw [hu])
    0x0c4000ef#32 0xc4#21 (by decide) rfl rfl (by decide) s8 hs8pc
    ((hs8pr .x19 (by decide)).trans ((hs7pr .x19 (by decide)).trans ((hs6pr .x19 (by decide)).trans ((hs5pr .x19 (by decide)).trans h19_4))))
  exact ⟨t, Steps.of_eq ((((((((hst1.trans hst2).trans hst3).trans hst4).trans hst5).trans hst6).trans hst7).trans hst8).trans hst9) rfl rfl,
    htpc,
    (((((((hs1pr.sgComp hs2pr).sgComp hs3pr).sgComp hs4pr).sgComp hs5pr).sgComp hs6pr).sgComp hs7pr).sgComp hs8pr).sgComp htpr,
    (((((((hs1m.trans hs2m).trans hs3m).trans hs4m).trans hs5m).trans hs6m).trans hs7m).trans hs8m).trans htm,
    fun hg => htG (hs8G (hs7G (hs6G (hs5G (hs4G (hs3G (hs2G (hs1G hg))))))))⟩

end ShrincsGolfCandidate.M167_2832.Machine.SgPackSigTail
