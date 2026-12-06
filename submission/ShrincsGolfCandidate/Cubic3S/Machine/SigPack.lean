import ShrincsGolfCandidate.Lib.FracCodec
import ShrincsGolfCandidate.Cubic3S.Params
import ShrincsGolfCandidate.Cubic3S.Wire
import ShrincsGolfCandidate.Cubic3S.Machine.Base
import ShrincsGolfCandidate.Cubic3S.Machine.StepMem
import ShrincsGolfCandidate.Cubic3S.Machine.SigMem

/-!
# `Cubic3S` (`S = 2,851 B`) Signature Packing (`SigPack.lean`)

Exact `Steps` and `SimRun` refinement for `SG_CODE_pack_sig` (`188` insns at
`SG_PC_pack_sig = 0x15cc#64` in `signImage`) ↔ `Cubic3S.Wire.encodeSig`:
- Zeroes `37` limbs at `ADDR_LIMBS` (`0x1600`), then packs `177` `hi` digits from `NARR[0..176]`
  and `4` HT counters from `ADDR_CTRS` (`0x1340`) into `LIMBS` via `muladd_limbs`.
- Writes `1,161`-bit `SMALL` from `LIMBS`, `R97` from `NARR[177]`, and `177` `lo` parts from
  `NARR[0..176]` into zero-initialized `SIG` (`0x50`) via `put_bits`.
- Produces `readBuffer t LAYOUT_SIG S_BYTES = encodeSig p` (preserving `RoDataAt` and memory
  outside `SIG`, `LIMBS`, and stack `[sp - 64, sp)`), with `≤ 27,299` steps and `≤ 32,996` cycles.
-/

namespace ShrincsGolfCandidate.Cubic3S.Machine.SigPack

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Lib
open ShrincsGolfCandidate.Lib.Rv
open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Wire
open ShrincsGolfCandidate.Cubic3S.Machine.Images
open ShrincsGolfCandidate.Cubic3S.Machine.AutoLayout
open ShrincsGolfCandidate.Cubic3S.Machine.Base
open ShrincsGolfCandidate.Cubic3S.Machine.StepMem
open ShrincsGolfCandidate.Cubic3S.Machine.SigMem

/-! ### 1. State Predicates (`CtrsAt`, `NarrSigAt`) & Local `RODATA` Counter Helper -/

def CtrsAt (s : MachineState) (ctrs : Fin D_LAYERS → Nat) : Prop :=
  ∀ l : Fin D_LAYERS,
    s.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) = BitVec.ofNat 64 (ctrs l)

def NarrSigAt (s : MachineState) (p : ParsedSig) : Prop :=
  (∀ k : Fin STEP1_SLOTS, NarrAt s k.val (p.step1 k)) ∧
  (∀ k : Fin CHAIN_SLOTS, NarrAt s (STEP1_SLOTS + k.val) (p.chains k)) ∧
  (∀ k : Fin MERKLE_SLOTS, NarrAt s (STEP1_SLOTS + CHAIN_SLOTS + k.val) (p.merkle k)) ∧
  NarrAt s TOTAL_NODES (p.r.zeroExtend 129)

private def roByte (off : Nat) : BitVec 8 := roData.getD off 0#8
private def roU16  (off : Nat) : BitVec 16 := roByte (off + 1) ++ roByte off
private def roU32  (off : Nat) : BitVec 32 := roU16 (off + 2) ++ roU16 off
private def roU64  (off : Nat) : BitVec 64 := roU32 (off + 4) ++ roU32 off

private theorem getByte_eq_extractByte_of_aligned (s : MachineState) (a : Word) (k : Nat)
    (hal : a.toNat % 8 = 0) (hk : k < 8) (hbound : a.toNat + 8 < 2 ^ 64) :
    s.getByte (a + BitVec.ofNat 64 k) = extractByte (s.getMem a) k := by
  have h := getByte_aligned_eq s a hal 0 k hk (by omega)
  have h1 : BitVec.ofNat 64 (a.toNat + (8 * 0 + k)) = a + BitVec.ofNat 64 k := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rw [← h1, h, show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]

private theorem roData_getMem {s : MachineState} (h : RoDataAt s) (off : Nat)
    (hal : off % 8 = 0) (hlt : off + 8 ≤ RODATA_LEN) :
    s.getMem (RODATA_BASE + BitVec.ofNat 64 off) = roU64 off := by
  set a := RODATA_BASE + BitVec.ofNat 64 off
  have ha_toNat : a.toNat = RODATA_LO + off := roData_addr_toNat off (by unfold RODATA_LEN at *; omega)
  have ha_al : a.toNat % 8 = 0 := by rw [ha_toNat, RODATA_LO]; omega
  have ha_bd : a.toNat + 8 < 2 ^ 64 := by rw [ha_toNat, RODATA_LO, RODATA_LEN] at *; omega
  have hbyte : ∀ k < 8, extractByte (s.getMem a) k = roByte (off + k) := by
    intro k hk
    rw [← getByte_eq_extractByte_of_aligned s a k ha_al hk ha_bd]
    have haddr : a + BitVec.ofNat 64 k = RODATA_BASE + BitVec.ofNat 64 (off + k) := by
      simp only [a, BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      unfold RODATA_LEN at hlt; omega
    rw [haddr]
    exact h (off + k) (by omega)
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb := congrArg (fun b : BitVec 8 => b.getLsbD (i % 8)) (hbyte (i / 8) (by omega))
  rw [extractByte_getLsbD] at hb
  have hlt8 : i % 8 < 8 := Nat.mod_lt i (by decide)
  have hdiv : i / 8 * 8 + i % 8 = i := by omega
  simp only [hlt8, decide_true, Bool.true_and, hdiv] at hb
  rw [hb]
  have hk : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 ∨
            i / 8 = 4 ∨ i / 8 = 5 ∨ i / 8 = 6 ∨ i / 8 = 7 := by omega
  rcases hk with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 <;>
    · simp only [roU64, roU32, roU16, BitVec.getLsbD_append]
      have hi' : 8 * (i / 8) ≤ i ∧ i < 8 * (i / 8) + 8 := by omega
      rw [h0] at hi'
      repeat' (split_ifs <;> try omega)
      all_goals (congr 2 <;> omega)

set_option maxRecDepth 200000 in
private theorem ro_htMaxCtr (l : Fin 4) :
    roU64 (400 + 64 * l.val + 0x20) = BitVec.ofNat 64 (htMaxCtr l.val) := by
  fin_cases l <;> decide

private theorem roData_htMaxCtr {s : MachineState} (h : RoDataAt s) (l : Fin 4) :
    s.getMem (RODATA_BASE + BitVec.ofNat 64 (400 + 64 * l.val + 32)) =
      BitVec.ofNat 64 (htMaxCtr l.val) := by
  have h1 := roData_getMem h (400 + 64 * l.val + 0x20) (by omega) (by unfold RODATA_LEN; omega)
  rw [h1, ro_htMaxCtr l]

/-! ### 2. Pure Codec, Node-Extraction, and `SigBit` ↔ `encodeSig` Lemmas -/

def chunkRadices : List Nat :=
  [htMaxCtr 0, htMaxCtr 1, htMaxCtr 2, htMaxCtr 3, 141 ^ 4, 141] ++
  List.replicate 34 (67 ^ 5) ++ [67, 67]

theorem chunkRadices_le : ∀ r ∈ chunkRadices, r ≤ 2 ^ 32 := by
  intro r hr
  simp only [chunkRadices, List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil,
    or_false] at hr
  rcases hr with (((rfl | rfl | rfl | rfl | rfl | rfl) | ⟨_, rfl⟩) | (rfl | rfl)) <;> decide

def chunkDigits (p : ParsedSig) : List Nat :=
  [p.ctrsHt ⟨0, by decide⟩, p.ctrsHt ⟨1, by decide⟩,
   p.ctrsHt ⟨2, by decide⟩, p.ctrsHt ⟨3, by decide⟩,
   FracCodec.encode (List.replicate 4 141)
     (List.ofFn fun j : Fin 4 => smallDigitAt p (4 + j.val)),
   smallDigitAt p 8] ++
  (List.ofFn fun c : Fin 34 =>
    FracCodec.encode (List.replicate 5 67)
      (List.ofFn fun j : Fin 5 => smallDigitAt p (9 + 5 * c.val + j.val))) ++
  [smallDigitAt p 179, smallDigitAt p 180]

private theorem mod_mul_div_self (a b c : Nat) (_hb : 0 < b) :
    (a % (b * c)) / c = (a / c) % b := by
  by_cases hc : c = 0
  · subst hc; simp
  · rw [Nat.mod_mul_left_div_self]

private theorem nodeHi_extract_regs (x : Node) {k H sh rsh : Nat}
    (hk64 : 64 < k) (hk128 : k < 128) (hsh : sh = k - 64) (hrsh : rsh = 128 - k)
    (hx : x.toNat < H * 2 ^ k) (hH : H ≤ 2 ^ 64) :
    ((nodeLo1 x >>> sh) ||| (BitVec.ofNat 64 (nodeHiBit x) <<< rsh)) =
      BitVec.ofNat 64 (x.toNat / 2 ^ k) := by
  have hdiv_lt : x.toNat / 2 ^ k < H := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr hx
  have hdiv64 : x.toNat / 2 ^ k < 2 ^ 64 := lt_of_lt_of_le hdiv_lt hH
  have hsh_lt : sh < 64 := by omega
  have hrsh_lt : rsh < 64 := by omega
  have hpow_k : 2 ^ 64 * 2 ^ sh = 2 ^ k := by rw [← pow_add]; congr 1; omega
  have h64 : (2 : Nat) ^ 64 = 2 ^ rsh * 2 ^ sh := by rw [← pow_add]; congr 1; omega
  have hpow_128 : (2 : Nat) ^ 128 = 2 ^ rsh * 2 ^ k := by rw [← pow_add]; congr 1; omega
  have hlo1_shr : (nodeLo1 x >>> sh).toNat = (x.toNat / 2 ^ k) % 2 ^ rsh := by
    rw [BitVec.toNat_ushiftRight, nodeLo1_toNat, Nat.shiftRight_eq_div_pow]
    conv_lhs => pattern (_ % 2 ^ 64); arg 2; rw [h64]
    rw [mod_mul_div_self _ _ _ (Nat.pow_pos (by decide)), Nat.div_div_eq_div_mul, hpow_k]
  have hlo1_lt : (nodeLo1 x >>> sh).toNat < 2 ^ rsh := by
    rw [hlo1_shr]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hhi_div : nodeHiBit x = (x.toNat / 2 ^ k) / 2 ^ rsh := by
    rw [nodeHiBit_eq_div, hpow_128, Nat.mul_comm (2 ^ rsh) (2 ^ k), ← Nat.div_div_eq_div_mul]
  have hhi_lt64 : nodeHiBit x < 2 ^ (64 - rsh) := by
    rw [nodeHiBit_eq_div]
    have hxlt := x.isLt
    have : 2 ≤ 2 ^ (64 - rsh) := by
      have : 1 ≤ 64 - rsh := by omega
      exact Nat.pow_le_pow_right (by decide : 0 < 2) this
    omega
  apply BitVec.eq_of_toNat_eq
  rw [bv_or_shl_toNat _ _ rsh hrsh_lt hlo1_lt, hlo1_shr, bv_ofNat_toNat_of_lt (by rw [nodeHiBit_eq_div]; have := x.isLt; omega),
    Nat.mod_eq_of_lt hhi_lt64, hhi_div, bv_ofNat_toNat_of_lt hdiv64, Nat.mul_comm _ (2 ^ rsh), Nat.mod_add_div]

private theorem encode_rep_chunks (r k : Nat) (cs : List (List Nat)) (hcs : ∀ c ∈ cs, c.length = k)
    (rs₂ xs₂ : List Nat) :
    FracCodec.encode (List.replicate (cs.length * k) r ++ rs₂) (cs.flatten ++ xs₂) =
      FracCodec.encode (List.replicate cs.length (r ^ k) ++ rs₂)
        (cs.map (FracCodec.encode (List.replicate k r)) ++ xs₂) := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have hc : c.length = k := hcs c List.mem_cons_self
    have hcs' : ∀ c' ∈ cs, c'.length = k := fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc')
    simp only [List.length_cons, List.flatten_cons, List.map_cons, List.cons_append]
    rw [Nat.succ_mul, Nat.add_comm (cs.length * k) k, List.replicate_add,
      List.replicate_succ, List.cons_append, List.append_assoc, List.append_assoc,
      FracCodec.encode_append _ _ (by simp [hc]), FracCodec.encode_cons, List.prod_replicate, ih hcs']

private theorem valid_append_iff {rs₁ xs₁ rs₂ xs₂ : List Nat} (h : xs₁.length = rs₁.length) :
    FracCodec.valid (rs₁ ++ rs₂) (xs₁ ++ xs₂) = true ↔
      FracCodec.valid rs₁ xs₁ = true ∧ FracCodec.valid rs₂ xs₂ = true := by
  induction rs₁ generalizing xs₁ with
  | nil =>
    cases xs₁ with
    | nil => simp [FracCodec.valid]
    | cons _ _ => simp at h
  | cons r rs₁ ih =>
    cases xs₁ with
    | nil => simp at h
    | cons x xs₁ =>
      simp only [List.cons_append, FracCodec.valid_cons, List.length_cons, Nat.add_right_cancel_iff] at h ⊢
      rw [ih h, and_assoc]

private theorem valid_rep_chunks (r k : Nat) (cs : List (List Nat)) (hcs : ∀ c ∈ cs, c.length = k)
    (rs₂ xs₂ : List Nat)
    (hv : FracCodec.valid (List.replicate (cs.length * k) r ++ rs₂) (cs.flatten ++ xs₂) = true) :
    FracCodec.valid (List.replicate cs.length (r ^ k) ++ rs₂)
      (cs.map (FracCodec.encode (List.replicate k r)) ++ xs₂) = true := by
  induction cs with
  | nil => simpa using hv
  | cons c cs ih =>
    have hc : c.length = k := hcs c List.mem_cons_self
    have hcs' : ∀ c' ∈ cs, c'.length = k := fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc')
    simp only [List.length_cons, List.flatten_cons, List.map_cons, List.cons_append] at hv ⊢
    rw [Nat.succ_mul, Nat.add_comm (cs.length * k) k, List.replicate_add, List.append_assoc, List.append_assoc] at hv
    rw [valid_append_iff (by simp [hc])] at hv
    rw [List.replicate_succ, List.cons_append]
    refine FracCodec.valid_cons.mpr ⟨?_, ih hcs' hv.2⟩
    have hlt := FracCodec.encode_lt hv.1
    simpa [List.prod_replicate] using hlt

private theorem getElem_append_left_len {α : Type _} {as bs : List α} {i n : Nat}
    (hlen : as.length = n) (hlt : i < n) (hi : i < (as ++ bs).length) :
    (as ++ bs)[i]'hi = as[i]'(hlen ▸ hlt) :=
  List.getElem_append_left (hlen ▸ hlt)

private theorem getElem_append_right_len {α : Type _} {as bs : List α} {i n : Nat}
    (hlen : as.length = n) (hle : n ≤ i) (hi : i < (as ++ bs).length) :
    (as ++ bs)[i]'hi = bs[i - n]'(by rw [List.length_append, hlen] at hi; omega) := by
  subst hlen; exact List.getElem_append_right hle

private theorem smallDigits_split (p : ParsedSig) :
    smallDigits p =
      [p.ctrsHt ⟨0, by decide⟩, p.ctrsHt ⟨1, by decide⟩,
       p.ctrsHt ⟨2, by decide⟩, p.ctrsHt ⟨3, by decide⟩] ++
      (List.ofFn fun j : Fin 4 => smallDigitAt p (4 + j.val)) ++
      [smallDigitAt p 8] ++
      (List.ofFn fun c : Fin 34 =>
        List.ofFn fun j : Fin 5 => smallDigitAt p (9 + 5 * c.val + j.val)).flatten ++
      [smallDigitAt p 179, smallDigitAt p 180] := by
  let fcs : List (List Nat) := List.ofFn fun c : Fin 34 =>
    List.ofFn fun j : Fin 5 => smallDigitAt p (9 + 5 * c.val + j.val)
  have hlen_fcs : fcs.flatten.length = 170 := by
    rw [List.length_flatten]
    dsimp only [fcs]; rw [List.map_ofFn]
    have hconst : (List.ofFn (List.length ∘ fun c : Fin 34 =>
        List.ofFn fun j : Fin 5 => smallDigitAt p (9 + 5 * c.val + j.val))).sum = 170 := by
      simp only [Function.comp_def, List.length_ofFn]; decide
    exact hconst
  have hpfx4 : ([p.ctrsHt ⟨0, by decide⟩, p.ctrsHt ⟨1, by decide⟩,
      p.ctrsHt ⟨2, by decide⟩, p.ctrsHt ⟨3, by decide⟩] : List Nat).length = 4 := rfl
  have hlen_s1c : (List.ofFn fun j : Fin 4 => smallDigitAt p (4 + j.val)).length = 4 :=
    List.length_ofFn
  have hlen_1 : ([smallDigitAt p 8] : List Nat).length = 1 := rfl
  apply List.ext_getElem
  · have hlen_fcs' : (List.ofFn fun c : Fin 34 =>
        List.ofFn fun j : Fin 5 => smallDigitAt p (9 + 5 * c.val + j.val)).flatten.length = 170 := hlen_fcs
    simp only [smallDigits, List.length_ofFn, List.length_append, List.length_cons, List.length_nil, hlen_fcs']
  · intro i hi1 hi2
    have hi : i < 181 := by simp only [smallDigits, List.length_ofFn] at hi1; exact hi1
    simp only [smallDigits, List.getElem_ofFn, List.append_assoc]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ (4 ≤ i ∧ i < 8) ∨ i = 8 ∨
        (9 ≤ i ∧ i < 179) ∨ i = 179 ∨ i = 180 by omega) with
      rfl | rfl | rfl | rfl | ⟨h4, h8⟩ | rfl | ⟨h9, h179⟩ | rfl | rfl
    · rw [getElem_append_left_len hpfx4 (by decide), List.getElem_cons_zero]
      unfold smallDigitAt; rw [dif_pos (by unfold D_LAYERS; decide)]
    · rw [getElem_append_left_len hpfx4 (by decide), List.getElem_cons_succ, List.getElem_cons_zero]
      unfold smallDigitAt; rw [dif_pos (by unfold D_LAYERS; decide)]
    · rw [getElem_append_left_len hpfx4 (by decide), List.getElem_cons_succ, List.getElem_cons_succ,
        List.getElem_cons_zero]
      unfold smallDigitAt; rw [dif_pos (by unfold D_LAYERS; decide)]
    · rw [getElem_append_left_len hpfx4 (by decide), List.getElem_cons_succ, List.getElem_cons_succ,
        List.getElem_cons_succ, List.getElem_cons_zero]
      unfold smallDigitAt; rw [dif_pos (by unfold D_LAYERS; decide)]
    · rw [getElem_append_right_len hpfx4 h4,
        getElem_append_left_len hlen_s1c (by omega), List.getElem_ofFn]
      dsimp only
      rw [show 4 + (i - 4) = i by omega]
    · rw [getElem_append_right_len hpfx4 (by decide),
        getElem_append_right_len hlen_s1c (by decide),
        getElem_append_left_len hlen_1 (by decide)]
      rfl
    · have hflat : fcs.flatten[i - 9]'(by rw [hlen_fcs]; omega) = smallDigitAt p i := by
        have hlook : ∀ (n : Nat) (fn : Fin n → List Nat) (hfn : ∀ x, (fn x).length = 5) (idx : Nat)
            (hidx : idx < 5 * n),
            (List.ofFn fn).flatten[idx]'(by
              rw [List.length_flatten, List.map_ofFn]
              have : (List.ofFn (List.length ∘ fn)) = List.replicate n 5 := by
                apply List.ext_getElem
                · simp only [List.length_ofFn, List.length_replicate]
                · intro k hk1 _; simp only [Function.comp_def, List.getElem_ofFn, List.getElem_replicate]
                  exact hfn ⟨k, by simpa using hk1⟩
              rw [this, List.sum_replicate, smul_eq_mul]; omega) =
            (fn ⟨idx / 5, by omega⟩)[idx % 5]'(by rw [hfn]; exact Nat.mod_lt _ (by decide)) := by
          intro n
          induction n with
          | zero => intro _ _ idx hidx; omega
          | succ n ihn =>
            intro fn hfn idx hidx
            have hsplit : (List.ofFn fn).flatten =
                fn 0 ++ (List.ofFn (fun x : Fin n => fn x.succ)).flatten := by
              rw [List.ofFn_succ, List.flatten_cons]
            have hcongr : ∀ {xs ys : List Nat} (heq : xs = ys) {hi1 : idx < xs.length},
                xs[idx]'hi1 = ys[idx]'(heq ▸ hi1) := by
              intro xs ys heq hi1; subst heq; rfl
            rw [hcongr hsplit]
            by_cases h5 : idx < 5
            · have hd0 : idx / 5 = 0 := Nat.div_eq_of_lt h5
              have hm0 : idx % 5 = idx := Nat.mod_eq_of_lt h5
              rw [List.getElem_append_left (by rw [hfn]; exact h5)]
              simp only [hd0, hm0, Fin.zero_eta]
            · have hd : idx / 5 = (idx - 5) / 5 + 1 := by omega
              have hm : idx % 5 = (idx - 5) % 5 := by omega
              rw [getElem_append_right_len (hfn 0) (by omega),
                ihn (fun x => fn x.succ) (fun x => hfn x.succ) (idx - 5) (by omega)]
              simp only [hd, hm, Fin.succ]
        have hres := hlook 34 (fun c : Fin 34 => List.ofFn fun j : Fin 5 => smallDigitAt p (9 + 5 * c.val + j.val))
          (fun c => List.length_ofFn) (i - 9) (by omega)
        dsimp only [fcs]
        rw [hres, List.getElem_ofFn]
        dsimp only
        rw [show 9 + 5 * ((i - 9) / 5) + (i - 9) % 5 = i by omega]
      rw [getElem_append_right_len hpfx4 (by omega),
        getElem_append_right_len hlen_s1c (by omega),
        getElem_append_right_len hlen_1 (by omega),
        getElem_append_left_len hlen_fcs (by omega)]
      simp only [show i - 4 - 4 - 1 = i - 9 by omega]
      exact hflat.symm
    · rw [getElem_append_right_len hpfx4 (by decide),
        getElem_append_right_len hlen_s1c (by decide),
        getElem_append_right_len hlen_1 (by decide),
        getElem_append_right_len hlen_fcs (by decide)]
      simp only [Nat.reduceSub]; rfl
    · rw [getElem_append_right_len hpfx4 (by decide),
        getElem_append_right_len hlen_s1c (by decide),
        getElem_append_right_len hlen_1 (by decide),
        getElem_append_right_len hlen_fcs (by decide)]
      simp only [Nat.reduceSub]; rfl

theorem encode_chunkDigits {p : ParsedSig} (hp : Encodable p) :
    FracCodec.valid chunkRadices (chunkDigits p) = true ∧
    FracCodec.encode chunkRadices (chunkDigits p) = smallOf p := by
  let fcs : List (List Nat) := List.ofFn fun c : Fin 34 =>
    List.ofFn fun j : Fin 5 => smallDigitAt p (9 + 5 * c.val + j.val)
  have hfcs_len : ∀ c ∈ fcs, c.length = 5 := by
    intro c hc
    dsimp only [fcs] at hc
    rw [List.mem_ofFn] at hc
    obtain ⟨idx, rfl⟩ := hc
    rw [List.length_ofFn]
  have hfcs_map : fcs.map (FracCodec.encode (List.replicate 5 67)) =
      List.ofFn fun c : Fin 34 => FracCodec.encode (List.replicate 5 67)
        (List.ofFn fun j : Fin 5 => smallDigitAt p (9 + 5 * c.val + j.val)) := by
    dsimp only [fcs]; rw [List.map_ofFn]; rfl
  have hsmall_val := valid_smallDigits hp
  have hrs_eq : smallRadices =
      [htMaxCtr 0, htMaxCtr 1, htMaxCtr 2, htMaxCtr 3] ++
      (List.replicate 4 141 ++ [141] ++
       (List.replicate (fcs.length * 5) 67 ++ [67, 67])) := by
    have hfl : fcs.length = 34 := by dsimp only [fcs]; rw [List.length_ofFn]
    rw [hfl]
    unfold smallRadices htMaxCtr STEP1_SLOTS CHAIN_SLOTS MERKLE_SLOTS WIRE_S1 WIRE_HI
    have h1 : List.replicate 5 141 = List.replicate 4 141 ++ [141] := by decide
    have h2 : List.replicate (132 + 40) 67 = List.replicate (34 * 5) 67 ++ [67, 67] := by
      rw [show 132 + 40 = 34 * 5 + 2 by omega, List.replicate_add]; rfl
    rw [h1, h2]; simp only [List.append_assoc]
  rw [hrs_eq, smallDigits_split p] at hsmall_val
  have hsmall_enc : smallOf p =
      FracCodec.encode
        ([htMaxCtr 0, htMaxCtr 1, htMaxCtr 2, htMaxCtr 3] ++
          (List.replicate 4 141 ++ [141] ++ (List.replicate (fcs.length * 5) 67 ++ [67, 67])))
        ([p.ctrsHt ⟨0, by decide⟩, p.ctrsHt ⟨1, by decide⟩,
          p.ctrsHt ⟨2, by decide⟩, p.ctrsHt ⟨3, by decide⟩] ++
          (List.ofFn fun j : Fin 4 => smallDigitAt p (4 + j.val)) ++
          [smallDigitAt p 8] ++ fcs.flatten ++ [smallDigitAt p 179, smallDigitAt p 180]) := by
    unfold smallOf; rw [hrs_eq, smallDigits_split p]
  simp only [List.append_assoc] at hsmall_val hsmall_enc
  -- Step 1: peel [htMaxCtr 0..3]
  have hval1 : FracCodec.valid [htMaxCtr 0, htMaxCtr 1, htMaxCtr 2, htMaxCtr 3]
      [p.ctrsHt ⟨0, by decide⟩, p.ctrsHt ⟨1, by decide⟩,
       p.ctrsHt ⟨2, by decide⟩, p.ctrsHt ⟨3, by decide⟩] = true ∧
      FracCodec.valid
        (List.replicate 4 141 ++ ([141] ++ (List.replicate (fcs.length * 5) 67 ++ [67, 67])))
        ((List.ofFn fun j : Fin 4 => smallDigitAt p (4 + j.val)) ++
          ([smallDigitAt p 8] ++ (fcs.flatten ++ [smallDigitAt p 179, smallDigitAt p 180]))) = true :=
    (valid_append_iff
      (rs₁ := [htMaxCtr 0, htMaxCtr 1, htMaxCtr 2, htMaxCtr 3])
      (xs₁ := [p.ctrsHt ⟨0, by decide⟩, p.ctrsHt ⟨1, by decide⟩,
               p.ctrsHt ⟨2, by decide⟩, p.ctrsHt ⟨3, by decide⟩]) rfl).mp hsmall_val
  -- Step 2: peel s1c (4 x 141)
  have hval2 : FracCodec.valid (List.replicate 4 141)
      (List.ofFn fun j : Fin 4 => smallDigitAt p (4 + j.val)) = true ∧
      FracCodec.valid ([141] ++ (List.replicate (fcs.length * 5) 67 ++ [67, 67]))
        ([smallDigitAt p 8] ++ (fcs.flatten ++ [smallDigitAt p 179, smallDigitAt p 180])) = true :=
    (valid_append_iff (by simp)).mp hval1.2
  -- Step 3: peel [141]
  have hval3 : FracCodec.valid [141] [smallDigitAt p 8] = true ∧
      FracCodec.valid (List.replicate (fcs.length * 5) 67 ++ [67, 67])
        (fcs.flatten ++ [smallDigitAt p 179, smallDigitAt p 180]) = true :=
    (valid_append_iff (rs₁ := [141]) (xs₁ := [smallDigitAt p 8]) rfl).mp hval2.2
  -- Step 4: compress fcs
  have hval_fcs := valid_rep_chunks 67 5 fcs hfcs_len [67, 67] [smallDigitAt p 179, smallDigitAt p 180] hval3.2
  have hval_s1c : FracCodec.encode (List.replicate 4 141)
      (List.ofFn fun j : Fin 4 => smallDigitAt p (4 + j.val)) < 141 ^ 4 := by
    have := FracCodec.encode_lt hval2.1; simpa [List.prod_replicate] using this
  have hval_s1rem : smallDigitAt p 8 < 141 := by
    simpa [FracCodec.valid] using hval3.1
  have hfl : fcs.length = 34 := by dsimp only [fcs]; rw [List.length_ofFn]
  have hcr : chunkRadices =
      [htMaxCtr 0, htMaxCtr 1, htMaxCtr 2, htMaxCtr 3] ++
      ([141 ^ 4] ++ ([141] ++ (List.replicate 34 (67 ^ 5) ++ [67, 67]))) := by
    unfold chunkRadices; simp only [List.cons_append, List.nil_append]
  have hcd : chunkDigits p =
      [p.ctrsHt ⟨0, by decide⟩, p.ctrsHt ⟨1, by decide⟩,
       p.ctrsHt ⟨2, by decide⟩, p.ctrsHt ⟨3, by decide⟩] ++
      ([FracCodec.encode (List.replicate 4 141)
          (List.ofFn fun j : Fin 4 => smallDigitAt p (4 + j.val))] ++
       ([smallDigitAt p 8] ++
        (fcs.map (FracCodec.encode (List.replicate 5 67)) ++ [smallDigitAt p 179, smallDigitAt p 180]))) := by
    unfold chunkDigits; rw [← hfcs_map]; simp only [List.cons_append, List.nil_append]
  constructor
  · rw [hcr, hcd]
    refine (valid_append_iff
      (rs₁ := [htMaxCtr 0, htMaxCtr 1, htMaxCtr 2, htMaxCtr 3])
      (xs₁ := [p.ctrsHt ⟨0, by decide⟩, p.ctrsHt ⟨1, by decide⟩,
               p.ctrsHt ⟨2, by decide⟩, p.ctrsHt ⟨3, by decide⟩]) rfl).mpr ⟨hval1.1, ?_⟩
    simp only [List.singleton_append]
    refine FracCodec.valid_cons.mpr ⟨hval_s1c, ?_⟩
    refine FracCodec.valid_cons.mpr ⟨hval_s1rem, ?_⟩
    rw [← hfl]
    exact hval_fcs
  · have h_amc : ∀ {a b x y : Nat}, x = y → a + b * x = a + b * y := fun h => h ▸ rfl
    rw [hcr, hcd, hsmall_enc]
    simp only [List.singleton_append]
    rw [FracCodec.encode_append
          (rs₁ := [htMaxCtr 0, htMaxCtr 1, htMaxCtr 2, htMaxCtr 3])
          (xs₁ := [p.ctrsHt ⟨0, by decide⟩, p.ctrsHt ⟨1, by decide⟩,
                   p.ctrsHt ⟨2, by decide⟩, p.ctrsHt ⟨3, by decide⟩]) _ _ rfl]
    rw [FracCodec.encode_append
          (rs₁ := [htMaxCtr 0, htMaxCtr 1, htMaxCtr 2, htMaxCtr 3])
          (xs₁ := [p.ctrsHt ⟨0, by decide⟩, p.ctrsHt ⟨1, by decide⟩,
                   p.ctrsHt ⟨2, by decide⟩, p.ctrsHt ⟨3, by decide⟩]) _ _ rfl]
    apply h_amc
    rw [FracCodec.encode_cons,
        FracCodec.encode_append
          (rs₁ := List.replicate 4 141)
          (xs₁ := List.ofFn fun j : Fin 4 => smallDigitAt p (4 + j.val)) _ _ (by simp),
        List.prod_replicate]
    apply h_amc
    rw [FracCodec.encode_cons, FracCodec.encode_cons, ← hfl]
    apply h_amc
    exact (encode_rep_chunks 67 5 fcs hfcs_len [67, 67] [smallDigitAt p 179, smallDigitAt p 180]).symm

private theorem testBit_ofLimbs_cons {l : Nat} {ls : List Nat} (hl : l < 2 ^ 32) (b : Nat) :
    (FracCodec.ofLimbs (l :: ls)).testBit b =
      if b < 32 then l.testBit b else (FracCodec.ofLimbs ls).testBit (b - 32) := by
  rw [FracCodec.ofLimbs_cons]
  by_cases hb : b < 32
  · rw [if_pos hb]
    have h1 : (l + 2 ^ 32 * FracCodec.ofLimbs ls) % 2 ^ 32 = l := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl]
    have h2 := Nat.testBit_mod_two_pow (l + 2 ^ 32 * FracCodec.ofLimbs ls) 32 b
    rw [h1] at h2
    rw [h2]; simp [hb]
  · rw [if_neg hb]
    have hexp : b = 32 + (b - 32) := by omega
    conv_lhs => rw [hexp]
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      pow_add, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ 32), Nat.div_eq_of_lt hl, Nat.zero_add]

private theorem testBit_ofLimbs {ls : List Nat} (hok : FracCodec.LimbsOK ls) (b : Nat) :
    (FracCodec.ofLimbs ls).testBit b =
      (decide (b / 32 < ls.length) && (ls.getD (b / 32) 0).testBit (b % 32)) := by
  induction ls generalizing b with
  | nil => simp
  | cons l ls ih =>
    have hl : l < 2 ^ 32 := hok l List.mem_cons_self
    have hok' : FracCodec.LimbsOK ls := fun x hx => hok x (List.mem_cons_of_mem _ hx)
    rw [testBit_ofLimbs_cons hl]
    by_cases hb : b < 32
    · have hd : b / 32 = 0 := Nat.div_eq_of_lt hb
      have hm : b % 32 = b := Nat.mod_eq_of_lt hb
      simp [hb, hd, hm]
    · have hd : b / 32 = (b - 32) / 32 + 1 := by omega
      have hm : b % 32 = (b - 32) % 32 := by omega
      rw [if_neg hb, ih hok' (b - 32), hd, hm]
      simp [List.getD_eq_getElem?_getD]

private theorem testBit_smallOf_eq {p : ParsedSig} (_hp : Encodable p) {ls : List Nat}
    (hlen : ls.length = N_LIMBS) (hok : FracCodec.LimbsOK ls)
    (hof : FracCodec.ofLimbs ls = smallOf p) {i j : Nat} (hi : i < 37) (hj : j < if i < 36 then 32 else 9) :
    (BitVec.ofNat 64 (ls.getD i 0)).getLsbD j = (smallOf p).testBit (32 * i + j) := by
  have hj32 : j < 32 := by split_ifs at hj <;> omega
  have hlt37 : 32 * i + j < 32 * ls.length := by rw [hlen]; unfold N_LIMBS SMALL_LIMBS; omega
  have hbdiv : (32 * i + j) / 32 = i := by omega
  have hbmod : (32 * i + j) % 32 = j := by omega
  have hlsi : ls.getD i 0 < 2 ^ 32 := limbsOK_getD hok i
  rw [BitVec.getLsbD_ofNat, decide_eq_true (by omega), Bool.true_and,
    ← hof, testBit_ofLimbs hok (32 * i + j), hbdiv, hbmod,
    decide_eq_true (by rw [hlen]; unfold N_LIMBS SMALL_LIMBS; omega), Bool.true_and]

/-! ### 3. Symbolic Blocks & Instruction Decoders for `SG_CODE_pack_sig` -/

private theorem decode_sw_zero_t0 : decodeInstruction 0x0002a023#32 = some (.base (.SW .x5 .x0 0#12)) := rfl
private theorem decode_lwu_a2_t0   : decodeInstruction 0x0002e603#32 = some (.base (.LWU .x12 .x5 0#12)) := rfl

private theorem decode_jal_26  : decodeInstruction 0xf15ff0ef#32 = some (.base (.JAL .x1 (BitVec.ofNat 21 0x1fff14))) := rfl
private theorem decode_jal_63  : decodeInstruction 0xe81ff0ef#32 = some (.base (.JAL .x1 (BitVec.ofNat 21 0x1ffe80))) := rfl
private theorem decode_jal_84  : decodeInstruction 0xe2dff0ef#32 = some (.base (.JAL .x1 (BitVec.ofNat 21 0x1ffe2c))) := rfl
private theorem decode_jal_103 : decodeInstruction 0xde1ff0ef#32 = some (.base (.JAL .x1 (BitVec.ofNat 21 0x1ffde0))) := rfl
private theorem decode_jal_115 : decodeInstruction 0xdb1ff0ef#32 = some (.base (.JAL .x1 (BitVec.ofNat 21 0x1ffdb0))) := rfl
private theorem decode_jal_128 : decodeInstruction 0xdadff0ef#32 = some (.base (.JAL .x1 (BitVec.ofNat 21 0x1ffdac))) := rfl
private theorem decode_jal_137 : decodeInstruction 0xd89ff0ef#32 = some (.base (.JAL .x1 (BitVec.ofNat 21 0x1ffd88))) := rfl
private theorem decode_jal_144 : decodeInstruction 0xd6dff0ef#32 = some (.base (.JAL .x1 (BitVec.ofNat 21 0x1ffd6c))) := rfl
private theorem decode_jal_151 : decodeInstruction 0xd51ff0ef#32 = some (.base (.JAL .x1 (BitVec.ofNat 21 0x1ffd50))) := rfl
private theorem decode_jal_161 : decodeInstruction 0xd29ff0ef#32 = some (.base (.JAL .x1 (BitVec.ofNat 21 0x1ffd28))) := rfl
private theorem decode_jal_175 : decodeInstruction 0xcf1ff0ef#32 = some (.base (.JAL .x1 (BitVec.ofNat 21 0x1ffcf0))) := rfl

private def packSigWords : List (BitVec 32) :=
  [0xfc010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32, 0x000012b7#32, 0x60028293#32,
   0x00001337#32, 0x69430313#32, 0x0002a023#32, 0x00428293#32, 0xfe62ece3#32, 0x0b000413#32, 0x0af00493#32, 0x00541293#32, 0x00002337#32, 0x006282b3#32,
   0x0082b303#32, 0x0102b383#32, 0x03935313#32, 0x00739393#32, 0x007365b3#32, 0x04300513#32, 0xf15ff0ef#32, 0xfff40413#32, 0xfc945ae3#32, 0x02100413#32,
   0x00000493#32, 0x00400913#32, 0x00500293#32, 0x025402b3#32, 0x012282b3#32, 0x00528993#32, 0x08900313#32, 0x0269e463#32, 0x00599293#32, 0x00002337#32,
   0x006282b3#32, 0x0082b303#32, 0x0102b383#32, 0x03935313#32, 0x00739393#32, 0x00736e33#32, 0x0240006f#32, 0x00599293#32, 0x00002337#32, 0x006282b3#32,
   0x0082b303#32, 0x0102b383#32, 0x03a35313#32, 0x00639393#32, 0x00736e33#32, 0x04300293#32, 0x025484b3#32, 0x01c484b3#32, 0xfff90913#32, 0xf8095ae3#32,
   0x50794537#32, 0x63350513#32, 0x00048593#32, 0xe81ff0ef#32, 0xfff40413#32, 0xf6045ae3#32, 0x00000493#32, 0x00400913#32, 0x00400993#32, 0x00591293#32,
   0x00002337#32, 0x006282b3#32, 0x0082b303#32, 0x0102b383#32, 0x03935313#32, 0x00739393#32, 0x00736e33#32, 0x08d00293#32, 0x025484b3#32, 0x01c484b3#32,
   0xfff90913#32, 0xfd3958e3#32, 0x08d00513#32, 0x00048593#32, 0xe2dff0ef#32, 0x00000493#32, 0x00300913#32, 0x00591293#32, 0x00002337#32, 0x006282b3#32,
   0x0082b303#32, 0x0102b383#32, 0x03935313#32, 0x00739393#32, 0x00736e33#32, 0x08d00293#32, 0x025484b3#32, 0x01c484b3#32, 0xfff90913#32, 0xfc0958e3#32,
   0x178f2537#32, 0x99150513#32, 0x00048593#32, 0xde1ff0ef#32, 0x00300413#32, 0x00641293#32, 0x01000337#32, 0xf0030313#32, 0x006282b3#32, 0x0202b503#32,
   0x00341293#32, 0x00001337#32, 0x34030313#32, 0x006282b3#32, 0x0002b583#32, 0xdb1ff0ef#32, 0xfff40413#32, 0xfc0458e3#32, 0x00000413#32, 0x00000493#32,
   0x02400913#32, 0x00241293#32, 0x00001337#32, 0x60030313#32, 0x006282b3#32, 0x0002e603#32, 0x00048513#32, 0x02000593#32, 0xdadff0ef#32, 0x02048493#32,
   0x00140413#32, 0xfd246ce3#32, 0x000012b7#32, 0x69028293#32, 0x0002e603#32, 0x00048513#32, 0x00900593#32, 0xd89ff0ef#32, 0x00948493#32, 0x000032b7#32,
   0x62028293#32, 0x0002b603#32, 0x00048513#32, 0x04000593#32, 0xd6dff0ef#32, 0x04048493#32, 0x000032b7#32, 0x62028293#32, 0x0082b603#32, 0x00048513#32,
   0x02100593#32, 0xd51ff0ef#32, 0x02148493#32, 0x00000413#32, 0x0b100913#32, 0x00541993#32, 0x00002337#32, 0x006989b3#32, 0x0009b603#32, 0x00048513#32,
   0x04000593#32, 0xd29ff0ef#32, 0x04048493#32, 0x00500293#32, 0x00546a63#32, 0x08900293#32, 0x00546a63#32, 0x03900a13#32, 0x0100006f#32, 0x03900a13#32,
   0x0080006f#32, 0x03a00a13#32, 0x0089b603#32, 0x00048513#32, 0x000a0593#32, 0xcf1ff0ef#32, 0x014484b3#32, 0x00140413#32, 0xfb2462e3#32, 0x00013083#32,
   0x00813403#32, 0x01013483#32, 0x01813903#32, 0x02013983#32, 0x02813a03#32, 0x03013a83#32, 0x04010113#32, 0x00008067#32]

set_option maxRecDepth 200000 in
private theorem packSigWords_len : packSigWords.length = 188 := rfl

set_option maxRecDepth 200000 in
private theorem packSigCode_eq : packSigCode = packSigWords := by decide

private theorem ps_sub {image : Image} {base : Word} (hcode : CodeAt image base packSigCode)
    (i n : Nat) (h : i + n ≤ 188) :
    CodeAt image (base + BitVec.ofNat 64 (4 * i)) ((packSigWords.drop i).take n) :=
  CodeAt.sub (packSigCode_eq ▸ hcode) i n (by rw [packSigWords_len]; exact h)

private def psBlkPro     : List (BitVec 32) := (packSigWords.drop 0).take 12
private def psBlkZStep   : List (BitVec 32) := (packSigWords.drop 13).take 2
private def psBlkFRInit  : List (BitVec 32) := (packSigWords.drop 15).take 2
private def psBlkFRPre   : List (BitVec 32) := (packSigWords.drop 17).take 9
private def psBlkFRNext  : List (BitVec 32) := (packSigWords.drop 27).take 2
private def psBlkFCInit  : List (BitVec 32) := (packSigWords.drop 29).take 1
private def psBlkFCHead  : List (BitVec 32) := (packSigWords.drop 30).take 2
private def psBlkFinBr   : List (BitVec 32) := (packSigWords.drop 32).take 6
private def psBlkFinMk   : List (BitVec 32) := (packSigWords.drop 38).take 9
private def psBlkFinCh   : List (BitVec 32) := (packSigWords.drop 47).take 8
private def psBlkFinAcc  : List (BitVec 32) := (packSigWords.drop 55).take 5
private def psBlkFCBody  : List (BitVec 32) := (packSigWords.drop 60).take 3
private def psBlkFCNext  : List (BitVec 32) := (packSigWords.drop 64).take 2
private def psBlkS1RInit : List (BitVec 32) := (packSigWords.drop 66).take 3
private def psBlkS1RLoop : List (BitVec 32) := (packSigWords.drop 69).take 13
private def psBlkS1RBody : List (BitVec 32) := (packSigWords.drop 82).take 2
private def psBlkS1CInit : List (BitVec 32) := (packSigWords.drop 85).take 2
private def psBlkS1CLoop : List (BitVec 32) := (packSigWords.drop 87).take 13
private def psBlkS1CBody : List (BitVec 32) := (packSigWords.drop 100).take 3
private def psBlkCtrInit : List (BitVec 32) := (packSigWords.drop 104).take 1
private def psBlkCtrPre  : List (BitVec 32) := (packSigWords.drop 105).take 10
private def psBlkCtrNext : List (BitVec 32) := (packSigWords.drop 116).take 2
private def psBlkWLInit  : List (BitVec 32) := (packSigWords.drop 118).take 3
private def psBlkWL0     : List (BitVec 32) := (packSigWords.drop 121).take 4
private def psBlkWL1     : List (BitVec 32) := (packSigWords.drop 126).take 2
private def psBlkWLNext  : List (BitVec 32) := (packSigWords.drop 129).take 3
private def psBlkWTop0   : List (BitVec 32) := (packSigWords.drop 132).take 2
private def psBlkWTop1   : List (BitVec 32) := (packSigWords.drop 135).take 2
private def psBlkR97A    : List (BitVec 32) := (packSigWords.drop 138).take 6
private def psBlkR97B    : List (BitVec 32) := (packSigWords.drop 145).take 6
private def psBlkWLoInit : List (BitVec 32) := (packSigWords.drop 152).take 3
private def psBlkWLo0    : List (BitVec 32) := (packSigWords.drop 155).take 6
private def psBlkWLoBr1  : List (BitVec 32) := (packSigWords.drop 162).take 3
private def psBlkWLoBr2  : List (BitVec 32) := (packSigWords.drop 165).take 2
private def psBlkWLoMk   : List (BitVec 32) := (packSigWords.drop 167).take 2
private def psBlkWLoS1   : List (BitVec 32) := (packSigWords.drop 169).take 2
private def psBlkWLoCh   : List (BitVec 32) := (packSigWords.drop 171).take 1
private def psBlkWLoHi   : List (BitVec 32) := (packSigWords.drop 172).take 3
private def psBlkWLoNext : List (BitVec 32) := (packSigWords.drop 176).take 3
private def psBlkEpi     : List (BitVec 32) := (packSigWords.drop 179).take 8

set_option maxRecDepth 100000 in shrincs_block psSymPro     := symRun {} psBlkPro     0x1000#64 16
set_option maxRecDepth 100000 in shrincs_block psSymZStep   := symRun {} psBlkZStep   0x1000#64 6
set_option maxRecDepth 100000 in shrincs_block psSymFRInit  := symRun {} psBlkFRInit  0x1000#64 6
set_option maxRecDepth 100000 in shrincs_block psSymFRPre   := symRun {} psBlkFRPre   0x1000#64 14
set_option maxRecDepth 100000 in shrincs_block psSymFRNext  := symRun {} psBlkFRNext  0x1000#64 6
set_option maxRecDepth 100000 in shrincs_block psSymFCInit  := symRun {} psBlkFCInit  0x1000#64 4
set_option maxRecDepth 100000 in shrincs_block psSymFCHead  := symRun {} psBlkFCHead  0x1000#64 6
set_option maxRecDepth 100000 in shrincs_block psSymFinBr   := symRun {} psBlkFinBr   0x1000#64 10
set_option maxRecDepth 100000 in shrincs_block psSymFinMk   := symRun {} psBlkFinMk   0x1000#64 14
set_option maxRecDepth 100000 in shrincs_block psSymFinCh   := symRun {} psBlkFinCh   0x1000#64 12
set_option maxRecDepth 100000 in shrincs_block psSymFinAcc  := symRun {} psBlkFinAcc  0x1000#64 10
set_option maxRecDepth 100000 in shrincs_block psSymFCBody  := symRun {} psBlkFCBody  0x1000#64 6
set_option maxRecDepth 100000 in shrincs_block psSymFCNext  := symRun {} psBlkFCNext  0x1000#64 6
set_option maxRecDepth 100000 in shrincs_block psSymS1RInit := symRun {} psBlkS1RInit 0x1000#64 6
set_option maxRecDepth 100000 in shrincs_block psSymS1RLoop := symRun {} psBlkS1RLoop 0x1000#64 16
set_option maxRecDepth 100000 in shrincs_block psSymS1RBody := symRun {} psBlkS1RBody 0x1000#64 6
set_option maxRecDepth 100000 in shrincs_block psSymS1CInit := symRun {} psBlkS1CInit 0x1000#64 6
set_option maxRecDepth 100000 in shrincs_block psSymS1CLoop := symRun {} psBlkS1CLoop 0x1000#64 16
set_option maxRecDepth 100000 in shrincs_block psSymS1CBody := symRun {} psBlkS1CBody 0x1000#64 6
set_option maxRecDepth 100000 in shrincs_block psSymCtrInit := symRun {} psBlkCtrInit 0x1000#64 4
set_option maxRecDepth 100000 in shrincs_block psSymCtrPre  := symRun {} psBlkCtrPre  0x1000#64 14
set_option maxRecDepth 100000 in shrincs_block psSymCtrNext := symRun {} psBlkCtrNext 0x1000#64 6
set_option maxRecDepth 100000 in shrincs_block psSymWLInit  := symRun {} psBlkWLInit  0x1000#64 6
set_option maxRecDepth 100000 in shrincs_block psSymWL0     := symRun {} psBlkWL0     0x1000#64 8
set_option maxRecDepth 100000 in shrincs_block psSymWL1     := symRun {} psBlkWL1     0x1000#64 6
set_option maxRecDepth 100000 in shrincs_block psSymWLNext  := symRun {} psBlkWLNext  0x1000#64 6
set_option maxRecDepth 100000 in shrincs_block psSymWTop0   := symRun {} psBlkWTop0   0x1000#64 6
set_option maxRecDepth 100000 in shrincs_block psSymWTop1   := symRun {} psBlkWTop1   0x1000#64 6
set_option maxRecDepth 100000 in shrincs_block psSymR97A    := symRun {} psBlkR97A    0x1000#64 10
set_option maxRecDepth 100000 in shrincs_block psSymR97B    := symRun {} psBlkR97B    0x1000#64 10
set_option maxRecDepth 100000 in shrincs_block psSymWLoInit := symRun {} psBlkWLoInit 0x1000#64 6
set_option maxRecDepth 100000 in shrincs_block psSymWLo0    := symRun {} psBlkWLo0    0x1000#64 10
set_option maxRecDepth 100000 in shrincs_block psSymWLoBr1  := symRun {} psBlkWLoBr1  0x1000#64 6
set_option maxRecDepth 100000 in shrincs_block psSymWLoBr2  := symRun {} psBlkWLoBr2  0x1000#64 6
set_option maxRecDepth 100000 in shrincs_block psSymWLoMk   := symRun {} psBlkWLoMk   0x1000#64 6
set_option maxRecDepth 100000 in shrincs_block psSymWLoS1   := symRun {} psBlkWLoS1   0x1000#64 6
set_option maxRecDepth 100000 in shrincs_block psSymWLoCh   := symRun {} psBlkWLoCh   0x1000#64 4
set_option maxRecDepth 100000 in shrincs_block psSymWLoHi   := symRun {} psBlkWLoHi   0x1000#64 6
set_option maxRecDepth 100000 in shrincs_block psSymWLoNext := symRun {} psBlkWLoNext 0x1000#64 6
set_option maxRecDepth 100000 in shrincs_block psSymEpi     := symRun {} psBlkEpi     0x1000#64 12

private theorem psIndepPro     : allPcIndep psBlkPro     = true := rfl
private theorem psIndepZStep   : allPcIndep psBlkZStep   = true := rfl
private theorem psIndepFRInit  : allPcIndep psBlkFRInit  = true := rfl
private theorem psIndepFRPre   : allPcIndep psBlkFRPre   = true := rfl
private theorem psIndepFRNext  : allPcIndep psBlkFRNext  = true := rfl
private theorem psIndepFCInit  : allPcIndep psBlkFCInit  = true := rfl
private theorem psIndepFCHead  : allPcIndep psBlkFCHead  = true := rfl
private theorem psIndepFinBr   : allPcIndep psBlkFinBr   = true := rfl
private theorem psIndepFinMk   : allPcIndep psBlkFinMk   = true := rfl
private theorem psIndepFinCh   : allPcIndep psBlkFinCh   = true := rfl
private theorem psIndepFinAcc  : allPcIndep psBlkFinAcc  = true := rfl
private theorem psIndepFCBody  : allPcIndep psBlkFCBody  = true := rfl
private theorem psIndepFCNext  : allPcIndep psBlkFCNext  = true := rfl
private theorem psIndepS1RInit : allPcIndep psBlkS1RInit = true := rfl
private theorem psIndepS1RLoop : allPcIndep psBlkS1RLoop = true := rfl
private theorem psIndepS1RBody : allPcIndep psBlkS1RBody = true := rfl
private theorem psIndepS1CInit : allPcIndep psBlkS1CInit = true := rfl
private theorem psIndepS1CLoop : allPcIndep psBlkS1CLoop = true := rfl
private theorem psIndepS1CBody : allPcIndep psBlkS1CBody = true := rfl
private theorem psIndepCtrInit : allPcIndep psBlkCtrInit = true := rfl
private theorem psIndepCtrPre  : allPcIndep psBlkCtrPre  = true := rfl
private theorem psIndepCtrNext : allPcIndep psBlkCtrNext = true := rfl
private theorem psIndepWLInit  : allPcIndep psBlkWLInit  = true := rfl
private theorem psIndepWL0     : allPcIndep psBlkWL0     = true := rfl
private theorem psIndepWL1     : allPcIndep psBlkWL1     = true := rfl
private theorem psIndepWLNext  : allPcIndep psBlkWLNext  = true := rfl
private theorem psIndepWTop0   : allPcIndep psBlkWTop0   = true := rfl
private theorem psIndepWTop1   : allPcIndep psBlkWTop1   = true := rfl
private theorem psIndepR97A    : allPcIndep psBlkR97A    = true := rfl
private theorem psIndepR97B    : allPcIndep psBlkR97B    = true := rfl
private theorem psIndepWLoInit : allPcIndep psBlkWLoInit = true := rfl
private theorem psIndepWLo0    : allPcIndep psBlkWLo0    = true := rfl
private theorem psIndepWLoBr1  : allPcIndep psBlkWLoBr1  = true := rfl
private theorem psIndepWLoBr2  : allPcIndep psBlkWLoBr2  = true := rfl
private theorem psIndepWLoMk   : allPcIndep psBlkWLoMk   = true := rfl
private theorem psIndepWLoS1   : allPcIndep psBlkWLoS1   = true := rfl
private theorem psIndepWLoCh   : allPcIndep psBlkWLoCh   = true := rfl
private theorem psIndepWLoHi   : allPcIndep psBlkWLoHi   = true := rfl
private theorem psIndepWLoNext : allPcIndep psBlkWLoNext = true := rfl
private theorem psIndepEpi     : allPcIndep psBlkEpi     = true := rfl

def packSigClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29, .x30]
private def psBodyClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x18, .x19, .x20, .x21, .x28, .x29, .x30]

private theorem psPresPro     : regFilePreserved (.x2 :: psBodyClob) psSymPro.res.st.regs     = true := rfl
private theorem psPresZStep   : regFilePreserved psBodyClob psSymZStep.res.st.regs   = true := rfl
private theorem psPresFRInit  : regFilePreserved psBodyClob psSymFRInit.res.st.regs  = true := rfl
private theorem psPresFRPre   : regFilePreserved psBodyClob psSymFRPre.res.st.regs   = true := rfl
private theorem psPresFRNext  : regFilePreserved psBodyClob psSymFRNext.res.st.regs  = true := rfl
private theorem psPresFCInit  : regFilePreserved psBodyClob psSymFCInit.res.st.regs  = true := rfl
private theorem psPresFCHead  : regFilePreserved psBodyClob psSymFCHead.res.st.regs  = true := rfl
private theorem psPresFinBr   : regFilePreserved psBodyClob psSymFinBr.res.st.regs   = true := rfl
private theorem psPresFinMk   : regFilePreserved psBodyClob psSymFinMk.res.st.regs   = true := rfl
private theorem psPresFinCh   : regFilePreserved psBodyClob psSymFinCh.res.st.regs   = true := rfl
private theorem psPresFinAcc  : regFilePreserved psBodyClob psSymFinAcc.res.st.regs  = true := rfl
private theorem psPresFCBody  : regFilePreserved psBodyClob psSymFCBody.res.st.regs  = true := rfl
private theorem psPresFCNext  : regFilePreserved psBodyClob psSymFCNext.res.st.regs  = true := rfl
private theorem psPresS1RInit : regFilePreserved psBodyClob psSymS1RInit.res.st.regs = true := rfl
private theorem psPresS1RLoop : regFilePreserved psBodyClob psSymS1RLoop.res.st.regs = true := rfl
private theorem psPresS1RBody : regFilePreserved psBodyClob psSymS1RBody.res.st.regs = true := rfl
private theorem psPresS1CInit : regFilePreserved psBodyClob psSymS1CInit.res.st.regs = true := rfl
private theorem psPresS1CLoop : regFilePreserved psBodyClob psSymS1CLoop.res.st.regs = true := rfl
private theorem psPresS1CBody : regFilePreserved psBodyClob psSymS1CBody.res.st.regs = true := rfl
private theorem psPresCtrInit : regFilePreserved psBodyClob psSymCtrInit.res.st.regs = true := rfl
private theorem psPresCtrPre  : regFilePreserved psBodyClob psSymCtrPre.res.st.regs  = true := rfl
private theorem psPresCtrNext : regFilePreserved psBodyClob psSymCtrNext.res.st.regs = true := rfl
private theorem psPresWLInit  : regFilePreserved psBodyClob psSymWLInit.res.st.regs  = true := rfl
private theorem psPresWL0     : regFilePreserved psBodyClob psSymWL0.res.st.regs     = true := rfl
private theorem psPresWL1     : regFilePreserved psBodyClob psSymWL1.res.st.regs     = true := rfl
private theorem psPresWLNext  : regFilePreserved psBodyClob psSymWLNext.res.st.regs  = true := rfl
private theorem psPresWTop0   : regFilePreserved psBodyClob psSymWTop0.res.st.regs   = true := rfl
private theorem psPresWTop1   : regFilePreserved psBodyClob psSymWTop1.res.st.regs   = true := rfl
private theorem psPresR97A    : regFilePreserved psBodyClob psSymR97A.res.st.regs    = true := rfl
private theorem psPresR97B    : regFilePreserved psBodyClob psSymR97B.res.st.regs    = true := rfl
private theorem psPresWLoInit : regFilePreserved psBodyClob psSymWLoInit.res.st.regs = true := rfl
private theorem psPresWLo0    : regFilePreserved psBodyClob psSymWLo0.res.st.regs    = true := rfl
private theorem psPresWLoBr1  : regFilePreserved psBodyClob psSymWLoBr1.res.st.regs  = true := rfl
private theorem psPresWLoBr2  : regFilePreserved psBodyClob psSymWLoBr2.res.st.regs  = true := rfl
private theorem psPresWLoMk   : regFilePreserved psBodyClob psSymWLoMk.res.st.regs   = true := rfl
private theorem psPresWLoS1   : regFilePreserved psBodyClob psSymWLoS1.res.st.regs   = true := rfl
private theorem psPresWLoCh   : regFilePreserved psBodyClob psSymWLoCh.res.st.regs   = true := rfl
private theorem psPresWLoHi   : regFilePreserved psBodyClob psSymWLoHi.res.st.regs   = true := rfl
private theorem psPresWLoNext : regFilePreserved psBodyClob psSymWLoNext.res.st.regs = true := rfl
private theorem psPresEpi     : regFilePreserved (.x2 :: psBodyClob) psSymEpi.res.st.regs = true := rfl

private theorem psMemZStep   : psSymZStep.res.st.mem   = [] := rfl
private theorem psMemFRInit  : psSymFRInit.res.st.mem  = [] := rfl
private theorem psMemFRPre   : psSymFRPre.res.st.mem   = [] := rfl
private theorem psMemFRNext  : psSymFRNext.res.st.mem  = [] := rfl
private theorem psMemFCInit  : psSymFCInit.res.st.mem  = [] := rfl
private theorem psMemFCHead  : psSymFCHead.res.st.mem  = [] := rfl
private theorem psMemFinBr   : psSymFinBr.res.st.mem   = [] := rfl
private theorem psMemFinMk   : psSymFinMk.res.st.mem   = [] := rfl
private theorem psMemFinCh   : psSymFinCh.res.st.mem   = [] := rfl
private theorem psMemFinAcc  : psSymFinAcc.res.st.mem  = [] := rfl
private theorem psMemFCBody  : psSymFCBody.res.st.mem  = [] := rfl
private theorem psMemFCNext  : psSymFCNext.res.st.mem  = [] := rfl
private theorem psMemS1RInit : psSymS1RInit.res.st.mem = [] := rfl
private theorem psMemS1RLoop : psSymS1RLoop.res.st.mem = [] := rfl
private theorem psMemS1RBody : psSymS1RBody.res.st.mem = [] := rfl
private theorem psMemS1CInit : psSymS1CInit.res.st.mem = [] := rfl
private theorem psMemS1CLoop : psSymS1CLoop.res.st.mem = [] := rfl
private theorem psMemS1CBody : psSymS1CBody.res.st.mem = [] := rfl
private theorem psMemCtrInit : psSymCtrInit.res.st.mem = [] := rfl
private theorem psMemCtrPre  : psSymCtrPre.res.st.mem  = [] := rfl
private theorem psMemCtrNext : psSymCtrNext.res.st.mem = [] := rfl
private theorem psMemWLInit  : psSymWLInit.res.st.mem  = [] := rfl
private theorem psMemWL0     : psSymWL0.res.st.mem     = [] := rfl
private theorem psMemWL1     : psSymWL1.res.st.mem     = [] := rfl
private theorem psMemWLNext  : psSymWLNext.res.st.mem  = [] := rfl
private theorem psMemWTop0   : psSymWTop0.res.st.mem   = [] := rfl
private theorem psMemWTop1   : psSymWTop1.res.st.mem   = [] := rfl
private theorem psMemR97A    : psSymR97A.res.st.mem    = [] := rfl
private theorem psMemR97B    : psSymR97B.res.st.mem    = [] := rfl
private theorem psMemWLoInit : psSymWLoInit.res.st.mem = [] := rfl
private theorem psMemWLo0    : psSymWLo0.res.st.mem    = [] := rfl
private theorem psMemWLoBr1  : psSymWLoBr1.res.st.mem  = [] := rfl
private theorem psMemWLoBr2  : psSymWLoBr2.res.st.mem  = [] := rfl
private theorem psMemWLoMk   : psSymWLoMk.res.st.mem   = [] := rfl
private theorem psMemWLoS1   : psSymWLoS1.res.st.mem   = [] := rfl
private theorem psMemWLoCh   : psSymWLoCh.res.st.mem   = [] := rfl
private theorem psMemWLoHi   : psSymWLoHi.res.st.mem   = [] := rfl
private theorem psMemWLoNext : psSymWLoNext.res.st.mem = [] := rfl
private theorem psMemEpi     : psSymEpi.res.st.mem     = [] := rfl

/-! ### 4. Refinement Helpers, Stack Frame, and Stage-by-Stage Proofs -/

def packBodyRanges : List (Nat × Nat) :=
  [(0x50, 0xb80), (0x1600, 0x1700)]

def packSigRanges (sp : Word) : List (Nat × Nat) :=
  (sp.toNat - 64, sp.toNat) :: packBodyRanges

private theorem packBodyRanges_aligned :
    ∀ rng ∈ packBodyRanges, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by
  intro rng hrng
  simp only [packBodyRanges, List.mem_cons, List.not_mem_nil, or_false] at hrng
  rcases hrng with rfl | rfl <;> decide

private theorem memEq_body_to_sig (sp : Word) {s t : MachineState}
    (h : MemEqOutside packBodyRanges s t) : MemEqOutside (packSigRanges sp) s t := by
  intro a ha; apply h
  intro rng hrng; exact ha rng (List.mem_cons_of_mem _ hrng)

private theorem memEq_stack_to_sig (sp : Word) {s t : MachineState}
    (h : MemEqOutside [(sp.toNat - 64, sp.toNat)] s t) : MemEqOutside (packSigRanges sp) s t := by
  intro a ha; apply h
  intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
  exact ha (sp.toNat - 64, sp.toNat) List.mem_cons_self

private theorem memEq_of_limbs {s t : MachineState}
    (h : ∀ wa : Word, (wa.toNat < 0x1600 ∨ 0x1700 ≤ wa.toNat) → t.getMem wa = s.getMem wa) :
    MemEqOutside packBodyRanges s t := by
  intro a ha; apply h; exact ha (0x1600, 0x1700) (by simp [packBodyRanges])

private theorem memEq_sigOnly_to_body {s t : MachineState}
    (h : MemEqOutside [(0x50, 0xb80)] s t) : MemEqOutside packBodyRanges s t := by
  intro a ha; apply h; intro rng hrng
  simp only [List.mem_singleton] at hrng; subst hrng
  exact ha (0x50, 0xb80) (by simp [packBodyRanges])

private theorem limbsAt_of_sigOnly_memEq {s t : MachineState} {ls : List Nat}
    (h : MemEqOutside [(0x50, 0xb80)] s t) (hl : LimbsAt s ls) : LimbsAt t ls := fun i hi => by
  have hi' : i < 37 := by unfold N_LIMBS SMALL_LIMBS at hi; exact hi
  have := hl i hi; unfold MachineState.getWord32
  rw [h _ (fun rng hrng => by
    simp only [List.mem_singleton] at hrng; subst hrng
    rw [alignToDword_toNat, limbA_toNat (by omega)]; omega)]
  exact this

private theorem memEq_of_putBits {pos n : Nat} (hbd : pos + n ≤ 22807) {s t : MachineState}
    (h : MemEqOutside [(0x50 + 8 * (pos / 64), 0x50 + 8 * (pos / 64) + (if pos % 64 + n ≤ 64 then 8 else 16))] s t) :
    MemEqOutside [(0x50, 0xb80)] s t := by
  intro a ha; apply h
  intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
  have ha0 := ha (0x50, 0xb80) (by simp)
  by_cases h64 : pos % 64 + n ≤ 64
  · rw [if_pos h64]
    have hhi : 0x50 + 8 * (pos / 64) + 8 ≤ 0xb80 := by omega
    rcases ha0 with hlt | hle <;> omega
  · rw [if_neg h64]
    have hpos_div : pos / 64 ≤ 355 := by omega
    have hhi : 0x50 + 8 * (pos / 64) + 16 ≤ 0xb80 := by omega
    rcases ha0 with hlt | hle <;> omega

private theorem memEq_of_setWord32_limb {i : Nat} (hi : i < N_LIMBS)
    (s : MachineState) (w : BitVec 32) :
    MemEqOutside packBodyRanges s (s.setWord32 (limbA i) w) := by
  intro a ha
  apply getMem_setWord32_ne
  apply limbA_frame (by unfold N_LIMBS SMALL_LIMBS at hi; omega)
  exact ha (0x1600, 0x1700) (by simp [packBodyRanges])

private theorem memEq_roData {s t : MachineState} (hmem : MemEqOutside packBodyRanges s t)
    (hro : RoDataAt s) : RoDataAt t := by
  intro off hoff
  have ha := roData_addr_toNat off hoff
  rw [MemEqOutside.getByte hmem packBodyRanges_aligned _ (by
    intro rng hrng; rw [ha]
    simp only [packBodyRanges, List.mem_cons, List.not_mem_nil, or_false] at hrng
    unfold RODATA_LO RODATA_LEN at *
    rcases hrng with rfl | rfl <;> omega)]
  exact hro off hoff

private theorem memEq_ctrsAt {s t : MachineState} {ctrs : Fin D_LAYERS → Nat}
    (hmem : MemEqOutside packBodyRanges s t) (hc : CtrsAt s ctrs) : CtrsAt t ctrs := fun l => by
  rw [hmem _ (fun rng hrng => by
    rw [ADDR_CTRS, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have := l.isLt; unfold D_LAYERS at this
    simp only [packBodyRanges, List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl <;> omega)]
  exact hc l

private theorem memEq_narrAt {s t : MachineState} {idx : Nat} (hidx : idx ≤ 177) {x : Node}
    (hmem : MemEqOutside packBodyRanges s t) (hn : NarrAt s idx x) : NarrAt t idx x := by
  have hdisj : ∀ off ≤ 16, ∀ rng ∈ packBodyRanges,
      (narrAddr idx + BitVec.ofNat 64 off).toNat < rng.1 ∨
      rng.2 ≤ (narrAddr idx + BitVec.ofNat 64 off).toNat := by
    intro off hoff rng hrng
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hn_toNat : (narrAddr idx).toNat = 0x2000 + 32 * idx := by
      unfold narrAddr; rw [BitVec.toNat_ofNat]; omega
    rw [hn_toNat]
    simp only [packBodyRanges, List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl <;> omega
  refine ⟨?_, ?_, ?_⟩
  · exact (hmem _ (by simpa only [BitVec.add_zero] using hdisj 0 (by decide))).trans hn.1
  · exact (hmem _ (hdisj 8 (by decide))).trans hn.2.1
  · exact (hmem _ (hdisj 16 (by decide))).trans hn.2.2

private theorem memEq_narrSigAt {s t : MachineState} {p : ParsedSig}
    (hmem : MemEqOutside packBodyRanges s t) (hn : NarrSigAt s p) : NarrSigAt t p :=
  ⟨fun k => memEq_narrAt (by have := k.isLt; unfold STEP1_SLOTS at *; omega) hmem (hn.1 k),
   fun k => memEq_narrAt (by have := k.isLt; unfold STEP1_SLOTS CHAIN_SLOTS at *; omega) hmem (hn.2.1 k),
   fun k => memEq_narrAt (by have := k.isLt; unfold STEP1_SLOTS CHAIN_SLOTS MERKLE_SLOTS at *; omega) hmem (hn.2.2.1 k),
   memEq_narrAt (by unfold TOTAL_NODES; decide) hmem hn.2.2.2⟩

private def StackSaved (s0 : MachineState) (sp : Word) (t : MachineState) : Prop :=
  t.getReg .x2 = sp - 64#64 ∧
  t.getMem (sp - 64#64) = s0.getReg .x1 ∧
  t.getMem (sp - 56#64) = s0.getReg .x8 ∧
  t.getMem (sp - 48#64) = s0.getReg .x9 ∧
  t.getMem (sp - 40#64) = s0.getReg .x18 ∧
  t.getMem (sp - 32#64) = s0.getReg .x19 ∧
  t.getMem (sp - 24#64) = s0.getReg .x20 ∧
  t.getMem (sp - 16#64) = s0.getReg .x21

private theorem stackSaved_pres {s0 : MachineState} {sp : Word} (hsp : 0x10000 ≤ sp.toNat)
    {s t : MachineState} (hstk : StackSaved s0 sp s)
    (hreg2 : t.getReg .x2 = s.getReg .x2) (hmem : MemEqOutside packBodyRanges s t) :
    StackSaved s0 sp t := by
  obtain ⟨r2, m0, m8, m16, m24, m32, m40, m48⟩ := hstk
  have hsub : ∀ k ≤ 48, ∀ rng ∈ packBodyRanges,
      (sp - BitVec.ofNat 64 (64 - k)).toNat < rng.1 ∨ rng.2 ≤ (sp - BitVec.ofNat 64 (64 - k)).toNat := by
    intro k hk rng hrng
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    simp only [packBodyRanges, List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl <;> omega
  refine ⟨by rw [hreg2, r2], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hmem _ (hsub 0 (by decide))).trans m0
  · exact (hmem _ (hsub 8 (by decide))).trans m8
  · exact (hmem _ (hsub 16 (by decide))).trans m16
  · exact (hmem _ (hsub 24 (by decide))).trans m24
  · exact (hmem _ (hsub 32 (by decide))).trans m32
  · exact (hmem _ (hsub 40 (by decide))).trans m40
  · exact (hmem _ (hsub 48 (by decide))).trans m48

private theorem readBuffer_sig_getLsbD (s : MachineState) {b : Nat} (hb : b < 8 * S_BYTES) :
    (readBuffer s LAYOUT_SIG S_BYTES).getLsbD b = SigBit s b := by
  rw [readBuffer_getLsbD s LAYOUT_SIG S_BYTES b hb]
  have hdiv : b / 8 = 8 * (b / 64) + (b / 8) % 8 := by omega
  have haddr : BitVec.ofNat 64 (LAYOUT_SIG + b / 8) =
      BitVec.ofNat 64 ((0x50#64 : Word).toNat + (8 * (b / 64) + (b / 8) % 8)) := by
    rw [show (0x50#64 : Word).toNat = LAYOUT_SIG by rfl, ← hdiv]
  rw [haddr, getByte_aligned_eq s 0x50#64 (by decide) (b / 64) ((b / 8) % 8)
    (Nat.mod_lt _ (by decide)) (by unfold S_BYTES at hb; simp; omega)]
  have hlt8 : b % 8 < 8 := Nat.mod_lt b (by decide)
  rw [extractByte_getLsbD]
  simp only [hlt8, decide_true, Bool.true_and]
  have hsig : (0x50#64 : Word) + BitVec.ofNat 64 (8 * (b / 64)) = sigW (b / 64) := by
    apply BitVec.eq_of_toNat_eq
    unfold sigW
    rw [BitVec.toNat_add, show (0x50#64 : Word).toNat = 0x50 from rfl, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    unfold S_BYTES at hb; omega
  rw [hsig, SigBit]
  congr 1; omega

private theorem bv_ult_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  unfold BitVec.ult; rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb]

private theorem slt_ofNat_zero_false {n : Nat} (hn : n < 2 ^ 63) :
    BitVec.slt (BitVec.ofNat 64 n) 0#64 = false := by
  unfold BitVec.slt BitVec.toInt
  rw [bv_ofNat_toNat_of_lt (by omega)]; simp; omega

private theorem slt_neg1_zero_true : BitVec.slt 0xffffffffffffffff#64 0#64 = true := by decide

private theorem narrAddr_toNat {idx : Nat} (hidx : idx ≤ 178) :
    (narrAddr idx).toNat = 0x2000 + 32 * idx := by
  unfold narrAddr; rw [BitVec.toNat_ofNat]; omega

private theorem narrAddr_off_toNat {idx off : Nat} (hidx : idx ≤ 177) (hoff : off ≤ 24) :
    (narrAddr idx + BitVec.ofNat 64 off).toNat = 0x2000 + 32 * idx + off := by
  rw [BitVec.toNat_add, narrAddr_toNat (by omega), BitVec.toNat_ofNat]; omega

private theorem narrAddr_valid {idx off : Nat} (hidx : idx ≤ 177) (hoff : off ≤ 24) (hal : off % 8 = 0) :
    accessValid (narrAddr idx + BitVec.ofNat 64 off) 8 = true :=
  accessValid_of_nat _ 8 (by rw [narrAddr_off_toNat hidx hoff]; unfold MEMORY_BYTES; omega)
    (by rw [narrAddr_off_toNat hidx hoff]; omega)

private theorem ctr_ro_addr {l : Nat} (hl : l < 4) :
    (BitVec.ofNat 64 l <<< 6) + 0xffff20#64 = RODATA_BASE + BitVec.ofNat 64 (400 + 64 * l + 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv_ofNat_shl, BitVec.toNat_ofNat,
    roData_addr_toNat _ (by unfold RODATA_LEN; omega)]
  unfold RODATA_LO; simp; omega

private theorem ctr_ro_valid {l : Nat} (hl : l < 4) :
    accessValid (RODATA_BASE + BitVec.ofNat 64 (400 + 64 * l + 32)) 8 = true :=
  accessValid_of_nat _ 8
    (by rw [roData_addr_toNat _ (by unfold RODATA_LEN; omega)]; unfold RODATA_LO MEMORY_BYTES; omega)
    (by rw [roData_addr_toNat _ (by unfold RODATA_LEN; omega)]; unfold RODATA_LO; omega)

private theorem ctr_in_addr {l : Nat} (_hl : l < 4) :
    (BitVec.ofNat 64 l <<< 3) + 0x1340#64 = ADDR_CTRS + BitVec.ofNat 64 (8 * l) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv_ofNat_shl, BitVec.toNat_add, ADDR_CTRS]; simp; omega

private theorem ctr_in_valid {l : Nat} (hl : l < 4) :
    accessValid (ADDR_CTRS + BitVec.ofNat 64 (8 * l)) 8 = true :=
  accessValid_of_nat _ 8 (by rw [ADDR_CTRS, BitVec.toNat_add]; unfold MEMORY_BYTES; simp; omega)
    (by rw [ADDR_CTRS, BitVec.toNat_add]; simp)

private theorem getReg_setWord32 (s : MachineState) (a : Word) (w : BitVec 32) (r : Reg) :
    (s.setWord32 a w).getReg r = s.getReg r := rfl

private theorem sp_add_off (sp v : Word) (k : Nat) (hv : v.toNat = 2 ^ 64 - k)
    (hk1 : 1 ≤ k) (hk64 : k ≤ 64) :
    sp + v = sp - BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, hv]
  omega

private theorem bv_and_not_one_eq_of_even (w : Word) (heven : w.toNat % 2 = 0) :
    w &&& ~~~1#64 = w := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, decide_eq_true hj, Bool.true_and]
  cases j with
  | zero =>
    have h0 : w.getLsbD 0 = false := by
      rw [BitVec.getLsbD_eq_getElem (i := 0) (by decide), BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero, heven]
      rfl
    rw [h0]; rfl
  | succ j =>
    have h1 : (1#64 : Word).getLsbD (j + 1) = false := by
      rw [BitVec.getLsbD_ofNat, decide_eq_true hj, Bool.true_and, Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))]
      rfl
    simp [h1]

private theorem ps_prologue {image : Image} {base : Word} (hcode : CodeAt image base packSigCode)
    (s : MachineState) (hpc : s.pc = base)
    (hsp_lo : 0x10000 ≤ (s.getReg .x2).toNat) (hsp_hi : (s.getReg .x2).toNat ≤ RODATA_LO)
    (hsp8 : (s.getReg .x2).toNat % 8 = 0) :
    ∃ t : MachineState, Steps image s 12 12 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 12) ∧
      t.getReg .x5 = limbA 0 ∧
      t.getReg .x6 = limbA 37 ∧
      StackSaved s (s.getReg .x2) t ∧
      RegsPreserved (.x2 :: psBodyClob) s t ∧
      MemEqOutside [( (s.getReg .x2).toNat - 64, (s.getReg .x2).toNat )] s t := by
  obtain ⟨sp, hsp⟩ : ∃ sp, s.getReg .x2 = sp := ⟨_, rfl⟩
  rw [hsp] at hsp_lo hsp_hi hsp8 ⊢
  have hsub : CodeAt image base psBlkPro := by
    change CodeAt image base ((packSigWords.drop 0).take 12)
    simpa only [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using ps_sub hcode 0 12 (by decide)
  have h16 : sp + 0xfffffffffffffff0#64 = sp - 16#64 := sp_add_off sp _ 16 rfl (by decide) (by decide)
  have h24 : sp + 0xffffffffffffffe8#64 = sp - 24#64 := sp_add_off sp _ 24 rfl (by decide) (by decide)
  have h32 : sp + 0xffffffffffffffe0#64 = sp - 32#64 := sp_add_off sp _ 32 rfl (by decide) (by decide)
  have h40 : sp + 0xffffffffffffffd8#64 = sp - 40#64 := sp_add_off sp _ 40 rfl (by decide) (by decide)
  have h48 : sp + 0xffffffffffffffd0#64 = sp - 48#64 := sp_add_off sp _ 48 rfl (by decide) (by decide)
  have h56 : sp + 0xffffffffffffffc8#64 = sp - 56#64 := sp_add_off sp _ 56 rfl (by decide) (by decide)
  have h64 : sp + 0xffffffffffffffc0#64 = sp - 64#64 := sp_add_off sp _ 64 rfl (by decide) (by decide)
  have hvalSub : ∀ k, 16 ≤ k → k ≤ 64 → k % 8 = 0 → accessValid (sp - BitVec.ofNat 64 k) 8 = true := by
    intro k hk16 hk64 hal
    refine accessValid_of_nat _ 8 ?_ ?_
    · rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold RODATA_LO MEMORY_BYTES at *; omega
    · rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hobl : psSymPro.res.obligs s := by
    simp only [Result.obligs, psSymPro.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp,
      h16, h24, h32, h40, h48, h56, h64]
    repeat' apply And.intro
    all_goals (apply hvalSub <;> decide)
  have hst : Steps image s 12 12 _ := Steps.of_eq (symRun_reloc psSymPro psIndepPro hsub s hpc hobl) rfl rfl
  set t := psSymPro.res.st.toState s (psSymPro.res.pc.eval s + (base - 0x1000#64)) with ht
  have hne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun _ _ h he => h (congrArg BitVec.toNat he)
  have hneSub : ∀ a b : Nat, 16 ≤ a → a ≤ 64 → 16 ≤ b → b ≤ 64 → a ≠ b →
      sp - BitVec.ofNat 64 a ≠ sp - BitVec.ofNat 64 b := fun a b ha1 ha2 hb1 hb2 hab =>
    hne _ _ (by rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega)
  have hmem : MemEqOutside [(sp.toNat - 64, sp.toNat)] s t := SymState.memEqOutside s _ (by
    intro kv hkv addr had
    have hdisj := had (sp.toNat - 64, sp.toNat) List.mem_cons_self
    simp only [psSymPro.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval, E.eval, hsp, h16, h24, h32, h40, h48, h56, h64];
       exact hne _ _ (by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)))
  refine ⟨t, hst, ?_, ?_, ?_, ?_, SymState.regsPreserved psPresPro s _, hmem⟩
  · simp only [ht, SymState.toState_pc, psSymPro.res, E.eval]
    exact bv_reloc_pc0 base (BitVec.ofNat 64 (4 * 12))
  · simp only [ht, SymState.toState_getReg, psSymPro.res, RegFile.get, E.eval]; rfl
  · simp only [ht, SymState.toState_getReg, psSymPro.res, RegFile.get, E.eval]; rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [ht, SymState.toState_getReg, psSymPro.res, RegFile.get, E.eval, BinOp.eval, hsp, h64]
    · simp only [ht, SymState.toState_getMem, psSymPro.res, memEval, Addr.eval, E.eval,
        hsp, h16, h24, h32, h40, h48, h56, h64]
      repeat' first | rw [ite_true] | rw [if_pos rfl] | rw [if_neg (hneSub _ _ (by decide) (by decide) (by decide) (by decide) (by decide))]
    · simp only [ht, SymState.toState_getMem, psSymPro.res, memEval, Addr.eval, E.eval,
        hsp, h16, h24, h32, h40, h48, h56, h64]
      repeat' first | rw [ite_true] | rw [if_pos rfl] | rw [if_neg (hneSub _ _ (by decide) (by decide) (by decide) (by decide) (by decide))]
    · simp only [ht, SymState.toState_getMem, psSymPro.res, memEval, Addr.eval, E.eval,
        hsp, h16, h24, h32, h40, h48, h56, h64]
      repeat' first | rw [ite_true] | rw [if_pos rfl] | rw [if_neg (hneSub _ _ (by decide) (by decide) (by decide) (by decide) (by decide))]
    · simp only [ht, SymState.toState_getMem, psSymPro.res, memEval, Addr.eval, E.eval,
        hsp, h16, h24, h32, h40, h48, h56, h64]
      repeat' first | rw [ite_true] | rw [if_pos rfl] | rw [if_neg (hneSub _ _ (by decide) (by decide) (by decide) (by decide) (by decide))]
    · simp only [ht, SymState.toState_getMem, psSymPro.res, memEval, Addr.eval, E.eval,
        hsp, h16, h24, h32, h40, h48, h56, h64]
      repeat' first | rw [ite_true] | rw [if_pos rfl] | rw [if_neg (hneSub _ _ (by decide) (by decide) (by decide) (by decide) (by decide))]
    · simp only [ht, SymState.toState_getMem, psSymPro.res, memEval, Addr.eval, E.eval,
        hsp, h16, h24, h32, h40, h48, h56, h64]
      repeat' first | rw [ite_true] | rw [if_pos rfl] | rw [if_neg (hneSub _ _ (by decide) (by decide) (by decide) (by decide) (by decide))]
    · simp only [ht, SymState.toState_getMem, psSymPro.res, memEval, Addr.eval, E.eval,
        hsp, h16, h24, h32, h40, h48, h56, h64]
      rw [ite_true]

private theorem ps_epilogue {image : Image} {base : Word} (hcode : CodeAt image base packSigCode)
    (s0 t : MachineState) (htpc : t.pc = base + BitVec.ofNat 64 (4 * 179))
    (hsp_lo : 0x10000 ≤ (s0.getReg .x2).toNat) (hsp_hi : (s0.getReg .x2).toNat ≤ RODATA_LO)
    (hsp8 : (s0.getReg .x2).toNat % 8 = 0)
    (hstk : StackSaved s0 (s0.getReg .x2) t)
    (hregs : RegsPreserved (.x2 :: psBodyClob) s0 t) :
    ∃ u : MachineState, Steps image t 9 9 u ∧
      u.pc = s0.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved packSigClob s0 u ∧
      (∀ a, u.getMem a = t.getMem a) := by
  obtain ⟨sp, hsp⟩ : ∃ sp, s0.getReg .x2 = sp := ⟨_, rfl⟩
  rw [hsp] at hsp_lo hsp_hi hsp8 hstk
  obtain ⟨hr2, hm0, hm8, hm16, hm24, hm32, hm40, hm48⟩ := hstk
  have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 179)) psBlkEpi := ps_sub hcode 179 8 (by decide)
  have hadd : ∀ k ≤ 48, (sp - 64#64) + BitVec.ofNat 64 k = sp - BitVec.ofNat 64 (64 - k) := by
    intro k hk; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := sp.isLt; omega
  have ha0  : (sp - 64#64) + 0#64  = sp - 64#64 := BitVec.add_zero _
  have ha8  : (sp - 64#64) + 8#64  = sp - 56#64 := by simpa using hadd 8  (by decide)
  have ha16 : (sp - 64#64) + 16#64 = sp - 48#64 := by simpa using hadd 16 (by decide)
  have ha24 : (sp - 64#64) + 24#64 = sp - 40#64 := by simpa using hadd 24 (by decide)
  have ha32 : (sp - 64#64) + 32#64 = sp - 32#64 := by simpa using hadd 32 (by decide)
  have ha40 : (sp - 64#64) + 40#64 = sp - 24#64 := by simpa using hadd 40 (by decide)
  have ha48 : (sp - 64#64) + 48#64 = sp - 16#64 := by simpa using hadd 48 (by decide)
  have hvalSub : ∀ k, 16 ≤ k → k ≤ 64 → k % 8 = 0 → accessValid (sp - BitVec.ofNat 64 k) 8 = true := by
    intro k hk16 hk64 hal
    refine accessValid_of_nat _ 8 ?_ ?_
    · rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold RODATA_LO MEMORY_BYTES at *; omega
    · rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hobl : psSymEpi.res.obligs t := by
    simp only [Result.obligs, psSymEpi.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      hr2, ha0, ha8, ha16, ha24, ha32, ha40, ha48]
    repeat' apply And.intro
    all_goals (apply hvalSub <;> decide)
  have hst : Steps image t 8 8 _ := Steps.of_eq (symRun_reloc psSymEpi psIndepEpi hsub t htpc hobl) rfl rfl
  set v := psSymEpi.res.st.toState t (psSymEpi.res.pc.eval t + (base + BitVec.ofNat 64 (4 * 179) - 0x1000#64)) with hv
  have hvpc : v.pc = base + BitVec.ofNat 64 (4 * 187) := by
    simp only [hv, SymState.toState_pc, psSymEpi.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 179)) (BitVec.ofNat 64 (4 * 8))
  have hret := Steps.of_ret hcode 187 rfl v hvpc
  have hregsEpi : RegsPreserved (.x2 :: psBodyClob) t v := SymState.regsPreserved psPresEpi t _
  have hv_x1 : v.getReg .x1 = s0.getReg .x1 := by
    simp only [hv, SymState.toState_getReg, psSymEpi.res, RegFile.get, E.eval, hr2, hm0]
  have hv_x2 : v.getReg .x2 = sp := by
    simp only [hv, SymState.toState_getReg, psSymEpi.res, RegFile.get, E.eval, BinOp.eval, hr2]
    exact BitVec.sub_add_cancel sp 64#64
  have hv_x8 : v.getReg .x8 = s0.getReg .x8 := by
    simp only [hv, SymState.toState_getReg, psSymEpi.res, RegFile.get, E.eval, BinOp.eval, hr2, ha8, hm8]
  have hv_x9 : v.getReg .x9 = s0.getReg .x9 := by
    simp only [hv, SymState.toState_getReg, psSymEpi.res, RegFile.get, E.eval, BinOp.eval, hr2, ha16, hm16]
  have hv_x18 : v.getReg .x18 = s0.getReg .x18 := by
    simp only [hv, SymState.toState_getReg, psSymEpi.res, RegFile.get, E.eval, BinOp.eval, hr2, ha24, hm24]
  have hv_x19 : v.getReg .x19 = s0.getReg .x19 := by
    simp only [hv, SymState.toState_getReg, psSymEpi.res, RegFile.get, E.eval, BinOp.eval, hr2, ha32, hm32]
  have hv_x20 : v.getReg .x20 = s0.getReg .x20 := by
    simp only [hv, SymState.toState_getReg, psSymEpi.res, RegFile.get, E.eval, BinOp.eval, hr2, ha40, hm40]
  have hv_x21 : v.getReg .x21 = s0.getReg .x21 := by
    simp only [hv, SymState.toState_getReg, psSymEpi.res, RegFile.get, E.eval, BinOp.eval, hr2, ha48, hm48]
  refine ⟨_, Steps.of_eq (hst.trans hret) rfl rfl, ?_, ?_, ?_⟩
  · rw [hv_x1]; rfl
  · intro r hr; rw [MachineState.getReg_setPC]
    by_cases hr1 : r = .x1; · subst hr1; exact hv_x1
    by_cases hr2' : r = .x2; · subst hr2'; exact hv_x2.trans hsp.symm
    by_cases hr8 : r = .x8; · subst hr8; exact hv_x8
    by_cases hr9 : r = .x9; · subst hr9; exact hv_x9
    by_cases hr18 : r = .x18; · subst hr18; exact hv_x18
    by_cases hr19 : r = .x19; · subst hr19; exact hv_x19
    by_cases hr20 : r = .x20; · subst hr20; exact hv_x20
    by_cases hr21 : r = .x21; · subst hr21; exact hv_x21
    have hnot : r ∉ (.x2 :: psBodyClob) := by
      intro hbad
      simp only [psBodyClob, packSigClob, List.mem_cons, List.not_mem_nil, or_false] at hr hbad
      simp_all
    exact (hregsEpi r hnot).trans (hregs r hnot)
  · intro a; rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil psMemEpi t _ a

private theorem ps_call_mulAddLimbs {image : Image} {base : Word}
    (hcode : CodeAt image base packSigCode)
    (hma : CodeAt image (base - 0x84#64) mulAddLimbsCode)
    (idx : Nat) (_hidx : idx + 1 ≤ 188) (w : BitVec 32) (off : BitVec 21)
    (hw : packSigWords[idx]? = some w)
    (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : BitVec.ofNat 64 (4 * idx) + signExtend21 off = 0xffffffffffffff7c#64)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx))
    (D c : Nat) (hD : D ≤ 2 ^ 32) (hc : c < 2 ^ 32) (ls : List Nat) (hlen : ls.length = N_LIMBS)
    (hok : FracCodec.LimbsOK ls) (hlimbs : LimbsAt s ls)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 D) (ha1 : s.getReg .x11 = BitVec.ofNat 64 c) :
    ∃ t : MachineState, Steps image s 265 376 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      LimbsAt t (FracCodec.mulAddLimbs32 D ls c).1 ∧
      t.getReg .x11 = BitVec.ofNat 64 (FracCodec.mulAddLimbs32 D ls c).2 ∧
      RegsPreserved (.x1 :: mulAddLimbsClob) s t ∧
      (∀ wa : Word, (wa.toNat < 0x1600 ∨ 0x1700 ≤ wa.toNat) → t.getMem wa = s.getMem wa) := by
  have hf : fetch image s = some (.base (.JAL .x1 off)) := by
    rw [CodeAt.fetch_at (packSigCode_eq ▸ hcode) idx w hw s hpc, hdec]
  have hj := Steps.of_jal_ra hf
  set s1 := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off) with hs1
  have hs1pc : s1.pc = base - 0x84#64 := by
    simp only [hs1, hpc]
    change (base + BitVec.ofNat 64 (4 * idx)) + signExtend21 off = base - 0x84#64
    rw [BitVec.add_assoc, htgt, show (0xffffffffffffff7c#64 : Word) = -0x84#64 from rfl,
      ← BitVec.sub_eq_add_neg]
  have hs1_ra : s1.getReg .x1 = base + BitVec.ofNat 64 (4 * (idx + 1)) := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq, hpc,
      BitVec.add_assoc, show BitVec.ofNat 64 (4 * idx) + 4#64 = BitVec.ofNat 64 (4 * (idx + 1)) from by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega]
    decide
  have hs1_a0 : s1.getReg .x10 = BitVec.ofNat 64 D := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s .x1 .x10 _ (by decide), ha0]
  have hs1_a1 : s1.getReg .x11 = BitVec.ofNat 64 c := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s .x1 .x11 _ (by decide), ha1]
  have hs1_limbs : LimbsAt s1 ls := fun i hi => by
    have := hlimbs i hi; simpa [hs1, MachineState.getWord32] using this
  obtain ⟨t, hsub, htpc, htlimbs, hta1, hregs, hmem⟩ :=
    mulAddLimbs_spec hma s1 hs1pc D c hD hc ls hlen hok hs1_limbs hs1_a0 hs1_a1
  have hret_pc : s1.getReg .x1 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * (idx + 1)) := by
    rw [hs1_ra]
    apply bv_and_not_one_eq_of_even
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; have := hcode.2.1; omega
  refine ⟨t, Steps.of_eq (hj.trans hsub) (by omega) (by omega), htpc.trans hret_pc,
    htlimbs, hta1, fun r hr => ?_, fun wa hwa => hmem wa hwa⟩
  have hr1 : r ≠ .x1 := fun h => hr (by simp [h])
  have hr_ma : r ∉ mulAddLimbsClob := fun h => hr (by simp [h])
  rw [hregs r hr_ma]
  rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s .x1 r _ hr1.symm]

private theorem ps_call_putBits {image : Image} {base : Word}
    (hcode : CodeAt image base packSigCode)
    (hpb : CodeAt image (base - 0x54#64) putBitsCode)
    (idx : Nat) (_hidx : idx + 1 ≤ 188) (w : BitVec 32) (off : BitVec 21)
    (hw : packSigWords[idx]? = some w)
    (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (htgt : BitVec.ofNat 64 (4 * idx) + signExtend21 off = 0xffffffffffffffac#64)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx))
    (pos n : Nat) (v : Word) (hpos : pos + n ≤ 22807) (hn1 : 1 ≤ n) (hn : n ≤ 64)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 pos) (ha1 : s.getReg .x11 = BitVec.ofNat 64 n)
    (ha2 : s.getReg .x12 = v)
    (p : ParsedSig)
    (hsig_lo : ∀ b < pos, SigBit s b = sigBit p b)
    (hsig_zero : ∀ b, pos ≤ b → b < 8 * S_BYTES → SigBit s b = false)
    (hv_bits : ∀ j < n, v.getLsbD j = sigBit p (pos + j)) :
    ∃ t : MachineState, ∃ k, k ≤ 22 ∧ Steps image s k k t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      (∀ b < pos + n, SigBit t b = sigBit p b) ∧
      (∀ b, pos + n ≤ b → b < 8 * S_BYTES → SigBit t b = false) ∧
      MemEqOutside [(0x50, 0xb80)] s t ∧
      RegsPreserved (.x1 :: putBitsClob) s t := by
  have hf : fetch image s = some (.base (.JAL .x1 off)) := by
    rw [CodeAt.fetch_at (packSigCode_eq ▸ hcode) idx w hw s hpc, hdec]
  have hj := Steps.of_jal_ra hf
  set s1 := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 off) with hs1
  have hs1pc : s1.pc = base - 0x54#64 := by
    simp only [hs1, hpc]
    change (base + BitVec.ofNat 64 (4 * idx)) + signExtend21 off = base - 0x54#64
    rw [BitVec.add_assoc, htgt, show (0xffffffffffffffac#64 : Word) = -0x54#64 from rfl,
      ← BitVec.sub_eq_add_neg]
  have hs1_ra : s1.getReg .x1 = base + BitVec.ofNat 64 (4 * (idx + 1)) := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq, hpc,
      BitVec.add_assoc, show BitVec.ofNat 64 (4 * idx) + 4#64 = BitVec.ofNat 64 (4 * (idx + 1)) from by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega]
    decide
  have hs1_a0 : s1.getReg .x10 = BitVec.ofNat 64 pos := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s .x1 .x10 _ (by decide), ha0]
  have hs1_a1 : s1.getReg .x11 = BitVec.ofNat 64 n := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s .x1 .x11 _ (by decide), ha1]
  have hs1_a2 : s1.getReg .x12 = v := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s .x1 .x12 _ (by decide), ha2]
  obtain ⟨t, k, hk, hsub, htpc, hbits, hmem, hregs⟩ :=
    putBits_spec hpb s1 hs1pc pos n v (by omega) hn1 hn hs1_a0 hs1_a1 hs1_a2
  have hret_pc : s1.getReg .x1 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * (idx + 1)) := by
    rw [hs1_ra]
    apply bv_and_not_one_eq_of_even
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; have := hcode.2.1; omega
  have hs1_sig : ∀ b, SigBit s1 b = SigBit s b := fun b => by unfold SigBit; rfl
  refine ⟨t, k + 1, by omega, Steps.of_eq (hj.trans hsub) (by omega) (by omega), htpc.trans hret_pc,
    fun b hb => ?_, fun b hb1 hb2 => ?_, memEq_of_putBits hpos hmem, fun r hr => ?_⟩
  · rw [hbits b (by omega), hs1_sig]
    by_cases hbp : b < pos
    · rw [hsig_lo b hbp]; simp [show ¬ pos ≤ b by omega]
    · have hbn : b - pos < n := by omega
      rw [hsig_zero b (by omega) (by unfold S_BYTES; omega), decide_eq_true (by omega),
        decide_eq_true hb, hv_bits (b - pos) hbn, show pos + (b - pos) = b by omega]
      simp
  · rw [hbits b (by unfold S_BYTES at hb2; omega), hs1_sig, hsig_zero b (by omega) hb2]
    simp [show ¬ b < pos + n by omega]
  · have hr1 : r ≠ .x1 := fun h => hr (by simp [h])
    have hr_pb : r ∉ putBitsClob := fun h => hr (by simp [h])
    rw [hregs r hr_pb]
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s .x1 r _ hr1.symm]

private theorem ma_sub_body : ∀ r ∈ (.x1 :: mulAddLimbsClob), r ∈ psBodyClob := by
  intro r hr
  simp only [mulAddLimbsClob, psBodyClob, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp

private theorem pb_sub_body : ∀ r ∈ (.x1 :: putBitsClob), r ∈ psBodyClob := by
  intro r hr
  simp only [putBitsClob, psBodyClob, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-! ### 4B. Section Lemmas for Packing Loops (`zlimbs`, `frem`, `fchunk`, `s1`, `ctr`, `wlimbs`, `wtop`, `r97`, `wlo`) -/

private theorem bv_ofNat_mul_add_lt {a b c : Nat}
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hc : c < 2 ^ 64) (habc : a * b + c < 2 ^ 64) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b + BitVec.ofNat 64 c = BitVec.ofNat 64 (a * b + c) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc,
    Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_add_right _ c) habc),
    Nat.mod_eq_of_lt habc]

private theorem narr0_addr_eq {idx : Nat} (hidx : idx ≤ 177) :
    (BitVec.ofNat 64 idx <<< 5) + 0x2000#64 = narrAddr idx := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv_ofNat_shl, BitVec.toNat_ofNat, narrAddr_toNat (by omega)]
  simp; omega

private theorem narr8_addr_eq {idx : Nat} (hidx : idx ≤ 177) :
    (BitVec.ofNat 64 idx <<< 5) + 0x2008#64 = narrAddr idx + 8#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv_ofNat_shl, BitVec.toNat_ofNat, narrAddr_off_toNat hidx (by decide)]
  simp; omega

private theorem narr16_addr_eq {idx : Nat} (hidx : idx ≤ 177) :
    (BitVec.ofNat 64 idx <<< 5) + 0x2010#64 = narrAddr idx + 16#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv_ofNat_shl, BitVec.toNat_ofNat, narrAddr_off_toNat hidx (by decide)]
  simp; omega

private theorem chunkRadices_len : chunkRadices.length = 42 := by
  simp only [chunkRadices, List.length_append, List.length_cons, List.length_nil, List.length_replicate]

private theorem chunkDigits_len (p : ParsedSig) : (chunkDigits p).length = 42 := by
  simp only [chunkDigits, List.length_append, List.length_cons, List.length_nil, List.length_ofFn]

private theorem chunkRadices_pos : ∀ r ∈ chunkRadices, 0 < r := by
  intro r hr
  simp only [chunkRadices, List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil, or_false] at hr
  rcases hr with (((rfl | rfl | rfl | rfl | rfl | rfl) | ⟨_, rfl⟩) | (rfl | rfl)) <;> decide

set_option exponentiation.threshold 2000 in
private theorem chunkRadices_prod_lt : chunkRadices.prod < 2 ^ (32 * N_LIMBS) := by
  unfold chunkRadices N_LIMBS SMALL_LIMBS htMaxCtr
  simp only [List.prod_append, List.prod_cons, List.prod_nil, List.prod_replicate]
  decide

private theorem prod_drop_le {rs : List Nat} (hrs : ∀ r ∈ rs, 0 < r) (k : Nat) :
    (rs.drop k).prod ≤ rs.prod := by
  conv_rhs => rw [← List.take_append_drop k rs, List.prod_append]
  have h1 : 0 < (rs.take k).prod := FracCodec.prod_pos (fun r hr => hrs r (List.mem_of_mem_take hr))
  exact Nat.le_mul_of_pos_left _ h1

private theorem valid_drop : ∀ {rs xs : List Nat} (k : Nat),
    FracCodec.valid rs xs = true → FracCodec.valid (rs.drop k) (xs.drop k) = true
  | rs, xs, 0, h => by simpa using h
  | [], [], _ + 1, h => by simpa using h
  | [], _ :: _, _ + 1, h => by simp [FracCodec.valid] at h
  | _ :: _, [], _ + 1, h => by simp [FracCodec.valid] at h
  | _ :: _, _ :: _, k + 1, h => by
    rw [FracCodec.valid_cons] at h
    exact valid_drop k h.2

private theorem mulAdd_encode_cons {D d : Nat} {rs xs : List Nat}
    (hval : FracCodec.valid rs xs = true) (hprod : (D :: rs).prod < 2 ^ (32 * N_LIMBS))
    {ls : List Nat} (hlen : ls.length = N_LIMBS)
    (hof : FracCodec.ofLimbs ls = FracCodec.encode rs xs) (hd : d < D) :
    (FracCodec.mulAddLimbs32 D ls d).2 = 0 ∧
    FracCodec.ofLimbs (FracCodec.mulAddLimbs32 D ls d).1 =
      FracCodec.encode (D :: rs) (d :: xs) := by
  have hlt_enc : FracCodec.encode rs xs < rs.prod := FracCodec.encode_lt hval
  have hlt_sub : FracCodec.ofLimbs ls * D + d < 2 ^ (32 * N_LIMBS) := by
    have h1 : FracCodec.encode rs xs + 1 ≤ rs.prod := hlt_enc
    have h2 : D * (FracCodec.encode rs xs + 1) ≤ D * rs.prod := Nat.mul_le_mul_left D h1
    rw [Nat.mul_add, Nat.mul_one] at h2
    simp only [List.prod_cons] at hprod
    rw [hof, Nat.mul_comm]; omega
  have hspec := FracCodec.mulAddLimbs32_spec D ls d
  rw [hlen] at hspec
  have hcarry : (FracCodec.mulAddLimbs32 D ls d).2 = 0 := by
    by_contra hc
    have hpos : 1 ≤ (FracCodec.mulAddLimbs32 D ls d).2 := Nat.one_le_iff_ne_zero.mpr hc
    have hge : 2 ^ (32 * N_LIMBS) ≤ 2 ^ (32 * N_LIMBS) * (FracCodec.mulAddLimbs32 D ls d).2 :=
      Nat.le_mul_of_pos_right _ hpos
    omega
  refine ⟨hcarry, ?_⟩
  rw [hcarry, Nat.mul_zero, Nat.add_zero] at hspec
  rw [hspec, FracCodec.encode_cons, hof, Nat.mul_comm, Nat.add_comm]

private theorem mulAdd_chunk_step {p : ParsedSig} (hp : Encodable p)
    (idx : Nat) (hidx : idx < 42) {ls : List Nat} (hlen : ls.length = N_LIMBS)
    (hof : FracCodec.ofLimbs ls =
      FracCodec.encode (chunkRadices.drop (idx + 1)) ((chunkDigits p).drop (idx + 1))) :
    let D := chunkRadices[idx]'(by rw [chunkRadices_len]; omega)
    let d := (chunkDigits p)[idx]'(by rw [chunkDigits_len]; omega)
    D ≤ 2 ^ 32 ∧ d < 2 ^ 32 ∧
    (FracCodec.mulAddLimbs32 D ls d).2 = 0 ∧
    FracCodec.ofLimbs (FracCodec.mulAddLimbs32 D ls d).1 =
      FracCodec.encode (chunkRadices.drop idx) ((chunkDigits p).drop idx) := by
  have hvalid := (encode_chunkDigits hp).1
  have hdrop_val : FracCodec.valid (chunkRadices.drop idx) ((chunkDigits p).drop idx) = true :=
    valid_drop idx hvalid
  have hlenR : idx < chunkRadices.length := by rw [chunkRadices_len]; omega
  have hlenX : idx < (chunkDigits p).length := by rw [chunkDigits_len]; omega
  have hr_split : chunkRadices[idx]'hlenR :: chunkRadices.drop (idx + 1) = chunkRadices.drop idx := by
    rw [List.cons_getElem_drop_succ]
  have hx_split : (chunkDigits p)[idx]'hlenX :: (chunkDigits p).drop (idx + 1) = (chunkDigits p).drop idx := by
    rw [List.cons_getElem_drop_succ]
  rw [← hr_split, ← hx_split, FracCodec.valid_cons] at hdrop_val
  have hD_le : chunkRadices[idx]'hlenR ≤ 2 ^ 32 := chunkRadices_le _ (List.getElem_mem hlenR)
  have hd_lt32 : (chunkDigits p)[idx]'hlenX < 2 ^ 32 := lt_of_lt_of_le hdrop_val.1 hD_le
  have hprod : (chunkRadices[idx]'hlenR :: chunkRadices.drop (idx + 1)).prod < 2 ^ (32 * N_LIMBS) := by
    rw [hr_split]
    exact lt_of_le_of_lt (prod_drop_le chunkRadices_pos idx) chunkRadices_prod_lt
  obtain ⟨h0, heq⟩ := mulAdd_encode_cons hdrop_val.2 hprod hlen hof hdrop_val.1
  rw [hr_split, hx_split] at heq
  exact ⟨hD_le, hd_lt32, h0, heq⟩

private theorem encode_replicate_step (r n : Nat) (f : Nat → Nat) :
    FracCodec.encode (List.replicate n r) (List.ofFn fun m : Fin n => f (m.val + 1)) * r + f 0 =
      FracCodec.encode (List.replicate (n + 1) r) (List.ofFn fun m : Fin (n + 1) => f m.val) := by
  have hofn : (List.ofFn fun m : Fin (n + 1) => f m.val) = f 0 :: List.ofFn fun m : Fin n => f (m.val + 1) := by
    rw [List.ofFn_succ]; rfl
  rw [hofn, show List.replicate (n + 1) r = r :: List.replicate n r from rfl,
    FracCodec.encode_cons, Nat.mul_comm, Nat.add_comm _ (f 0)]

private theorem chunkRadices_ctr {l : Nat} (hl : l < 4) :
    chunkRadices[l]'(by rw [chunkRadices_len]; omega) = htMaxCtr l := by
  simp only [chunkRadices, List.append_assoc]
  rw [List.getElem_append_left (by simp only [List.length_cons, List.length_nil]; omega)]
  have hl' : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases hl' with rfl | rfl | rfl | rfl <;> rfl

private theorem chunkDigits_ctr (p : ParsedSig) {l : Nat} (hl : l < 4) :
    (chunkDigits p)[l]'(by rw [chunkDigits_len]; omega) = p.ctrsHt ⟨l, hl⟩ := by
  simp only [chunkDigits, List.append_assoc]
  rw [List.getElem_append_left (by simp only [List.length_cons, List.length_nil]; omega)]
  have hl' : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases hl' with rfl | rfl | rfl | rfl <;> rfl

private theorem chunkRadices_s1c :
    chunkRadices[4]'(by rw [chunkRadices_len]; omega) = 141 ^ 4 := by
  simp only [chunkRadices, List.append_assoc]; rfl

private theorem chunkDigits_s1c (p : ParsedSig) :
    (chunkDigits p)[4]'(by rw [chunkDigits_len]; omega) =
      FracCodec.encode (List.replicate 4 141) (List.ofFn fun j : Fin 4 => smallDigitAt p (4 + j.val)) := by
  simp only [chunkDigits, List.append_assoc]; rfl

private theorem chunkRadices_s1r :
    chunkRadices[5]'(by rw [chunkRadices_len]; omega) = 141 := by
  simp only [chunkRadices, List.append_assoc]; rfl

private theorem chunkDigits_s1r (p : ParsedSig) :
    (chunkDigits p)[5]'(by rw [chunkDigits_len]; omega) = smallDigitAt p 8 := by
  simp only [chunkDigits, List.append_assoc]; rfl

private theorem chunkRadices_fc {c : Nat} (hc : c < 34) :
    chunkRadices[6 + c]'(by rw [chunkRadices_len]; omega) = 67 ^ 5 := by
  simp only [chunkRadices, List.append_assoc]
  rw [List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
  rw [List.getElem_append_left (by simp only [List.length_replicate, List.length_cons, List.length_nil]; omega)]
  rw [List.getElem_replicate]

private theorem chunkDigits_fc (p : ParsedSig) {c : Nat} (hc : c < 34) :
    (chunkDigits p)[6 + c]'(by rw [chunkDigits_len]; omega) =
      FracCodec.encode (List.replicate 5 67)
        (List.ofFn fun j : Fin 5 => smallDigitAt p (9 + 5 * c + j.val)) := by
  simp only [chunkDigits, List.append_assoc]
  rw [List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
  simp only [List.length_cons, List.length_nil]
  rw [List.getElem_append_left (by rw [List.length_ofFn]; omega)]
  rw [List.getElem_ofFn]; dsimp only
  simp only [show 6 + c - (0 + 1 + 1 + 1 + 1 + 1 + 1) = c by omega]

private theorem chunkRadices_frem179 :
    chunkRadices[40]'(by rw [chunkRadices_len]; omega) = 67 := by
  simp only [chunkRadices, List.append_assoc]
  rw [List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
  rfl

private theorem chunkDigits_frem179 (p : ParsedSig) :
    (chunkDigits p)[40]'(by rw [chunkDigits_len]; omega) = smallDigitAt p 179 := by
  simp only [chunkDigits, List.append_assoc]
  rw [List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
  rfl

private theorem chunkRadices_frem180 :
    chunkRadices[41]'(by rw [chunkRadices_len]; omega) = 67 := by
  simp only [chunkRadices, List.append_assoc]
  rw [List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
  rfl

private theorem chunkDigits_frem180 (p : ParsedSig) :
    (chunkDigits p)[41]'(by rw [chunkDigits_len]; omega) = smallDigitAt p 180 := by
  simp only [chunkDigits, List.append_assoc]
  rw [List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
  rfl

private theorem extract_step1_digit {p : ParsedSig} (hp : Encodable p) {i : Nat} (hi : i < 5) :
    ((nodeLo1 (p.step1 ⟨i, hi⟩) >>> 57) |||
      (BitVec.ofNat 64 (nodeHiBit (p.step1 ⟨i, hi⟩)) <<< 7)) =
      BitVec.ofNat 64 (smallDigitAt p (4 + i)) := by
  have hlt : (p.step1 ⟨i, hi⟩).toNat < 141 * 2 ^ 121 := by
    have := hp.2.1 ⟨i, hi⟩; unfold InStep1 M_STEP1 STEP1_HI STEP1_LO_BITS at this; exact this
  rw [nodeHi_extract_regs _ (by decide) (by decide) rfl rfl hlt (by decide)]
  unfold smallDigitAt D_LAYERS; rw [dif_neg (by omega), dif_pos (by omega)]
  simp only [show 4 + i - 4 = i by omega]

private theorem extract_chain_digit {p : ParsedSig} (hp : Encodable p) {idx : Nat}
    (hlo : 5 ≤ idx) (hhi : idx < 137) :
    ((nodeLo1 (p.chains ⟨idx - 5, by unfold CHAIN_SLOTS; omega⟩) >>> 58) |||
      (BitVec.ofNat 64 (nodeHiBit (p.chains ⟨idx - 5, by unfold CHAIN_SLOTS; omega⟩)) <<< 6)) =
      BitVec.ofNat 64 (smallDigitAt p (4 + idx)) := by
  have hlt : (p.chains ⟨idx - 5, by unfold CHAIN_SLOTS; omega⟩).toNat < 67 * 2 ^ 122 := by
    have := hp.2.2.1 ⟨idx - 5, by unfold CHAIN_SLOTS; omega⟩
    unfold InChain M_CHAIN FRAC_HI CHAIN_LO_BITS at this
    rw [show 134 * 2 ^ 121 = 67 * 2 ^ 122 by norm_num] at this; exact this
  rw [nodeHi_extract_regs _ (by decide) (by decide) rfl rfl hlt (by decide)]
  unfold smallDigitAt D_LAYERS
  rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
  simp only [show 4 + idx - 9 = idx - 5 by omega]

private theorem extract_merkle_digit {p : ParsedSig} (hp : Encodable p) {idx : Nat}
    (hlo : 137 ≤ idx) (hhi : idx < 177) :
    ((nodeLo1 (p.merkle ⟨idx - 137, by unfold MERKLE_SLOTS; omega⟩) >>> 57) |||
      (BitVec.ofNat 64 (nodeHiBit (p.merkle ⟨idx - 137, by unfold MERKLE_SLOTS; omega⟩)) <<< 7)) =
      BitVec.ofNat 64 (smallDigitAt p (4 + idx)) := by
  have hlt : (p.merkle ⟨idx - 137, by unfold MERKLE_SLOTS; omega⟩).toNat < 67 * 2 ^ 121 := by
    have := hp.2.2.2 ⟨idx - 137, by unfold MERKLE_SLOTS; omega⟩
    unfold InMerkle M_MERKLE FRAC_HI MERKLE_LO_BITS at this
    rw [show 134 * 2 ^ 120 = 67 * 2 ^ 121 by norm_num] at this; exact this
  rw [nodeHi_extract_regs _ (by decide) (by decide) rfl rfl hlt (by decide)]
  unfold smallDigitAt D_LAYERS
  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
  simp only [show 4 + idx - 141 = idx - 137 by omega]

private theorem smallDigitAt_lt {p : ParsedSig} (hp : Encodable p) {d : Nat} (hd : d < 181) :
    smallDigitAt p d < (if d < 4 then htMaxCtr d else if d < 9 then 141 else 67) := by
  unfold smallDigitAt D_LAYERS
  by_cases h4 : d < 4
  · rw [dif_pos h4, if_pos h4]; exact hp.1 ⟨d, h4⟩
  · rw [dif_neg h4, if_neg h4]
    by_cases h9 : d < 9
    · rw [dif_pos h9, if_pos h9]; exact hi_lt_of_inStep1 (hp.2.1 _)
    · rw [dif_neg h9, if_neg h9]
      by_cases h141 : d < 141
      · rw [dif_pos h141]; exact hi_lt_of_inChain (hp.2.2.1 _)
      · rw [dif_neg h141, dif_pos hd]; exact hi_lt_of_inMerkle (hp.2.2.2 _)

private theorem ps_zlimbs_loop {image : Image} {base : Word}
    (hcode : CodeAt image base packSigCode) :
    ∀ (rem i : Nat) (_hsum : i + (rem + 1) = 37) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 12) →
      s.getReg .x5 = limbA i →
      s.getReg .x6 = limbA 37 →
      (∀ k < i, (s.getWord32 (limbA k)).toNat = 0) →
      ∃ t : MachineState, Steps image s (3 * (rem + 1)) (3 * (rem + 1)) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 15) ∧
        LimbsAt t (List.replicate N_LIMBS 0) ∧
        RegsPreserved psBodyClob s t ∧
        (∀ wa : Word, (wa.toNat < 0x1600 ∨ 0x1700 ≤ wa.toNat) → t.getMem wa = s.getMem wa) := by
  intro rem
  induction rem with
  | zero =>
    intro i hsum s hpc hx5 hx6 hprev
    have hi : i = 36 := by omega
    subst hi
    have hsw_f : fetch image s = some (.base (.SW .x5 .x0 0#12)) := by
      rw [CodeAt.fetch_at hcode 12 0x0002a023#32 rfl s hpc, decode_sw_zero_t0]
    have hsw_v : accessValid (s.getReg .x5 + signExtend12 0#12) 4 = true := by
      rw [hx5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      exact limbA_valid (by decide)
    have hst0 := Steps.of_sw hsw_f hsw_v
    set s1 := (s.setWord32 (s.getReg .x5 + signExtend12 0#12) ((s.getReg .x0).truncate 32)).setPC (s.pc + 4#64) with hs1
    have hs1_addr : s.getReg .x5 + signExtend12 0#12 = limbA 36 := by
      rw [hx5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    have hs1_val : (s.getReg .x0).truncate 32 = 0#32 := rfl
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 13) := by
      simp only [hs1, hpc, BitVec.add_assoc]; rfl
    have hs1_5 : s1.getReg .x5 = limbA 36 := by
      simp only [hs1, MachineState.getReg_setPC, getReg_setWord32, hx5]
    have hs1_6 : s1.getReg .x6 = limbA 37 := by
      simp only [hs1, MachineState.getReg_setPC, getReg_setWord32, hx6]
    have hregs0 : RegsPreserved psBodyClob s s1 := fun r _ => by
      simp only [hs1, MachineState.getReg_setPC]; rfl
    have hmem0 : ∀ wa : Word, (wa.toNat < 0x1600 ∨ 0x1700 ≤ wa.toNat) → s1.getMem wa = s.getMem wa := fun wa hwa => by
      simp only [hs1, MachineState.getMem_setPC, hs1_addr]
      exact getMem_setWord32_ne s _ _ wa (limbA_frame (by decide) wa hwa)
    have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 13)) psBlkZStep := ps_sub hcode 13 2 (by decide)
    have hst1 : Steps image s1 2 2 _ := Steps.of_eq (symRun_reloc psSymZStep psIndepZStep hsub s1 hs1pc trivial) rfl rfl
    set t := psSymZStep.res.st.toState s1 (psSymZStep.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 13) - 0x1000#64)) with ht
    have htpc : t.pc = base + BitVec.ofNat 64 (4 * 15) := by
      simp only [ht, SymState.toState_pc, psSymZStep.res, E.eval, BinOp.eval, CmpOp.eval, hs1_5, hs1_6]
      have hult : BitVec.ult (limbA 36 + 4#64) (limbA 37) = false := by
        unfold BitVec.ult; rw [BitVec.toNat_add, limbA_toNat (by decide), limbA_toNat (by decide)]; decide
      rw [hult]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 13)) (BitVec.ofNat 64 (4 * 2))
    have hregs1 : RegsPreserved psBodyClob s1 t := SymState.regsPreserved psPresZStep s1 _
    have hmem1 : ∀ a, t.getMem a = s1.getMem a := SymState.memEq_of_nil psMemZStep s1 _
    have hlimbs : LimbsAt t (List.replicate N_LIMBS 0) := by
      intro k hk
      unfold N_LIMBS SMALL_LIMBS at hk ⊢
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos hk]
      have hm1 : t.getWord32 (limbA k) = s1.getWord32 (limbA k) := by
        unfold MachineState.getWord32; simp only [hmem1]
      have hm0 : s1.getWord32 (limbA k) = (s.setWord32 (limbA 36) 0#32).getWord32 (limbA k) := by
        unfold MachineState.getWord32; simp only [hs1, MachineState.getMem_setPC, hs1_addr, hs1_val]
      rw [hm1, hm0]
      by_cases hk36 : k = 36
      · subst hk36; rw [getWord32_setWord32_eq]; rfl
      · rw [getWord32_setWord32_ne s _ _ _ (limbA_align (i := 36) (by decide)) (limbA_align (i := k) (by omega))
          (limbA_ne (i := k) (j := 36) (by omega) (by decide) hk36)]
        exact hprev k (by omega)
    exact ⟨t, Steps.of_eq (hst0.trans hst1) (by omega) (by omega), htpc, hlimbs,
      hregs0.trans hregs1 (fun _ h => h) (fun _ h => h),
      fun a ha => by rw [hmem1 a, hmem0 a ha]⟩
  | succ rem ih =>
    intro i hsum s hpc hx5 hx6 hprev
    have hi36 : i < 36 := by omega
    have hsw_f : fetch image s = some (.base (.SW .x5 .x0 0#12)) := by
      rw [CodeAt.fetch_at hcode 12 0x0002a023#32 rfl s hpc, decode_sw_zero_t0]
    have hsw_v : accessValid (s.getReg .x5 + signExtend12 0#12) 4 = true := by
      rw [hx5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      exact limbA_valid (by omega)
    have hst0 := Steps.of_sw hsw_f hsw_v
    set s1 := (s.setWord32 (s.getReg .x5 + signExtend12 0#12) ((s.getReg .x0).truncate 32)).setPC (s.pc + 4#64) with hs1
    have hs1_addr : s.getReg .x5 + signExtend12 0#12 = limbA i := by
      rw [hx5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    have hs1_val : (s.getReg .x0).truncate 32 = 0#32 := rfl
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 13) := by
      simp only [hs1, hpc, BitVec.add_assoc]; rfl
    have hs1_5 : s1.getReg .x5 = limbA i := by
      simp only [hs1, MachineState.getReg_setPC, getReg_setWord32, hx5]
    have hs1_6 : s1.getReg .x6 = limbA 37 := by
      simp only [hs1, MachineState.getReg_setPC, getReg_setWord32, hx6]
    have hregs0 : RegsPreserved psBodyClob s s1 := fun r _ => by
      simp only [hs1, MachineState.getReg_setPC]; rfl
    have hmem0 : ∀ wa : Word, (wa.toNat < 0x1600 ∨ 0x1700 ≤ wa.toNat) → s1.getMem wa = s.getMem wa := fun wa hwa => by
      simp only [hs1, MachineState.getMem_setPC, hs1_addr]
      exact getMem_setWord32_ne s _ _ wa (limbA_frame (by omega) wa hwa)
    have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 13)) psBlkZStep := ps_sub hcode 13 2 (by decide)
    have hst1 : Steps image s1 2 2 _ := Steps.of_eq (symRun_reloc psSymZStep psIndepZStep hsub s1 hs1pc trivial) rfl rfl
    set s2 := psSymZStep.res.st.toState s1 (psSymZStep.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 13) - 0x1000#64)) with hs2
    have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 12) := by
      simp only [hs2, SymState.toState_pc, psSymZStep.res, E.eval, BinOp.eval, CmpOp.eval, hs1_5, hs1_6]
      have hult : BitVec.ult (limbA i + 4#64) (limbA 37) = true := by
        unfold BitVec.ult; rw [BitVec.toNat_add, limbA_toNat (by omega), limbA_toNat (by decide)]
        simp; omega
      rw [hult]; simp only [↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 13)) 0xfffffffffffffffc#64
    have hs2_5 : s2.getReg .x5 = limbA (i + 1) := by
      simp only [hs2, SymState.toState_getReg, psSymZStep.res, RegFile.get, E.eval, BinOp.eval, hs1_5]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, limbA_toNat (by omega), limbA_toNat (by omega), BitVec.toNat_ofNat]; omega
    have hs2_6 : s2.getReg .x6 = limbA 37 := by
      simp only [hs2, SymState.toState_getReg, psSymZStep.res, RegFile.get, E.eval, hs1_6]
    have hregs1 : RegsPreserved psBodyClob s1 s2 := SymState.regsPreserved psPresZStep s1 _
    have hmem1 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil psMemZStep s1 _
    have hs2_prev : ∀ k < i + 1, (s2.getWord32 (limbA k)).toNat = 0 := by
      intro k hk
      have hm1 : s2.getWord32 (limbA k) = s1.getWord32 (limbA k) := by
        unfold MachineState.getWord32; simp only [hmem1]
      have hm0 : s1.getWord32 (limbA k) = (s.setWord32 (limbA i) 0#32).getWord32 (limbA k) := by
        unfold MachineState.getWord32; simp only [hs1, MachineState.getMem_setPC, hs1_addr, hs1_val]
      rw [hm1, hm0]
      by_cases hki : k = i
      · subst hki; rw [getWord32_setWord32_eq]; rfl
      · rw [getWord32_setWord32_ne s _ _ _ (limbA_align (i := i) (by omega)) (limbA_align (i := k) (by omega))
          (limbA_ne (i := k) (j := i) (by omega) (by omega) hki)]
        exact hprev k (by omega)
    obtain ⟨t, htail, htpc, hlimbs, hregsTail, hmemTail⟩ :=
      ih (i + 1) (by omega) s2 hs2pc hs2_5 hs2_6 hs2_prev
    exact ⟨t, Steps.of_eq ((hst0.trans hst1).trans htail) (by omega) (by omega), htpc, hlimbs,
      (hregs0.trans hregs1 (fun _ h => h) (fun _ h => h)).trans hregsTail (fun _ h => h) (fun _ h => h),
      fun a ha => by rw [hmemTail a ha, hmem1 a, hmem0 a ha]⟩

private theorem ps_frem {image : Image} {base : Word}
    (hcode : CodeAt image base packSigCode)
    (hma : CodeAt image (base - 0x84#64) mulAddLimbsCode)
    (p : ParsedSig) (hp : Encodable p) (ls0 : List Nat)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 15))
    (hnarr : NarrSigAt s p) (hlen0 : ls0.length = N_LIMBS) (hok0 : FracCodec.LimbsOK ls0)
    (hlimbs0 : LimbsAt s ls0) (hof0 : FracCodec.ofLimbs ls0 = 0) :
    ∃ t : MachineState, ∃ ls, Steps image s 554 776 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 29) ∧
      ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt t ls ∧
      FracCodec.ofLimbs ls =
        FracCodec.encode (chunkRadices.drop 40) ((chunkDigits p).drop 40) ∧
      RegsPreserved psBodyClob s t ∧
      (∀ wa : Word, (wa.toNat < 0x1600 ∨ 0x1700 ≤ wa.toNat) → t.getMem wa = s.getMem wa) := by
  have hsubI : CodeAt image (base + BitVec.ofNat 64 (4 * 15)) psBlkFRInit := ps_sub hcode 15 2 (by decide)
  have hstI : Steps image _ 2 2 _ := Steps.of_eq (symRun_reloc psSymFRInit psIndepFRInit hsubI s hpc trivial) rfl rfl
  set s1 := psSymFRInit.res.st.toState s (psSymFRInit.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 15) - 0x1000#64)) with hs1
  have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 17) := by
    simp only [hs1, SymState.toState_pc, psSymFRInit.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 15)) (BitVec.ofNat 64 (4 * 2))
  have hs1_8 : s1.getReg .x8 = BitVec.ofNat 64 176 := by
    simp only [hs1, SymState.toState_getReg, psSymFRInit.res, RegFile.get, E.eval]
  have hs1_9 : s1.getReg .x9 = BitVec.ofNat 64 175 := by
    simp only [hs1, SymState.toState_getReg, psSymFRInit.res, RegFile.get, E.eval]
  have hregsI : RegsPreserved psBodyClob s s1 := SymState.regsPreserved psPresFRInit s _
  have hmemI : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemFRInit s _
  have hs1_narr : NarrSigAt s1 p := memEq_narrSigAt (fun _ _ => hmemI _) hnarr
  have hs1_limbs : LimbsAt s1 ls0 := fun i hi => by
    have := hlimbs0 i hi; unfold MachineState.getWord32; simp only [hmemI]; exact this
  -- Iteration 1: idx = 176 (merkle 39, digit 180, chunkIdx 41)
  have h5 : (5#64 : Word).toNat % 64 = 5 := rfl
  have hsubP0 : CodeAt image (base + BitVec.ofNat 64 (4 * 17)) psBlkFRPre := ps_sub hcode 17 9 (by decide)
  have hoblP0 : psSymFRPre.res.obligs s1 := by
    simp only [Result.obligs, psSymFRPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hs1_8, h5, narr8_addr_eq (by decide : 176 ≤ 177), narr16_addr_eq (by decide : 176 ≤ 177)]
    repeat' apply And.intro
    all_goals exact narrAddr_valid (by decide) (by decide) (by decide)
  have hstP0 : Steps image _ 9 9 _ := Steps.of_eq (symRun_reloc psSymFRPre psIndepFRPre hsubP0 s1 hs1pc hoblP0) rfl rfl
  set s2 := psSymFRPre.res.st.toState s1 (psSymFRPre.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 17) - 0x1000#64)) with hs2
  have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 26) := by
    simp only [hs2, SymState.toState_pc, psSymFRPre.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 17)) (BitVec.ofNat 64 (4 * 9))
  have hs2_8 : s2.getReg .x8 = BitVec.ofNat 64 176 := by
    simp only [hs2, SymState.toState_getReg, psSymFRPre.res, RegFile.get, E.eval, hs1_8]
  have hs2_9 : s2.getReg .x9 = BitVec.ofNat 64 175 := by
    simp only [hs2, SymState.toState_getReg, psSymFRPre.res, RegFile.get, E.eval, hs1_9]
  have hs2_10 : s2.getReg .x10 = BitVec.ofNat 64 67 := by
    simp only [hs2, SymState.toState_getReg, psSymFRPre.res, RegFile.get, E.eval]
  have hm176 := hs1_narr.2.2.1 ⟨39, by decide⟩
  simp only [STEP1_SLOTS, CHAIN_SLOTS] at hm176
  have hs2_11 : s2.getReg .x11 = BitVec.ofNat 64 (smallDigitAt p 180) := by
    simp only [hs2, SymState.toState_getReg, psSymFRPre.res, RegFile.get, E.eval, BinOp.eval,
      hs1_8, h5, narr8_addr_eq (by decide : 176 ≤ 177), narr16_addr_eq (by decide : 176 ≤ 177),
      hm176.2.1, hm176.2.2, show (57#64 : Word).toNat % 64 = 57 from rfl,
      show (7#64 : Word).toNat % 64 = 7 from rfl]
    exact extract_merkle_digit hp (by decide : 137 ≤ 176) (by decide : 176 < 177)
  have hregsP0 : RegsPreserved psBodyClob s1 s2 := SymState.regsPreserved psPresFRPre s1 _
  have hmemP0 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil psMemFRPre s1 _
  have hs2_limbs : LimbsAt s2 ls0 := fun i hi => by
    have := hs1_limbs i hi; unfold MachineState.getWord32; simp only [hmemP0]; exact this
  have hof0_drop : FracCodec.ofLimbs ls0 =
      FracCodec.encode (chunkRadices.drop 42) ((chunkDigits p).drop 42) := by
    rw [List.drop_of_length_le (by rw [chunkRadices_len]),
      List.drop_of_length_le (by rw [chunkDigits_len])]
    exact hof0
  have hm41 := mulAdd_chunk_step hp 41 (by decide) hlen0 hof0_drop
  simp only [chunkRadices_frem180, chunkDigits_frem180] at hm41
  obtain ⟨_, hd41_lt32, hcarry1, hof1⟩ := hm41
  obtain ⟨t1, hma1, ht1pc, ht1_limbs, _, hregsM1, hmemM1⟩ :=
    ps_call_mulAddLimbs hcode hma 26 (by decide) 0xf15ff0ef#32 (BitVec.ofNat 21 0x1fff14)
      rfl decode_jal_26 (by decide) s2 hs2pc 67 (smallDigitAt p 180) (by decide) hd41_lt32 ls0 hlen0 hok0
      hs2_limbs hs2_10 hs2_11
  have hok1 := (FracCodec.mulAddLimbs32_ok (by decide : 67 ≤ 2 ^ 32) hok0 hd41_lt32).1
  have hlen1 : (FracCodec.mulAddLimbs32 67 ls0 (smallDigitAt p 180)).1.length = N_LIMBS := by simp [hlen0]
  have ht1_8 : t1.getReg .x8 = BitVec.ofNat 64 176 := by rw [hregsM1 .x8 (by decide), hs2_8]
  have ht1_9 : t1.getReg .x9 = BitVec.ofNat 64 175 := by rw [hregsM1 .x9 (by decide), hs2_9]
  have hsubN0 : CodeAt image (base + BitVec.ofNat 64 (4 * 27)) psBlkFRNext := ps_sub hcode 27 2 (by decide)
  have hstN0 : Steps image _ 2 2 _ := Steps.of_eq (symRun_reloc psSymFRNext psIndepFRNext hsubN0 t1 ht1pc trivial) rfl rfl
  set s3 := psSymFRNext.res.st.toState t1 (psSymFRNext.res.pc.eval t1 + (base + BitVec.ofNat 64 (4 * 27) - 0x1000#64)) with hs3
  have hs3pc : s3.pc = base + BitVec.ofNat 64 (4 * 17) := by
    have hm : (176#64 : Word) + 0xffffffffffffffff#64 = 175#64 := rfl
    have hs : BitVec.slt 175#64 175#64 = false := rfl
    simp only [hs3, SymState.toState_pc, psSymFRNext.res, E.eval, BinOp.eval, CmpOp.eval, ht1_8, ht1_9, hm, hs]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 27)) 0xffffffffffffffd8#64
  have hs3_8 : s3.getReg .x8 = BitVec.ofNat 64 175 := by
    simp only [hs3, SymState.toState_getReg, psSymFRNext.res, RegFile.get, E.eval, BinOp.eval, ht1_8]; rfl
  have hs3_9 : s3.getReg .x9 = BitVec.ofNat 64 175 := by
    simp only [hs3, SymState.toState_getReg, psSymFRNext.res, RegFile.get, E.eval, ht1_9]
  have hregsN0 : RegsPreserved psBodyClob t1 s3 := SymState.regsPreserved psPresFRNext t1 _
  have hmemN0 : ∀ a, s3.getMem a = t1.getMem a := SymState.memEq_of_nil psMemFRNext t1 _
  have hs3_limbs : LimbsAt s3 _ := fun i hi => by
    have := ht1_limbs i hi; unfold MachineState.getWord32; simp only [hmemN0]; exact this
  have hs3_narr : NarrSigAt s3 p :=
    memEq_narrSigAt (memEq_of_limbs (fun wa hwa => by rw [hmemN0, hmemM1 wa hwa, hmemP0])) hs1_narr
  -- Iteration 2: idx = 175 (merkle 38, digit 179, chunkIdx 40)
  have hoblP1 : psSymFRPre.res.obligs s3 := by
    simp only [Result.obligs, psSymFRPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hs3_8, h5, narr8_addr_eq (by decide : 175 ≤ 177), narr16_addr_eq (by decide : 175 ≤ 177)]
    repeat' apply And.intro
    all_goals exact narrAddr_valid (by decide) (by decide) (by decide)
  have hstP1 : Steps image _ 9 9 _ := Steps.of_eq (symRun_reloc psSymFRPre psIndepFRPre hsubP0 s3 hs3pc hoblP1) rfl rfl
  set s4 := psSymFRPre.res.st.toState s3 (psSymFRPre.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 17) - 0x1000#64)) with hs4
  have hs4pc : s4.pc = base + BitVec.ofNat 64 (4 * 26) := by
    simp only [hs4, SymState.toState_pc, psSymFRPre.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 17)) (BitVec.ofNat 64 (4 * 9))
  have hs4_8 : s4.getReg .x8 = BitVec.ofNat 64 175 := by
    simp only [hs4, SymState.toState_getReg, psSymFRPre.res, RegFile.get, E.eval, hs3_8]
  have hs4_9 : s4.getReg .x9 = BitVec.ofNat 64 175 := by
    simp only [hs4, SymState.toState_getReg, psSymFRPre.res, RegFile.get, E.eval, hs3_9]
  have hs4_10 : s4.getReg .x10 = BitVec.ofNat 64 67 := by
    simp only [hs4, SymState.toState_getReg, psSymFRPre.res, RegFile.get, E.eval]
  have hm175 := hs3_narr.2.2.1 ⟨38, by decide⟩
  simp only [STEP1_SLOTS, CHAIN_SLOTS] at hm175
  have hs4_11 : s4.getReg .x11 = BitVec.ofNat 64 (smallDigitAt p 179) := by
    simp only [hs4, SymState.toState_getReg, psSymFRPre.res, RegFile.get, E.eval, BinOp.eval,
      hs3_8, h5, narr8_addr_eq (by decide : 175 ≤ 177), narr16_addr_eq (by decide : 175 ≤ 177),
      hm175.2.1, hm175.2.2, show (57#64 : Word).toNat % 64 = 57 from rfl,
      show (7#64 : Word).toNat % 64 = 7 from rfl]
    exact extract_merkle_digit hp (by decide : 137 ≤ 175) (by decide : 175 < 177)
  have hregsP1 : RegsPreserved psBodyClob s3 s4 := SymState.regsPreserved psPresFRPre s3 _
  have hmemP1 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil psMemFRPre s3 _
  have hs4_limbs : LimbsAt s4 _ := fun i hi => by
    have := hs3_limbs i hi; unfold MachineState.getWord32; simp only [hmemP1]; exact this
  have hm40 := mulAdd_chunk_step hp 40 (by decide) hlen1 hof1
  simp only [chunkRadices_frem179, chunkDigits_frem179] at hm40
  obtain ⟨_, hd40_lt32, hcarry2, hof2⟩ := hm40
  obtain ⟨t2, hma2, ht2pc, ht2_limbs, _, hregsM2, hmemM2⟩ :=
    ps_call_mulAddLimbs hcode hma 26 (by decide) 0xf15ff0ef#32 (BitVec.ofNat 21 0x1fff14)
      rfl decode_jal_26 (by decide) s4 hs4pc 67 (smallDigitAt p 179) (by decide) hd40_lt32 _ hlen1 hok1
      hs4_limbs hs4_10 hs4_11
  have hok2 := (FracCodec.mulAddLimbs32_ok (by decide : 67 ≤ 2 ^ 32) hok1 hd40_lt32).1
  have hlen2 : (FracCodec.mulAddLimbs32 67 (FracCodec.mulAddLimbs32 67 ls0 (smallDigitAt p 180)).1
      (smallDigitAt p 179)).1.length = N_LIMBS := by simp [hlen1]
  have ht2_8 : t2.getReg .x8 = BitVec.ofNat 64 175 := by rw [hregsM2 .x8 (by decide), hs4_8]
  have ht2_9 : t2.getReg .x9 = BitVec.ofNat 64 175 := by rw [hregsM2 .x9 (by decide), hs4_9]
  have hstN1 : Steps image _ 2 2 _ := Steps.of_eq (symRun_reloc psSymFRNext psIndepFRNext hsubN0 t2 ht2pc trivial) rfl rfl
  set t := psSymFRNext.res.st.toState t2 (psSymFRNext.res.pc.eval t2 + (base + BitVec.ofNat 64 (4 * 27) - 0x1000#64)) with ht
  have htpc : t.pc = base + BitVec.ofNat 64 (4 * 29) := by
    have hm : (175#64 : Word) + 0xffffffffffffffff#64 = 174#64 := rfl
    have hs : BitVec.slt 174#64 175#64 = true := rfl
    simp only [ht, SymState.toState_pc, psSymFRNext.res, E.eval, BinOp.eval, CmpOp.eval, ht2_8, ht2_9, hm, hs]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 27)) (BitVec.ofNat 64 (4 * 2))
  have hregsN1 : RegsPreserved psBodyClob t2 t := SymState.regsPreserved psPresFRNext t2 _
  have hmemN1 : ∀ a, t.getMem a = t2.getMem a := SymState.memEq_of_nil psMemFRNext t2 _
  have ht_limbs : LimbsAt t _ := fun i hi => by
    have := ht2_limbs i hi; unfold MachineState.getWord32; simp only [hmemN1]; exact this
  have hregsAll : RegsPreserved psBodyClob s t :=
    ((((((hregsI.trans hregsP0 (fun _ h => h) (fun _ h => h)).trans hregsM1 (fun _ h => h) ma_sub_body).trans
      hregsN0 (fun _ h => h) (fun _ h => h)).trans hregsP1 (fun _ h => h) (fun _ h => h)).trans
      hregsM2 (fun _ h => h) ma_sub_body).trans hregsN1 (fun _ h => h) (fun _ h => h))
  exact ⟨t, _, Steps.of_eq (((((hstI.trans hstP0).trans hma1).trans hstN0).trans hstP1).trans hma2 |>.trans hstN1) (by omega) (by omega),
    htpc, hlen2, hok2, ht_limbs, hof2, hregsAll,
    fun wa hwa => by rw [hmemN1 wa, hmemM2 wa hwa, hmemP1 wa, hmemN0 wa, hmemM1 wa hwa, hmemP0 wa, hmemI wa]⟩

private theorem ps_fin_loop {image : Image} {base : Word}
    (hcode : CodeAt image base packSigCode)
    (p : ParsedSig) (hp : Encodable p) :
    ∀ (rem j : Nat) (_hsum : j = rem) (_hj4 : j ≤ 4) (c : Nat) (_hc : c < 34) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 32) →
      s.getReg .x8 = BitVec.ofNat 64 c →
      s.getReg .x9 = BitVec.ofNat 64
        (FracCodec.encode (List.replicate (4 - j) 67)
          (List.ofFn fun m : Fin (4 - j) => smallDigitAt p (9 + 5 * c + (j + 1 + m.val)))) →
      s.getReg .x18 = BitVec.ofNat 64 j →
      NarrSigAt s p →
      ∃ t : MachineState, ∃ k cy : Nat,
        k ≤ 20 * (rem + 1) ∧ cy ≤ 26 * (rem + 1) ∧ Steps image s k cy t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 60) ∧
        t.getReg .x8 = BitVec.ofNat 64 c ∧
        t.getReg .x9 = BitVec.ofNat 64
          (FracCodec.encode (List.replicate 5 67)
            (List.ofFn fun m : Fin 5 => smallDigitAt p (9 + 5 * c + m.val))) ∧
        RegsPreserved psBodyClob s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro rem
  induction rem with
  | zero =>
    intro j hsum _hj4 c hc s hpc hx8 hx9 hx18 hnarr
    subst hsum
    have hacc_lt : FracCodec.encode (List.replicate 4 67)
        (List.ofFn fun m : Fin 4 => smallDigitAt p (9 + 5 * c + (0 + 1 + m.val))) < 67 ^ 4 := by
      have hv : FracCodec.valid (List.replicate 4 67)
          (List.ofFn fun m : Fin 4 => smallDigitAt p (9 + 5 * c + (0 + 1 + m.val))) = true := by
        rw [valid_iff_getD]
        refine ⟨by simp, fun m hm => ?_⟩
        simp only [List.length_ofFn] at hm
        simp only [List.getD_eq_getElem?_getD, hm, List.getElem?_ofFn, ↓reduceDIte,
          Option.getD_some, List.getElem?_replicate]
        have := smallDigitAt_lt hp (by omega : 9 + 5 * c + (0 + 1 + m) < 181)
        simp only [show ¬ 9 + 5 * c + (0 + 1 + m) < 4 by omega, show ¬ 9 + 5 * c + (0 + 1 + m) < 9 by omega,
          ↓reduceIte] at this
        exact this
      have := FracCodec.encode_lt hv; rwa [List.prod_replicate] at this
    have hsubBr : CodeAt image (base + BitVec.ofNat 64 (4 * 32)) psBlkFinBr := ps_sub hcode 32 6 (by decide)
    have hstBr : Steps image _ 6 9 _ := Steps.of_eq (symRun_reloc psSymFinBr psIndepFinBr hsubBr s hpc trivial) rfl rfl
    set s1 := psSymFinBr.res.st.toState s (psSymFinBr.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 32) - 0x1000#64)) with hs1
    have hs1_8 : s1.getReg .x8 = BitVec.ofNat 64 c := by
      simp only [hs1, SymState.toState_getReg, psSymFinBr.res, RegFile.get, E.eval, hx8]
    have hs1_9 : s1.getReg .x9 = BitVec.ofNat 64
        (FracCodec.encode (List.replicate 4 67)
          (List.ofFn fun m : Fin 4 => smallDigitAt p (9 + 5 * c + (0 + 1 + m.val)))) := by
      simp only [hs1, SymState.toState_getReg, psSymFinBr.res, RegFile.get, E.eval, hx9]
    have hs1_18 : s1.getReg .x18 = BitVec.ofNat 64 0 := by
      simp only [hs1, SymState.toState_getReg, psSymFinBr.res, RegFile.get, E.eval, hx18]
    have hidx_eq : ((BitVec.ofNat 64 c * 5#64) + BitVec.ofNat 64 0) + 5#64 = BitVec.ofNat 64 (5 + 5 * c) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
    have hs1_19 : s1.getReg .x19 = BitVec.ofNat 64 (5 + 5 * c) := by
      simp only [hs1, SymState.toState_getReg, psSymFinBr.res, RegFile.get, E.eval, BinOp.eval, hx8, hx18, hidx_eq]
    have hregsBr : RegsPreserved psBodyClob s s1 := SymState.regsPreserved psPresFinBr s _
    have hmemBr : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemFinBr s _
    have hs1_narr : NarrSigAt s1 p := memEq_narrSigAt (fun _ _ => hmemBr _) hnarr
    have h5 : (5#64 : Word).toNat % 64 = 5 := rfl
    have ⟨s2, k2, cy2, hk2, hcy2, hst2, hs2pc, hs2_8, hs2_9, hs2_18, hs2_28, hregs2, hmem2⟩ :
        ∃ s2 : MachineState, ∃ k2 cy2, k2 ≤ 9 ∧ cy2 ≤ 9 ∧ Steps image s1 k2 cy2 s2 ∧
          s2.pc = base + BitVec.ofNat 64 (4 * 55) ∧
          s2.getReg .x8 = BitVec.ofNat 64 c ∧
          s2.getReg .x9 = BitVec.ofNat 64
            (FracCodec.encode (List.replicate 4 67)
              (List.ofFn fun m : Fin 4 => smallDigitAt p (9 + 5 * c + (0 + 1 + m.val)))) ∧
          s2.getReg .x18 = BitVec.ofNat 64 0 ∧
          s2.getReg .x28 = BitVec.ofNat 64 (smallDigitAt p (9 + 5 * c + 0)) ∧
          RegsPreserved psBodyClob s1 s2 ∧ (∀ a, s2.getMem a = s1.getMem a) := by
      by_cases hch : 5 + 5 * c < 137
      · have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 47) := by
          have h137 : (137#64 : Word) = BitVec.ofNat 64 137 := rfl
          have hult : BitVec.ult (BitVec.ofNat 64 (5 + 5 * c)) 137#64 = true := by
            rw [h137, bv_ult_ofNat (by omega) (by decide)]; exact decide_eq_true hch
          simp only [hs1, SymState.toState_pc, psSymFinBr.res, E.eval, BinOp.eval, CmpOp.eval, hx8, hx18, hidx_eq,
            hult]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 32)) (BitVec.ofNat 64 (4 * 15))
        have hsubCh : CodeAt image (base + BitVec.ofNat 64 (4 * 47)) psBlkFinCh := ps_sub hcode 47 8 (by decide)
        have hoblCh : psSymFinCh.res.obligs s1 := by
          simp only [Result.obligs, psSymFinCh.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
            hs1_19, h5, narr8_addr_eq (by omega : 5 + 5 * c ≤ 177), narr16_addr_eq (by omega : 5 + 5 * c ≤ 177)]
          repeat' apply And.intro
          all_goals exact narrAddr_valid (by omega) (by decide) (by decide)
        have hstCh : Steps image _ 8 8 _ := Steps.of_eq (symRun_reloc psSymFinCh psIndepFinCh hsubCh s1 hs1pc hoblCh) rfl rfl
        set s2 := psSymFinCh.res.st.toState s1 (psSymFinCh.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 47) - 0x1000#64)) with hs2
        have hnc := hs1_narr.2.1 ⟨5 + 5 * c - 5, by unfold CHAIN_SLOTS; omega⟩
        simp only [STEP1_SLOTS, show 5 + (5 + 5 * c - 5) = 5 + 5 * c by omega] at hnc
        have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 55) := by
          simp only [hs2, SymState.toState_pc, psSymFinCh.res, E.eval]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 47)) (BitVec.ofNat 64 (4 * 8))
        have hs2_28 : s2.getReg .x28 = BitVec.ofNat 64 (smallDigitAt p (9 + 5 * c + 0)) := by
          simp only [hs2, SymState.toState_getReg, psSymFinCh.res, RegFile.get, E.eval, BinOp.eval,
            hs1_19, h5, narr8_addr_eq (by omega : 5 + 5 * c ≤ 177), narr16_addr_eq (by omega : 5 + 5 * c ≤ 177),
            hnc.2.1, hnc.2.2,
            show (58#64 : Word).toNat % 64 = 58 from rfl, show (6#64 : Word).toNat % 64 = 6 from rfl]
          rw [extract_chain_digit hp (idx := 5 + 5 * c) (by omega) hch,
            show 4 + (5 + 5 * c) = 9 + 5 * c + 0 by omega]
        exact ⟨s2, 8, 8, by decide, by decide, hstCh, hs2pc,
          by simp only [hs2, SymState.toState_getReg, psSymFinCh.res, RegFile.get, E.eval, hs1_8],
          by simp only [hs2, SymState.toState_getReg, psSymFinCh.res, RegFile.get, E.eval, hs1_9],
          by simp only [hs2, SymState.toState_getReg, psSymFinCh.res, RegFile.get, E.eval, hs1_18],
          hs2_28, SymState.regsPreserved psPresFinCh s1 _, SymState.memEq_of_nil psMemFinCh s1 _⟩
      · have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 38) := by
          have h137 : (137#64 : Word) = BitVec.ofNat 64 137 := rfl
          have hult : BitVec.ult (BitVec.ofNat 64 (5 + 5 * c)) 137#64 = false := by
            rw [h137, bv_ult_ofNat (by omega) (by decide)]; exact decide_eq_false hch
          simp only [hs1, SymState.toState_pc, psSymFinBr.res, E.eval, BinOp.eval, CmpOp.eval, hx8, hx18, hidx_eq,
            hult]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 32)) (BitVec.ofNat 64 (4 * 6))
        have hsubMk : CodeAt image (base + BitVec.ofNat 64 (4 * 38)) psBlkFinMk := ps_sub hcode 38 9 (by decide)
        have hoblMk : psSymFinMk.res.obligs s1 := by
          simp only [Result.obligs, psSymFinMk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
            hs1_19, h5, narr8_addr_eq (by omega : 5 + 5 * c ≤ 177), narr16_addr_eq (by omega : 5 + 5 * c ≤ 177)]
          repeat' apply And.intro
          all_goals exact narrAddr_valid (by omega) (by decide) (by decide)
        have hstMk : Steps image _ 9 9 _ := Steps.of_eq (symRun_reloc psSymFinMk psIndepFinMk hsubMk s1 hs1pc hoblMk) rfl rfl
        set s2 := psSymFinMk.res.st.toState s1 (psSymFinMk.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 38) - 0x1000#64)) with hs2
        have hnm := hs1_narr.2.2.1 ⟨5 + 5 * c - 137, by unfold MERKLE_SLOTS; omega⟩
        simp only [STEP1_SLOTS, CHAIN_SLOTS, show 137 + (5 + 5 * c - 137) = 5 + 5 * c by omega] at hnm
        have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 55) := by
          simp only [hs2, SymState.toState_pc, psSymFinMk.res, E.eval]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 38)) (BitVec.ofNat 64 (4 * 17))
        have hs2_28 : s2.getReg .x28 = BitVec.ofNat 64 (smallDigitAt p (9 + 5 * c + 0)) := by
          simp only [hs2, SymState.toState_getReg, psSymFinMk.res, RegFile.get, E.eval, BinOp.eval,
            hs1_19, h5, narr8_addr_eq (by omega : 5 + 5 * c ≤ 177), narr16_addr_eq (by omega : 5 + 5 * c ≤ 177),
            hnm.2.1, hnm.2.2, show (57#64 : Word).toNat % 64 = 57 from rfl,
            show (7#64 : Word).toNat % 64 = 7 from rfl]
          rw [extract_merkle_digit hp (idx := 5 + 5 * c) (by omega) (by omega),
            show 4 + (5 + 5 * c) = 9 + 5 * c + 0 by omega]
        exact ⟨s2, 9, 9, by decide, by decide, hstMk, hs2pc,
          by simp only [hs2, SymState.toState_getReg, psSymFinMk.res, RegFile.get, E.eval, hs1_8],
          by simp only [hs2, SymState.toState_getReg, psSymFinMk.res, RegFile.get, E.eval, hs1_9],
          by simp only [hs2, SymState.toState_getReg, psSymFinMk.res, RegFile.get, E.eval, hs1_18],
          hs2_28, SymState.regsPreserved psPresFinMk s1 _, SymState.memEq_of_nil psMemFinMk s1 _⟩
    have hsubAcc : CodeAt image (base + BitVec.ofNat 64 (4 * 55)) psBlkFinAcc := ps_sub hcode 55 5 (by decide)
    have hstAcc : Steps image _ 5 8 _ := Steps.of_eq (symRun_reloc psSymFinAcc psIndepFinAcc hsubAcc s2 hs2pc trivial) rfl rfl
    set t := psSymFinAcc.res.st.toState s2 (psSymFinAcc.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 55) - 0x1000#64)) with ht
    have htpc : t.pc = base + BitVec.ofNat 64 (4 * 60) := by
      have hm : (0#64 : Word) + 0xffffffffffffffff#64 = 0xffffffffffffffff#64 := rfl
      simp only [ht, SymState.toState_pc, psSymFinAcc.res, E.eval, BinOp.eval, CmpOp.eval, hs2_18, hm, slt_neg1_zero_true]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 55)) (BitVec.ofNat 64 (4 * 5))
    have ht8 : t.getReg .x8 = BitVec.ofNat 64 c := by
      simp only [ht, SymState.toState_getReg, psSymFinAcc.res, RegFile.get, E.eval, hs2_8]
    have hd_lt : smallDigitAt p (9 + 5 * c + 0) < 67 := by
      have := smallDigitAt_lt hp (by omega : 9 + 5 * c + 0 < 181)
      simp only [show ¬ 9 + 5 * c + 0 < 4 by omega, show ¬ 9 + 5 * c + 0 < 9 by omega, ↓reduceIte] at this
      exact this
    have ht9 : t.getReg .x9 = BitVec.ofNat 64
        (FracCodec.encode (List.replicate 5 67)
          (List.ofFn fun m : Fin 5 => smallDigitAt p (9 + 5 * c + m.val))) := by
      simp only [ht, SymState.toState_getReg, psSymFinAcc.res, RegFile.get, E.eval, BinOp.eval, hs2_9, hs2_28]
      rw [show (67#64 : Word) = BitVec.ofNat 64 67 from rfl,
        bv_ofNat_mul_add_lt (by omega) (by decide) (by omega) (by omega)]
      simpa [Nat.add_assoc] using congrArg (BitVec.ofNat 64)
        (encode_replicate_step 67 4 (fun m => smallDigitAt p (9 + 5 * c + m)))
    have hregsAcc : RegsPreserved psBodyClob s2 t := SymState.regsPreserved psPresFinAcc s2 _
    have hmemAcc : ∀ a, t.getMem a = s2.getMem a := SymState.memEq_of_nil psMemFinAcc s2 _
    exact ⟨t, 6 + k2 + 5, 9 + cy2 + 8, by omega, by omega,
      Steps.of_eq ((hstBr.trans hst2).trans hstAcc) (by omega) (by omega), htpc, ht8, ht9,
      (hregsBr.trans hregs2 (fun _ h => h) (fun _ h => h)).trans hregsAcc (fun _ h => h) (fun _ h => h),
      fun a => by rw [hmemAcc a, hmem2 a, hmemBr a]⟩
  | succ rem ih =>
    intro j hsum hj4 c hc s hpc hx8 hx9 hx18 hnarr
    have hj1 : j = rem + 1 := hsum
    have hacc_lt : FracCodec.encode (List.replicate (4 - j) 67)
        (List.ofFn fun m : Fin (4 - j) => smallDigitAt p (9 + 5 * c + (j + 1 + m.val))) < 67 ^ (4 - j) := by
      have hv : FracCodec.valid (List.replicate (4 - j) 67)
          (List.ofFn fun m : Fin (4 - j) => smallDigitAt p (9 + 5 * c + (j + 1 + m.val))) = true := by
        rw [valid_iff_getD]
        refine ⟨by simp, fun m hm => ?_⟩
        simp only [List.length_ofFn] at hm
        simp only [List.getD_eq_getElem?_getD, hm, List.getElem?_ofFn, ↓reduceDIte,
          Option.getD_some, List.getElem?_replicate]
        have := smallDigitAt_lt hp (by omega : 9 + 5 * c + (j + 1 + m) < 181)
        simp only [show ¬ 9 + 5 * c + (j + 1 + m) < 4 by omega,
          show ¬ 9 + 5 * c + (j + 1 + m) < 9 by omega, ↓reduceIte] at this
        exact this
      have := FracCodec.encode_lt hv; rwa [List.prod_replicate] at this
    have h67_le : 67 ^ (4 - j) ≤ 67 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
    have hsubBr : CodeAt image (base + BitVec.ofNat 64 (4 * 32)) psBlkFinBr := ps_sub hcode 32 6 (by decide)
    have hstBr : Steps image _ 6 9 _ := Steps.of_eq (symRun_reloc psSymFinBr psIndepFinBr hsubBr s hpc trivial) rfl rfl
    set s1 := psSymFinBr.res.st.toState s (psSymFinBr.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 32) - 0x1000#64)) with hs1
    have hs1_8 : s1.getReg .x8 = BitVec.ofNat 64 c := by
      simp only [hs1, SymState.toState_getReg, psSymFinBr.res, RegFile.get, E.eval, hx8]
    have hs1_9 : s1.getReg .x9 = BitVec.ofNat 64
        (FracCodec.encode (List.replicate (4 - j) 67)
          (List.ofFn fun m : Fin (4 - j) => smallDigitAt p (9 + 5 * c + (j + 1 + m.val)))) := by
      simp only [hs1, SymState.toState_getReg, psSymFinBr.res, RegFile.get, E.eval, hx9]
    have hs1_18 : s1.getReg .x18 = BitVec.ofNat 64 j := by
      simp only [hs1, SymState.toState_getReg, psSymFinBr.res, RegFile.get, E.eval, hx18]
    have hidx_eq : ((BitVec.ofNat 64 c * 5#64) + BitVec.ofNat 64 j) + 5#64 = BitVec.ofNat 64 (5 + 5 * c + j) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
    have hs1_19 : s1.getReg .x19 = BitVec.ofNat 64 (5 + 5 * c + j) := by
      simp only [hs1, SymState.toState_getReg, psSymFinBr.res, RegFile.get, E.eval, BinOp.eval, hx8, hx18, hidx_eq]
    have hregsBr : RegsPreserved psBodyClob s s1 := SymState.regsPreserved psPresFinBr s _
    have hmemBr : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemFinBr s _
    have hs1_narr : NarrSigAt s1 p := memEq_narrSigAt (fun _ _ => hmemBr _) hnarr
    have h5 : (5#64 : Word).toNat % 64 = 5 := rfl
    have ⟨s2, k2, cy2, hk2, hcy2, hst2, hs2pc, hs2_8, hs2_9, hs2_18, hs2_28, hregs2, hmem2⟩ :
        ∃ s2 : MachineState, ∃ k2 cy2, k2 ≤ 9 ∧ cy2 ≤ 9 ∧ Steps image s1 k2 cy2 s2 ∧
          s2.pc = base + BitVec.ofNat 64 (4 * 55) ∧
          s2.getReg .x8 = BitVec.ofNat 64 c ∧
          s2.getReg .x9 = BitVec.ofNat 64
            (FracCodec.encode (List.replicate (4 - j) 67)
              (List.ofFn fun m : Fin (4 - j) => smallDigitAt p (9 + 5 * c + (j + 1 + m.val)))) ∧
          s2.getReg .x18 = BitVec.ofNat 64 j ∧
          s2.getReg .x28 = BitVec.ofNat 64 (smallDigitAt p (9 + 5 * c + j)) ∧
          RegsPreserved psBodyClob s1 s2 ∧ (∀ a, s2.getMem a = s1.getMem a) := by
      by_cases hch : 5 + 5 * c + j < 137
      · have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 47) := by
          have h137 : (137#64 : Word) = BitVec.ofNat 64 137 := rfl
          have hult : BitVec.ult (BitVec.ofNat 64 (5 + 5 * c + j)) 137#64 = true := by
            rw [h137, bv_ult_ofNat (by omega) (by decide)]; exact decide_eq_true hch
          simp only [hs1, SymState.toState_pc, psSymFinBr.res, E.eval, BinOp.eval, CmpOp.eval, hx8, hx18, hidx_eq,
            hult]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 32)) (BitVec.ofNat 64 (4 * 15))
        have hsubCh : CodeAt image (base + BitVec.ofNat 64 (4 * 47)) psBlkFinCh := ps_sub hcode 47 8 (by decide)
        have hoblCh : psSymFinCh.res.obligs s1 := by
          simp only [Result.obligs, psSymFinCh.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
            hs1_19, h5, narr8_addr_eq (by omega : 5 + 5 * c + j ≤ 177), narr16_addr_eq (by omega : 5 + 5 * c + j ≤ 177)]
          repeat' apply And.intro
          all_goals exact narrAddr_valid (by omega) (by decide) (by decide)
        have hstCh : Steps image _ 8 8 _ := Steps.of_eq (symRun_reloc psSymFinCh psIndepFinCh hsubCh s1 hs1pc hoblCh) rfl rfl
        set s2 := psSymFinCh.res.st.toState s1 (psSymFinCh.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 47) - 0x1000#64)) with hs2
        have hnc := hs1_narr.2.1 ⟨5 + 5 * c + j - 5, by unfold CHAIN_SLOTS; omega⟩
        simp only [STEP1_SLOTS, show 5 + (5 + 5 * c + j - 5) = 5 + 5 * c + j by omega] at hnc
        have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 55) := by
          simp only [hs2, SymState.toState_pc, psSymFinCh.res, E.eval]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 47)) (BitVec.ofNat 64 (4 * 8))
        have hs2_28 : s2.getReg .x28 = BitVec.ofNat 64 (smallDigitAt p (9 + 5 * c + j)) := by
          simp only [hs2, SymState.toState_getReg, psSymFinCh.res, RegFile.get, E.eval, BinOp.eval,
            hs1_19, h5, narr8_addr_eq (by omega : 5 + 5 * c + j ≤ 177), narr16_addr_eq (by omega : 5 + 5 * c + j ≤ 177),
            hnc.2.1, hnc.2.2,
            show (58#64 : Word).toNat % 64 = 58 from rfl, show (6#64 : Word).toNat % 64 = 6 from rfl]
          rw [extract_chain_digit hp (idx := 5 + 5 * c + j) (by omega) hch,
            show 4 + (5 + 5 * c + j) = 9 + 5 * c + j by omega]
        exact ⟨s2, 8, 8, by decide, by decide, hstCh, hs2pc,
          by simp only [hs2, SymState.toState_getReg, psSymFinCh.res, RegFile.get, E.eval, hs1_8],
          by simp only [hs2, SymState.toState_getReg, psSymFinCh.res, RegFile.get, E.eval, hs1_9],
          by simp only [hs2, SymState.toState_getReg, psSymFinCh.res, RegFile.get, E.eval, hs1_18],
          hs2_28, SymState.regsPreserved psPresFinCh s1 _, SymState.memEq_of_nil psMemFinCh s1 _⟩
      · have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 38) := by
          have h137 : (137#64 : Word) = BitVec.ofNat 64 137 := rfl
          have hult : BitVec.ult (BitVec.ofNat 64 (5 + 5 * c + j)) 137#64 = false := by
            rw [h137, bv_ult_ofNat (by omega) (by decide)]; exact decide_eq_false hch
          simp only [hs1, SymState.toState_pc, psSymFinBr.res, E.eval, BinOp.eval, CmpOp.eval, hx8, hx18, hidx_eq,
            hult]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 32)) (BitVec.ofNat 64 (4 * 6))
        have hsubMk : CodeAt image (base + BitVec.ofNat 64 (4 * 38)) psBlkFinMk := ps_sub hcode 38 9 (by decide)
        have hoblMk : psSymFinMk.res.obligs s1 := by
          simp only [Result.obligs, psSymFinMk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
            hs1_19, h5, narr8_addr_eq (by omega : 5 + 5 * c + j ≤ 177), narr16_addr_eq (by omega : 5 + 5 * c + j ≤ 177)]
          repeat' apply And.intro
          all_goals exact narrAddr_valid (by omega) (by decide) (by decide)
        have hstMk : Steps image _ 9 9 _ := Steps.of_eq (symRun_reloc psSymFinMk psIndepFinMk hsubMk s1 hs1pc hoblMk) rfl rfl
        set s2 := psSymFinMk.res.st.toState s1 (psSymFinMk.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 38) - 0x1000#64)) with hs2
        have hnm := hs1_narr.2.2.1 ⟨5 + 5 * c + j - 137, by unfold MERKLE_SLOTS; omega⟩
        simp only [STEP1_SLOTS, CHAIN_SLOTS, show 137 + (5 + 5 * c + j - 137) = 5 + 5 * c + j by omega] at hnm
        have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 55) := by
          simp only [hs2, SymState.toState_pc, psSymFinMk.res, E.eval]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 38)) (BitVec.ofNat 64 (4 * 17))
        have hs2_28 : s2.getReg .x28 = BitVec.ofNat 64 (smallDigitAt p (9 + 5 * c + j)) := by
          simp only [hs2, SymState.toState_getReg, psSymFinMk.res, RegFile.get, E.eval, BinOp.eval,
            hs1_19, h5, narr8_addr_eq (by omega : 5 + 5 * c + j ≤ 177), narr16_addr_eq (by omega : 5 + 5 * c + j ≤ 177),
            hnm.2.1, hnm.2.2, show (57#64 : Word).toNat % 64 = 57 from rfl,
            show (7#64 : Word).toNat % 64 = 7 from rfl]
          rw [extract_merkle_digit hp (idx := 5 + 5 * c + j) (by omega) (by omega),
            show 4 + (5 + 5 * c + j) = 9 + 5 * c + j by omega]
        exact ⟨s2, 9, 9, by decide, by decide, hstMk, hs2pc,
          by simp only [hs2, SymState.toState_getReg, psSymFinMk.res, RegFile.get, E.eval, hs1_8],
          by simp only [hs2, SymState.toState_getReg, psSymFinMk.res, RegFile.get, E.eval, hs1_9],
          by simp only [hs2, SymState.toState_getReg, psSymFinMk.res, RegFile.get, E.eval, hs1_18],
          hs2_28, SymState.regsPreserved psPresFinMk s1 _, SymState.memEq_of_nil psMemFinMk s1 _⟩
    have hsubAcc : CodeAt image (base + BitVec.ofNat 64 (4 * 55)) psBlkFinAcc := ps_sub hcode 55 5 (by decide)
    have hstAcc : Steps image _ 5 8 _ := Steps.of_eq (symRun_reloc psSymFinAcc psIndepFinAcc hsubAcc s2 hs2pc trivial) rfl rfl
    set s3 := psSymFinAcc.res.st.toState s2 (psSymFinAcc.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 55) - 0x1000#64)) with hs3
    have hdec_rem : BitVec.ofNat 64 j + 0xffffffffffffffff#64 = BitVec.ofNat 64 rem := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    have hs3pc : s3.pc = base + BitVec.ofNat 64 (4 * 32) := by
      simp only [hs3, SymState.toState_pc, psSymFinAcc.res, E.eval, BinOp.eval, CmpOp.eval, hs2_18, hdec_rem,
        slt_ofNat_zero_false (by omega : rem < 2 ^ 63)]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 55)) 0xffffffffffffffa4#64
    have hs3_8 : s3.getReg .x8 = BitVec.ofNat 64 c := by
      simp only [hs3, SymState.toState_getReg, psSymFinAcc.res, RegFile.get, E.eval, hs2_8]
    have hs3_18 : s3.getReg .x18 = BitVec.ofNat 64 rem := by
      simp only [hs3, SymState.toState_getReg, psSymFinAcc.res, RegFile.get, E.eval, BinOp.eval, hs2_18, hdec_rem]
    have hd_lt : smallDigitAt p (9 + 5 * c + j) < 67 := by
      have := smallDigitAt_lt hp (by omega : 9 + 5 * c + j < 181)
      simp only [show ¬ 9 + 5 * c + j < 4 by omega, show ¬ 9 + 5 * c + j < 9 by omega, ↓reduceIte] at this
      exact this
    have hs3_9 : s3.getReg .x9 = BitVec.ofNat 64
        (FracCodec.encode (List.replicate (4 - rem) 67)
          (List.ofFn fun m : Fin (4 - rem) => smallDigitAt p (9 + 5 * c + (rem + 1 + m.val)))) := by
      simp only [hs3, SymState.toState_getReg, psSymFinAcc.res, RegFile.get, E.eval, BinOp.eval, hs2_9, hs2_28]
      have hmul := bv_ofNat_mul_add_lt (b := 67)
        (lt_of_lt_of_le hacc_lt (Nat.le_trans h67_le (by decide))) (by decide) (lt_trans hd_lt (by decide)) (by omega)
      rw [show (67#64 : Word) = BitVec.ofNat 64 67 from rfl, hmul]
      have henc := encode_replicate_step 67 (4 - j) (fun m => smallDigitAt p (9 + 5 * c + (j + m)))
      rw [show 4 - j + 1 = 4 - rem by omega] at henc
      simpa [Nat.add_assoc, show ∀ k, 1 + (k + 1) = 2 + k from fun _ => by omega, hj1] using
        congrArg (BitVec.ofNat 64) henc
    have hregsAcc : RegsPreserved psBodyClob s2 s3 := SymState.regsPreserved psPresFinAcc s2 _
    have hmemAcc : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil psMemFinAcc s2 _
    have hs3_narr : NarrSigAt s3 p := memEq_narrSigAt (fun a _ => by rw [hmemAcc a, hmem2 a]) hs1_narr
    obtain ⟨t, kt, cyt, hkt, hcyt, htail, htpc, ht8, ht9, hregsTail, hmemTail⟩ :=
      ih rem rfl (by omega) c hc s3 hs3pc hs3_8 hs3_9 hs3_18 hs3_narr
    exact ⟨t, 6 + k2 + 5 + kt, 9 + cy2 + 8 + cyt, by omega, by omega,
      Steps.of_eq (((hstBr.trans hst2).trans hstAcc).trans htail) (by omega) (by omega),
      htpc, ht8, ht9,
      ((hregsBr.trans hregs2 (fun _ h => h) (fun _ h => h)).trans hregsAcc (fun _ h => h) (fun _ h => h)).trans
        hregsTail (fun _ h => h) (fun _ h => h),
      fun a => by rw [hmemTail a, hmemAcc a, hmem2 a, hmemBr a]⟩

private theorem ps_fchunk_loop {image : Image} {base : Word}
    (hcode : CodeAt image base packSigCode)
    (hma : CodeAt image (base - 0x84#64) mulAddLimbsCode)
    (p : ParsedSig) (hp : Encodable p) :
    ∀ (rem c : Nat) (_hsum : c = rem) (_hc34 : c < 34) (ls : List Nat) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 30) →
      s.getReg .x8 = BitVec.ofNat 64 c →
      NarrSigAt s p → ls.length = N_LIMBS → FracCodec.LimbsOK ls → LimbsAt s ls →
      FracCodec.ofLimbs ls =
        FracCodec.encode (chunkRadices.drop (6 + c + 1)) ((chunkDigits p).drop (6 + c + 1)) →
      ∃ t : MachineState, ∃ k cy : Nat, ∃ ls',
        k ≤ 372 * (rem + 1) ∧ cy ≤ 513 * (rem + 1) ∧ Steps image s k cy t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 66) ∧
        ls'.length = N_LIMBS ∧ FracCodec.LimbsOK ls' ∧ LimbsAt t ls' ∧
        FracCodec.ofLimbs ls' =
          FracCodec.encode (chunkRadices.drop 6) ((chunkDigits p).drop 6) ∧
        RegsPreserved psBodyClob s t ∧
        (∀ wa : Word, (wa.toNat < 0x1600 ∨ 0x1700 ≤ wa.toNat) → t.getMem wa = s.getMem wa) := by
  intro rem
  induction rem with
  | zero =>
    intro c hsum _hc34 ls s hpc hx8 hnarr hlen hok hlimbs hof
    subst hsum
    have hsubH : CodeAt image (base + BitVec.ofNat 64 (4 * 30)) psBlkFCHead := ps_sub hcode 30 2 (by decide)
    have hstH : Steps image _ 2 2 _ := Steps.of_eq (symRun_reloc psSymFCHead psIndepFCHead hsubH s hpc trivial) rfl rfl
    set s1 := psSymFCHead.res.st.toState s (psSymFCHead.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 30) - 0x1000#64)) with hs1
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 32) := by
      simp only [hs1, SymState.toState_pc, psSymFCHead.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 30)) (BitVec.ofNat 64 (4 * 2))
    have hs1_8 : s1.getReg .x8 = BitVec.ofNat 64 0 := by
      simp only [hs1, SymState.toState_getReg, psSymFCHead.res, RegFile.get, E.eval, hx8]
    have hs1_9 : s1.getReg .x9 = BitVec.ofNat 64 0 := by
      simp only [hs1, SymState.toState_getReg, psSymFCHead.res, RegFile.get, E.eval]
    have hs1_18 : s1.getReg .x18 = BitVec.ofNat 64 4 := by
      simp only [hs1, SymState.toState_getReg, psSymFCHead.res, RegFile.get, E.eval]
    have hregsH : RegsPreserved psBodyClob s s1 := SymState.regsPreserved psPresFCHead s _
    have hmemH : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemFCHead s _
    have hs1_narr : NarrSigAt s1 p := memEq_narrSigAt (fun _ _ => hmemH _) hnarr
    have hs1_9' : s1.getReg .x9 = BitVec.ofNat 64
        (FracCodec.encode (List.replicate (4 - 4) 67)
          (List.ofFn fun m : Fin (4 - 4) => smallDigitAt p (9 + 5 * 0 + (4 + 1 + m.val)))) := by
      simpa using hs1_9
    obtain ⟨s2, k2, cy2, hk2, hcy2, hfin, hs2pc, hs2_8, hs2_9, hregsFin, hmemFin⟩ :=
      ps_fin_loop hcode p hp 4 4 rfl (by decide) 0 (by decide) s1 hs1pc hs1_8 hs1_9' hs1_18 hs1_narr
    have hs2_limbs : LimbsAt s2 ls := fun i hi => by
      have := hlimbs i hi; unfold MachineState.getWord32; simp only [hmemFin, hmemH]; exact this
    have hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 60)) psBlkFCBody := ps_sub hcode 60 3 (by decide)
    have hstB : Steps image _ 3 3 _ := Steps.of_eq (symRun_reloc psSymFCBody psIndepFCBody hsubB s2 hs2pc trivial) rfl rfl
    set s3 := psSymFCBody.res.st.toState s2 (psSymFCBody.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 60) - 0x1000#64)) with hs3
    have hs3pc : s3.pc = base + BitVec.ofNat 64 (4 * 63) := by
      simp only [hs3, SymState.toState_pc, psSymFCBody.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 60)) (BitVec.ofNat 64 (4 * 3))
    have hs3_8 : s3.getReg .x8 = BitVec.ofNat 64 0 := by
      simp only [hs3, SymState.toState_getReg, psSymFCBody.res, RegFile.get, E.eval, hs2_8]
    have hs3_10 : s3.getReg .x10 = BitVec.ofNat 64 (67 ^ 5) := by
      simp only [hs3, SymState.toState_getReg, psSymFCBody.res, RegFile.get, E.eval]; rfl
    have hs3_11 : s3.getReg .x11 = BitVec.ofNat 64 ((chunkDigits p)[6]'(by rw [chunkDigits_len]; decide)) := by
      rw [chunkDigits_fc p (by decide : 0 < 34)]
      simp only [hs3, SymState.toState_getReg, psSymFCBody.res, RegFile.get, E.eval, hs2_9]
    have hregsB : RegsPreserved psBodyClob s2 s3 := SymState.regsPreserved psPresFCBody s2 _
    have hmemB : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil psMemFCBody s2 _
    have hs3_limbs : LimbsAt s3 ls := fun i hi => by
      have := hs2_limbs i hi; unfold MachineState.getWord32; simp only [hmemB]; exact this
    have hm6 := mulAdd_chunk_step hp 6 (by decide) hlen hof
    rw [chunkRadices_fc (by decide : 0 < 34)] at hm6
    obtain ⟨hD6_le, hd6_lt32, _, hof'⟩ := hm6
    obtain ⟨t1, hma1, ht1pc, ht1_limbs, _, hregsM, hmemM⟩ :=
      ps_call_mulAddLimbs hcode hma 63 (by decide) 0xe81ff0ef#32 (BitVec.ofNat 21 0x1ffe80)
        rfl decode_jal_63 (by decide) s3 hs3pc (67 ^ 5) _ hD6_le hd6_lt32 ls hlen hok
        hs3_limbs hs3_10 hs3_11
    have hok' := (FracCodec.mulAddLimbs32_ok hD6_le hok hd6_lt32).1
    have hlen' : (FracCodec.mulAddLimbs32 (67 ^ 5) ls ((chunkDigits p)[6]'(by rw [chunkDigits_len]; decide))).1.length = N_LIMBS := by
      simp [hlen]
    have ht1_8 : t1.getReg .x8 = BitVec.ofNat 64 0 := by rw [hregsM .x8 (by decide), hs3_8]
    have hsubN : CodeAt image (base + BitVec.ofNat 64 (4 * 64)) psBlkFCNext := ps_sub hcode 64 2 (by decide)
    have hstN : Steps image _ 2 2 _ := Steps.of_eq (symRun_reloc psSymFCNext psIndepFCNext hsubN t1 ht1pc trivial) rfl rfl
    set t := psSymFCNext.res.st.toState t1 (psSymFCNext.res.pc.eval t1 + (base + BitVec.ofNat 64 (4 * 64) - 0x1000#64)) with ht
    have htpc : t.pc = base + BitVec.ofNat 64 (4 * 66) := by
      have hm : (0#64 : Word) + 0xffffffffffffffff#64 = 0xffffffffffffffff#64 := rfl
      simp only [ht, SymState.toState_pc, psSymFCNext.res, E.eval, BinOp.eval, CmpOp.eval, ht1_8, hm, slt_neg1_zero_true]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 64)) (BitVec.ofNat 64 (4 * 2))
    have hregsN : RegsPreserved psBodyClob t1 t := SymState.regsPreserved psPresFCNext t1 _
    have hmemN : ∀ a, t.getMem a = t1.getMem a := SymState.memEq_of_nil psMemFCNext t1 _
    have ht_limbs : LimbsAt t _ := fun i hi => by
      have := ht1_limbs i hi; unfold MachineState.getWord32; simp only [hmemN]; exact this
    exact ⟨t, 2 + k2 + 3 + 265 + 2, 2 + cy2 + 3 + 376 + 2, _, by omega, by omega,
      Steps.of_eq ((((hstH.trans hfin).trans hstB).trans hma1).trans hstN) (by omega) (by omega),
      htpc, hlen', hok', ht_limbs, hof',
      (((hregsH.trans hregsFin (fun _ h => h) (fun _ h => h)).trans hregsB (fun _ h => h) (fun _ h => h)).trans
        hregsM (fun _ h => h) ma_sub_body).trans hregsN (fun _ h => h) (fun _ h => h),
      fun wa hwa => by rw [hmemN wa, hmemM wa hwa, hmemB wa, hmemFin wa, hmemH wa]⟩
  | succ rem ih =>
    intro c hsum hc34 ls s hpc hx8 hnarr hlen hok hlimbs hof
    have hc_eq : c = rem + 1 := hsum
    have hsubH : CodeAt image (base + BitVec.ofNat 64 (4 * 30)) psBlkFCHead := ps_sub hcode 30 2 (by decide)
    have hstH : Steps image _ 2 2 _ := Steps.of_eq (symRun_reloc psSymFCHead psIndepFCHead hsubH s hpc trivial) rfl rfl
    set s1 := psSymFCHead.res.st.toState s (psSymFCHead.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 30) - 0x1000#64)) with hs1
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 32) := by
      simp only [hs1, SymState.toState_pc, psSymFCHead.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 30)) (BitVec.ofNat 64 (4 * 2))
    have hs1_8 : s1.getReg .x8 = BitVec.ofNat 64 c := by
      simp only [hs1, SymState.toState_getReg, psSymFCHead.res, RegFile.get, E.eval, hx8]
    have hs1_9 : s1.getReg .x9 = BitVec.ofNat 64 0 := by
      simp only [hs1, SymState.toState_getReg, psSymFCHead.res, RegFile.get, E.eval]
    have hs1_18 : s1.getReg .x18 = BitVec.ofNat 64 4 := by
      simp only [hs1, SymState.toState_getReg, psSymFCHead.res, RegFile.get, E.eval]
    have hregsH : RegsPreserved psBodyClob s s1 := SymState.regsPreserved psPresFCHead s _
    have hmemH : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemFCHead s _
    have hs1_narr : NarrSigAt s1 p := memEq_narrSigAt (fun _ _ => hmemH _) hnarr
    have hs1_9' : s1.getReg .x9 = BitVec.ofNat 64
        (FracCodec.encode (List.replicate (4 - 4) 67)
          (List.ofFn fun m : Fin (4 - 4) => smallDigitAt p (9 + 5 * c + (4 + 1 + m.val)))) := by
      simpa using hs1_9
    obtain ⟨s2, k2, cy2, hk2, hcy2, hfin, hs2pc, hs2_8, hs2_9, hregsFin, hmemFin⟩ :=
      ps_fin_loop hcode p hp 4 4 rfl (by decide) c hc34 s1 hs1pc hs1_8 hs1_9' hs1_18 hs1_narr
    have hs2_limbs : LimbsAt s2 ls := fun i hi => by
      have := hlimbs i hi; unfold MachineState.getWord32; simp only [hmemFin, hmemH]; exact this
    have hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 60)) psBlkFCBody := ps_sub hcode 60 3 (by decide)
    have hstB : Steps image _ 3 3 _ := Steps.of_eq (symRun_reloc psSymFCBody psIndepFCBody hsubB s2 hs2pc trivial) rfl rfl
    set s3 := psSymFCBody.res.st.toState s2 (psSymFCBody.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 60) - 0x1000#64)) with hs3
    have hs3pc : s3.pc = base + BitVec.ofNat 64 (4 * 63) := by
      simp only [hs3, SymState.toState_pc, psSymFCBody.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 60)) (BitVec.ofNat 64 (4 * 3))
    have hs3_8 : s3.getReg .x8 = BitVec.ofNat 64 c := by
      simp only [hs3, SymState.toState_getReg, psSymFCBody.res, RegFile.get, E.eval, hs2_8]
    have hs3_10 : s3.getReg .x10 = BitVec.ofNat 64 (67 ^ 5) := by
      simp only [hs3, SymState.toState_getReg, psSymFCBody.res, RegFile.get, E.eval]; rfl
    have hs3_11 : s3.getReg .x11 = BitVec.ofNat 64 ((chunkDigits p)[6 + c]'(by rw [chunkDigits_len]; omega)) := by
      rw [chunkDigits_fc p hc34]
      simp only [hs3, SymState.toState_getReg, psSymFCBody.res, RegFile.get, E.eval, hs2_9]
    have hregsB : RegsPreserved psBodyClob s2 s3 := SymState.regsPreserved psPresFCBody s2 _
    have hmemB : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil psMemFCBody s2 _
    have hs3_limbs : LimbsAt s3 ls := fun i hi => by
      have := hs2_limbs i hi; unfold MachineState.getWord32; simp only [hmemB]; exact this
    have hm6 := mulAdd_chunk_step hp (6 + c) (by omega) hlen hof
    rw [chunkRadices_fc hc34] at hm6
    obtain ⟨hD_le, hd_lt32, _, hof'⟩ := hm6
    obtain ⟨t1, hma1, ht1pc, ht1_limbs, _, hregsM, hmemM⟩ :=
      ps_call_mulAddLimbs hcode hma 63 (by decide) 0xe81ff0ef#32 (BitVec.ofNat 21 0x1ffe80)
        rfl decode_jal_63 (by decide) s3 hs3pc (67 ^ 5) _ hD_le hd_lt32 ls hlen hok
        hs3_limbs hs3_10 hs3_11
    have hok' := (FracCodec.mulAddLimbs32_ok hD_le hok hd_lt32).1
    have hlen' : (FracCodec.mulAddLimbs32 (67 ^ 5) ls ((chunkDigits p)[6 + c]'(by rw [chunkDigits_len]; omega))).1.length = N_LIMBS := by
      simp [hlen]
    have ht1_8 : t1.getReg .x8 = BitVec.ofNat 64 c := by rw [hregsM .x8 (by decide), hs3_8]
    have hsubN : CodeAt image (base + BitVec.ofNat 64 (4 * 64)) psBlkFCNext := ps_sub hcode 64 2 (by decide)
    have hstN : Steps image _ 2 2 _ := Steps.of_eq (symRun_reloc psSymFCNext psIndepFCNext hsubN t1 ht1pc trivial) rfl rfl
    set s4 := psSymFCNext.res.st.toState t1 (psSymFCNext.res.pc.eval t1 + (base + BitVec.ofNat 64 (4 * 64) - 0x1000#64)) with hs4
    have hdec_c : BitVec.ofNat 64 c + 0xffffffffffffffff#64 = BitVec.ofNat 64 rem := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    have hs4pc : s4.pc = base + BitVec.ofNat 64 (4 * 30) := by
      simp only [hs4, SymState.toState_pc, psSymFCNext.res, E.eval, BinOp.eval, CmpOp.eval, ht1_8, hdec_c,
        slt_ofNat_zero_false (by omega : rem < 2 ^ 63)]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 64)) 0xffffffffffffff78#64
    have hs4_8 : s4.getReg .x8 = BitVec.ofNat 64 rem := by
      simp only [hs4, SymState.toState_getReg, psSymFCNext.res, RegFile.get, E.eval, BinOp.eval, ht1_8, hdec_c]
    have hregsN : RegsPreserved psBodyClob t1 s4 := SymState.regsPreserved psPresFCNext t1 _
    have hmemN : ∀ a, s4.getMem a = t1.getMem a := SymState.memEq_of_nil psMemFCNext t1 _
    have hs4_limbs : LimbsAt s4 _ := fun i hi => by
      have := ht1_limbs i hi; unfold MachineState.getWord32; simp only [hmemN]; exact this
    have hs4_narr : NarrSigAt s4 p :=
      memEq_narrSigAt (memEq_of_limbs (fun wa hwa => by rw [hmemN wa, hmemM wa hwa, hmemB wa, hmemFin wa, hmemH wa])) hnarr
    have hof'' : FracCodec.ofLimbs (FracCodec.mulAddLimbs32 (67 ^ 5) ls ((chunkDigits p)[6 + c]'(by rw [chunkDigits_len]; omega))).1 =
        FracCodec.encode (chunkRadices.drop (6 + rem + 1)) ((chunkDigits p).drop (6 + rem + 1)) := by
      simpa [show 6 + c = 6 + rem + 1 by omega] using hof'
    obtain ⟨t, kt, cyt, ls', hkt, hcyt, htail, htpc, hlen_t, hok_t, ht_limbs, ht_of, hregsTail, hmemTail⟩ :=
      ih rem rfl (by omega) _ s4 hs4pc hs4_8 hs4_narr hlen' hok' hs4_limbs hof''
    exact ⟨t, 2 + k2 + 3 + 265 + 2 + kt, 2 + cy2 + 3 + 376 + 2 + cyt, ls',
      by omega, by omega,
      Steps.of_eq (((((hstH.trans hfin).trans hstB).trans hma1).trans hstN).trans htail) (by omega) (by omega),
      htpc, hlen_t, hok_t, ht_limbs, ht_of,
      ((((hregsH.trans hregsFin (fun _ h => h) (fun _ h => h)).trans hregsB (fun _ h => h) (fun _ h => h)).trans
        hregsM (fun _ h => h) ma_sub_body).trans hregsN (fun _ h => h) (fun _ h => h)).trans
        hregsTail (fun _ h => h) (fun _ h => h),
      fun wa hwa => by rw [hmemTail wa hwa, hmemN wa, hmemM wa hwa, hmemB wa, hmemFin wa, hmemH wa]⟩

private theorem ps_s1rem {image : Image} {base : Word}
    (hcode : CodeAt image base packSigCode)
    (hma : CodeAt image (base - 0x84#64) mulAddLimbsCode)
    (p : ParsedSig) (hp : Encodable p) (ls : List Nat)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 66))
    (hnarr : NarrSigAt s p) (hlen : ls.length = N_LIMBS) (hok : FracCodec.LimbsOK ls)
    (hlimbs : LimbsAt s ls)
    (hof : FracCodec.ofLimbs ls =
      FracCodec.encode (chunkRadices.drop 6) ((chunkDigits p).drop 6)) :
    ∃ t : MachineState, ∃ ls', Steps image s 283 397 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 85) ∧
      ls'.length = N_LIMBS ∧ FracCodec.LimbsOK ls' ∧ LimbsAt t ls' ∧
      FracCodec.ofLimbs ls' =
        FracCodec.encode (chunkRadices.drop 5) ((chunkDigits p).drop 5) ∧
      RegsPreserved psBodyClob s t ∧
      (∀ wa : Word, (wa.toNat < 0x1600 ∨ 0x1700 ≤ wa.toNat) → t.getMem wa = s.getMem wa) := by
  have hsubI : CodeAt image (base + BitVec.ofNat 64 (4 * 66)) psBlkS1RInit := ps_sub hcode 66 3 (by decide)
  have hstI : Steps image _ 3 3 _ := Steps.of_eq (symRun_reloc psSymS1RInit psIndepS1RInit hsubI s hpc trivial) rfl rfl
  set s1 := psSymS1RInit.res.st.toState s (psSymS1RInit.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 66) - 0x1000#64)) with hs1
  have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 69) := by
    simp only [hs1, SymState.toState_pc, psSymS1RInit.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 66)) (BitVec.ofNat 64 (4 * 3))
  have hs1_9 : s1.getReg .x9 = BitVec.ofNat 64 0 := by
    simp only [hs1, SymState.toState_getReg, psSymS1RInit.res, RegFile.get, E.eval]
  have hs1_18 : s1.getReg .x18 = BitVec.ofNat 64 4 := by
    simp only [hs1, SymState.toState_getReg, psSymS1RInit.res, RegFile.get, E.eval]
  have hs1_19 : s1.getReg .x19 = BitVec.ofNat 64 4 := by
    simp only [hs1, SymState.toState_getReg, psSymS1RInit.res, RegFile.get, E.eval]
  have hregsI : RegsPreserved psBodyClob s s1 := SymState.regsPreserved psPresS1RInit s _
  have hmemI : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemS1RInit s _
  have hs1_narr : NarrSigAt s1 p := memEq_narrSigAt (fun _ _ => hmemI _) hnarr
  have hs1_limbs : LimbsAt s1 ls := fun i hi => by
    have := hlimbs i hi; unfold MachineState.getWord32; simp only [hmemI]; exact this
  have h5 : (5#64 : Word).toNat % 64 = 5 := rfl
  have hsubL : CodeAt image (base + BitVec.ofNat 64 (4 * 69)) psBlkS1RLoop := ps_sub hcode 69 13 (by decide)
  have hoblL : psSymS1RLoop.res.obligs s1 := by
    simp only [Result.obligs, psSymS1RLoop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hs1_18, h5, narr8_addr_eq (by decide : 4 ≤ 177), narr16_addr_eq (by decide : 4 ≤ 177)]
    repeat' apply And.intro
    all_goals exact narrAddr_valid (by decide) (by decide) (by decide)
  have hstL : Steps image _ 13 16 _ := Steps.of_eq (symRun_reloc psSymS1RLoop psIndepS1RLoop hsubL s1 hs1pc hoblL) rfl rfl
  set s2 := psSymS1RLoop.res.st.toState s1 (psSymS1RLoop.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 69) - 0x1000#64)) with hs2
  have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 82) := by
    have hm : (4#64 : Word) + 0xffffffffffffffff#64 = 3#64 := rfl
    have hs : BitVec.slt 3#64 4#64 = true := rfl
    simp only [hs2, SymState.toState_pc, psSymS1RLoop.res, E.eval, BinOp.eval, CmpOp.eval, hs1_18, hs1_19, hm, hs]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 69)) (BitVec.ofNat 64 (4 * 13))
  have hn4 := hs1_narr.1 ⟨4, by decide⟩
  have hd8_lt : smallDigitAt p 8 < 141 := by
    have := smallDigitAt_lt hp (by decide : 8 < 181); simp only [show ¬ 8 < 4 by decide, show 8 < 9 by decide, ↓reduceIte] at this; exact this
  have hs2_9 : s2.getReg .x9 = BitVec.ofNat 64 (smallDigitAt p 8) := by
    simp only [hs2, SymState.toState_getReg, psSymS1RLoop.res, RegFile.get, E.eval, BinOp.eval,
      hs1_9, hs1_18, h5, narr8_addr_eq (by decide : 4 ≤ 177), narr16_addr_eq (by decide : 4 ≤ 177),
      hn4.2.1, hn4.2.2, show (57#64 : Word).toNat % 64 = 57 from rfl,
      show (7#64 : Word).toNat % 64 = 7 from rfl]
    have hmul := bv_ofNat_mul_add_lt (a := 0) (b := 141) (c := smallDigitAt p 8)
      (by decide) (by decide) (lt_trans hd8_lt (by decide)) (by omega)
    rw [extract_step1_digit hp (by decide : 4 < 5),
      show (0#64 : Word) = BitVec.ofNat 64 0 from rfl,
      show (141#64 : Word) = BitVec.ofNat 64 141 from rfl,
      hmul, Nat.zero_mul, Nat.zero_add]
  have hregsL : RegsPreserved psBodyClob s1 s2 := SymState.regsPreserved psPresS1RLoop s1 _
  have hmemL : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil psMemS1RLoop s1 _
  have hs2_limbs : LimbsAt s2 ls := fun i hi => by
    have := hs1_limbs i hi; unfold MachineState.getWord32; simp only [hmemL]; exact this
  have hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 82)) psBlkS1RBody := ps_sub hcode 82 2 (by decide)
  have hstB : Steps image _ 2 2 _ := Steps.of_eq (symRun_reloc psSymS1RBody psIndepS1RBody hsubB s2 hs2pc trivial) rfl rfl
  set s3 := psSymS1RBody.res.st.toState s2 (psSymS1RBody.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 82) - 0x1000#64)) with hs3
  have hs3pc : s3.pc = base + BitVec.ofNat 64 (4 * 84) := by
    simp only [hs3, SymState.toState_pc, psSymS1RBody.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 82)) (BitVec.ofNat 64 (4 * 2))
  have hs3_10 : s3.getReg .x10 = BitVec.ofNat 64 141 := by
    simp only [hs3, SymState.toState_getReg, psSymS1RBody.res, RegFile.get, E.eval]
  have hs3_11 : s3.getReg .x11 = BitVec.ofNat 64 (smallDigitAt p 8) := by
    simp only [hs3, SymState.toState_getReg, psSymS1RBody.res, RegFile.get, E.eval, hs2_9]
  have hregsB : RegsPreserved psBodyClob s2 s3 := SymState.regsPreserved psPresS1RBody s2 _
  have hmemB : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil psMemS1RBody s2 _
  have hs3_limbs : LimbsAt s3 ls := fun i hi => by
    have := hs2_limbs i hi; unfold MachineState.getWord32; simp only [hmemB]; exact this
  have hm5 := mulAdd_chunk_step hp 5 (by decide) hlen hof
  simp only [chunkRadices_s1r, chunkDigits_s1r] at hm5
  obtain ⟨hD_le, hd_lt32, _, hof'⟩ := hm5
  obtain ⟨t, hma1, htpc, ht_limbs, _, hregsM, hmemM⟩ :=
    ps_call_mulAddLimbs hcode hma 84 (by decide) 0xe2dff0ef#32 (BitVec.ofNat 21 0x1ffe2c)
      rfl decode_jal_84 (by decide) s3 hs3pc 141 (smallDigitAt p 8) (by decide) hd_lt32 ls hlen hok
      hs3_limbs hs3_10 hs3_11
  have hok' := (FracCodec.mulAddLimbs32_ok hD_le hok hd_lt32).1
  have hlen' : (FracCodec.mulAddLimbs32 141 ls (smallDigitAt p 8)).1.length = N_LIMBS := by simp [hlen]
  exact ⟨t, _, Steps.of_eq (((hstI.trans hstL).trans hstB).trans hma1) (by omega) (by omega),
    htpc, hlen', hok', ht_limbs, hof',
    ((hregsI.trans hregsL (fun _ h => h) (fun _ h => h)).trans hregsB (fun _ h => h) (fun _ h => h)).trans
      hregsM (fun _ h => h) ma_sub_body,
    fun wa hwa => by rw [hmemM wa hwa, hmemB wa, hmemL wa, hmemI wa]⟩

private theorem ps_s1c_loop {image : Image} {base : Word}
    (hcode : CodeAt image base packSigCode)
    (p : ParsedSig) (hp : Encodable p) :
    ∀ (rem j : Nat) (_hsum : j = rem) (_hj3 : j ≤ 3) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 87) →
      s.getReg .x9 = BitVec.ofNat 64
        (FracCodec.encode (List.replicate (3 - j) 141)
          (List.ofFn fun m : Fin (3 - j) => smallDigitAt p (4 + (j + 1 + m.val)))) →
      s.getReg .x18 = BitVec.ofNat 64 j →
      NarrSigAt s p →
      ∃ t : MachineState, Steps image s (13 * (rem + 1)) (16 * (rem + 1)) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 100) ∧
        t.getReg .x9 = BitVec.ofNat 64
          (FracCodec.encode (List.replicate 4 141)
            (List.ofFn fun m : Fin 4 => smallDigitAt p (4 + m.val))) ∧
        RegsPreserved psBodyClob s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro rem
  induction rem with
  | zero =>
    intro j hsum _hj3 s hpc hx9 hx18 hnarr
    subst hsum
    have hacc_lt : FracCodec.encode (List.replicate 3 141)
        (List.ofFn fun m : Fin 3 => smallDigitAt p (4 + (0 + 1 + m.val))) < 141 ^ 3 := by
      have hv : FracCodec.valid (List.replicate 3 141)
          (List.ofFn fun m : Fin 3 => smallDigitAt p (4 + (0 + 1 + m.val))) = true := by
        rw [valid_iff_getD]
        refine ⟨by simp, fun m hm => ?_⟩
        simp only [List.length_ofFn] at hm
        simp only [List.getD_eq_getElem?_getD, hm, List.getElem?_ofFn, ↓reduceDIte,
          Option.getD_some, List.getElem?_replicate]
        have := smallDigitAt_lt hp (by omega : 4 + (0 + 1 + m) < 181)
        simp only [show ¬ 4 + (0 + 1 + m) < 4 by omega, show 4 + (0 + 1 + m) < 9 by omega, ↓reduceIte] at this
        exact this
      have := FracCodec.encode_lt hv; rwa [List.prod_replicate] at this
    have h5 : (5#64 : Word).toNat % 64 = 5 := rfl
    have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 87)) psBlkS1CLoop := ps_sub hcode 87 13 (by decide)
    have hobl : psSymS1CLoop.res.obligs s := by
      simp only [Result.obligs, psSymS1CLoop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hx18, h5, narr8_addr_eq (by decide : 0 ≤ 177), narr16_addr_eq (by decide : 0 ≤ 177)]
      repeat' apply And.intro
      all_goals exact narrAddr_valid (by decide) (by decide) (by decide)
    have hst : Steps image _ 13 16 _ := Steps.of_eq (symRun_reloc psSymS1CLoop psIndepS1CLoop hsub s hpc hobl) rfl rfl
    set t := psSymS1CLoop.res.st.toState s (psSymS1CLoop.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 87) - 0x1000#64)) with ht
    have htpc : t.pc = base + BitVec.ofNat 64 (4 * 100) := by
      have hm : (0#64 : Word) + 0xffffffffffffffff#64 = 0xffffffffffffffff#64 := rfl
      simp only [ht, SymState.toState_pc, psSymS1CLoop.res, E.eval, BinOp.eval, CmpOp.eval, hx18, hm, slt_neg1_zero_true]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 87)) (BitVec.ofNat 64 (4 * 13))
    have hn0 := hnarr.1 ⟨0, by decide⟩
    have hd4_lt : smallDigitAt p 4 < 141 := by
      have := smallDigitAt_lt hp (by decide : 4 < 181); simp only [show ¬ 4 < 4 by decide, show 4 < 9 by decide, ↓reduceIte] at this; exact this
    have ht9 : t.getReg .x9 = BitVec.ofNat 64
        (FracCodec.encode (List.replicate 4 141)
          (List.ofFn fun m : Fin 4 => smallDigitAt p (4 + m.val))) := by
      simp only [ht, SymState.toState_getReg, psSymS1CLoop.res, RegFile.get, E.eval, BinOp.eval,
        hx9, hx18, h5, narr8_addr_eq (by decide : 0 ≤ 177), narr16_addr_eq (by decide : 0 ≤ 177),
        hn0.2.1, hn0.2.2, show (57#64 : Word).toNat % 64 = 57 from rfl,
        show (7#64 : Word).toNat % 64 = 7 from rfl]
      have hmul := bv_ofNat_mul_add_lt (b := 141)
        (lt_trans hacc_lt (by decide)) (by decide) (lt_trans hd4_lt (by decide)) (by omega)
      rw [extract_step1_digit hp (by decide : 0 < 5),
        show (141#64 : Word) = BitVec.ofNat 64 141 from rfl, hmul]
      simpa [Nat.add_assoc] using congrArg (BitVec.ofNat 64)
        (encode_replicate_step 141 3 (fun m => smallDigitAt p (4 + m)))
    exact ⟨t, hst, htpc, ht9, SymState.regsPreserved psPresS1CLoop s _, SymState.memEq_of_nil psMemS1CLoop s _⟩
  | succ rem ih =>
    intro j hsum hj3 s hpc hx9 hx18 hnarr
    have hj1 : j = rem + 1 := hsum
    have hacc_lt : FracCodec.encode (List.replicate (3 - j) 141)
        (List.ofFn fun m : Fin (3 - j) => smallDigitAt p (4 + (j + 1 + m.val))) < 141 ^ (3 - j) := by
      have hv : FracCodec.valid (List.replicate (3 - j) 141)
          (List.ofFn fun m : Fin (3 - j) => smallDigitAt p (4 + (j + 1 + m.val))) = true := by
        rw [valid_iff_getD]
        refine ⟨by simp, fun m hm => ?_⟩
        simp only [List.length_ofFn] at hm
        simp only [List.getD_eq_getElem?_getD, hm, List.getElem?_ofFn, ↓reduceDIte,
          Option.getD_some, List.getElem?_replicate]
        have := smallDigitAt_lt hp (by omega : 4 + (j + 1 + m) < 181)
        simp only [show ¬ 4 + (j + 1 + m) < 4 by omega, show 4 + (j + 1 + m) < 9 by omega, ↓reduceIte] at this
        exact this
      have := FracCodec.encode_lt hv; rwa [List.prod_replicate] at this
    have h141_le : 141 ^ (3 - j) ≤ 141 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
    have h5 : (5#64 : Word).toNat % 64 = 5 := rfl
    have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 87)) psBlkS1CLoop := ps_sub hcode 87 13 (by decide)
    have hobl : psSymS1CLoop.res.obligs s := by
      simp only [Result.obligs, psSymS1CLoop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hx18, h5, narr8_addr_eq (by omega : j ≤ 177), narr16_addr_eq (by omega : j ≤ 177)]
      repeat' apply And.intro
      all_goals exact narrAddr_valid (by omega) (by decide) (by decide)
    have hst : Steps image _ 13 16 _ := Steps.of_eq (symRun_reloc psSymS1CLoop psIndepS1CLoop hsub s hpc hobl) rfl rfl
    set s1 := psSymS1CLoop.res.st.toState s (psSymS1CLoop.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 87) - 0x1000#64)) with hs1
    have hdec_rem : BitVec.ofNat 64 j + 0xffffffffffffffff#64 = BitVec.ofNat 64 rem := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 87) := by
      simp only [hs1, SymState.toState_pc, psSymS1CLoop.res, E.eval, BinOp.eval, CmpOp.eval, hx18, hdec_rem,
        slt_ofNat_zero_false (by omega : rem < 2 ^ 63)]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 87)) 0#64
    have hs1_18 : s1.getReg .x18 = BitVec.ofNat 64 rem := by
      simp only [hs1, SymState.toState_getReg, psSymS1CLoop.res, RegFile.get, E.eval, BinOp.eval, hx18, hdec_rem]
    have hnj := hnarr.1 ⟨j, by unfold STEP1_SLOTS; omega⟩
    have hdj_lt : smallDigitAt p (4 + j) < 141 := by
      have := smallDigitAt_lt hp (by omega : 4 + j < 181); simp only [show ¬ 4 + j < 4 by omega, show 4 + j < 9 by omega, ↓reduceIte] at this; exact this
    have hs1_9 : s1.getReg .x9 = BitVec.ofNat 64
        (FracCodec.encode (List.replicate (3 - rem) 141)
          (List.ofFn fun m : Fin (3 - rem) => smallDigitAt p (4 + (rem + 1 + m.val)))) := by
      simp only [hs1, SymState.toState_getReg, psSymS1CLoop.res, RegFile.get, E.eval, BinOp.eval,
        hx9, hx18, h5, narr8_addr_eq (by omega : j ≤ 177), narr16_addr_eq (by omega : j ≤ 177),
        hnj.2.1, hnj.2.2, show (57#64 : Word).toNat % 64 = 57 from rfl,
        show (7#64 : Word).toNat % 64 = 7 from rfl]
      have hmul := bv_ofNat_mul_add_lt (b := 141)
        (lt_of_lt_of_le hacc_lt (Nat.le_trans h141_le (by decide))) (by decide) (lt_trans hdj_lt (by decide)) (by omega)
      rw [extract_step1_digit hp (by omega : j < 5),
        show (141#64 : Word) = BitVec.ofNat 64 141 from rfl, hmul]
      have henc := encode_replicate_step 141 (3 - j) (fun m => smallDigitAt p (4 + (j + m)))
      rw [show 3 - j + 1 = 3 - rem by omega] at henc
      simpa [Nat.add_assoc, show ∀ k, 1 + (k + 1) = 2 + k from fun _ => by omega, hj1] using
        congrArg (BitVec.ofNat 64) henc
    have hregs1 : RegsPreserved psBodyClob s s1 := SymState.regsPreserved psPresS1CLoop s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemS1CLoop s _
    have hs1_narr : NarrSigAt s1 p := memEq_narrSigAt (fun a _ => hmem1 a) hnarr
    obtain ⟨t, htail, htpc, ht9, hregsTail, hmemTail⟩ :=
      ih rem rfl (by omega) s1 hs1pc hs1_9 hs1_18 hs1_narr
    exact ⟨t, Steps.of_eq (hst.trans htail) (by omega) (by omega), htpc, ht9,
      hregs1.trans hregsTail (fun _ h => h) (fun _ h => h),
      fun a => by rw [hmemTail a, hmem1 a]⟩

private theorem ps_s1c {image : Image} {base : Word}
    (hcode : CodeAt image base packSigCode)
    (hma : CodeAt image (base - 0x84#64) mulAddLimbsCode)
    (p : ParsedSig) (hp : Encodable p) (ls : List Nat)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 85))
    (hnarr : NarrSigAt s p) (hlen : ls.length = N_LIMBS) (hok : FracCodec.LimbsOK ls)
    (hlimbs : LimbsAt s ls)
    (hof : FracCodec.ofLimbs ls =
      FracCodec.encode (chunkRadices.drop 5) ((chunkDigits p).drop 5)) :
    ∃ t : MachineState, ∃ ls', Steps image s 322 445 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 104) ∧
      ls'.length = N_LIMBS ∧ FracCodec.LimbsOK ls' ∧ LimbsAt t ls' ∧
      FracCodec.ofLimbs ls' =
        FracCodec.encode (chunkRadices.drop 4) ((chunkDigits p).drop 4) ∧
      RegsPreserved psBodyClob s t ∧
      (∀ wa : Word, (wa.toNat < 0x1600 ∨ 0x1700 ≤ wa.toNat) → t.getMem wa = s.getMem wa) := by
  have hsubI : CodeAt image (base + BitVec.ofNat 64 (4 * 85)) psBlkS1CInit := ps_sub hcode 85 2 (by decide)
  have hstI : Steps image _ 2 2 _ := Steps.of_eq (symRun_reloc psSymS1CInit psIndepS1CInit hsubI s hpc trivial) rfl rfl
  set s1 := psSymS1CInit.res.st.toState s (psSymS1CInit.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 85) - 0x1000#64)) with hs1
  have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 87) := by
    simp only [hs1, SymState.toState_pc, psSymS1CInit.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 85)) (BitVec.ofNat 64 (4 * 2))
  have hs1_9 : s1.getReg .x9 = BitVec.ofNat 64 0 := by
    simp only [hs1, SymState.toState_getReg, psSymS1CInit.res, RegFile.get, E.eval]
  have hs1_18 : s1.getReg .x18 = BitVec.ofNat 64 3 := by
    simp only [hs1, SymState.toState_getReg, psSymS1CInit.res, RegFile.get, E.eval]
  have hregsI : RegsPreserved psBodyClob s s1 := SymState.regsPreserved psPresS1CInit s _
  have hmemI : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemS1CInit s _
  have hs1_narr : NarrSigAt s1 p := memEq_narrSigAt (fun _ _ => hmemI _) hnarr
  have hs1_9' : s1.getReg .x9 = BitVec.ofNat 64
      (FracCodec.encode (List.replicate (3 - 3) 141)
        (List.ofFn fun m : Fin (3 - 3) => smallDigitAt p (4 + (3 + 1 + m.val)))) := by
    simpa using hs1_9
  obtain ⟨s2, hloop, hs2pc, hs2_9, hregsLoop, hmemLoop⟩ :=
    ps_s1c_loop hcode p hp 3 3 rfl (by decide) s1 hs1pc hs1_9' hs1_18 hs1_narr
  have hs2_limbs : LimbsAt s2 ls := fun i hi => by
    have := hlimbs i hi; unfold MachineState.getWord32; simp only [hmemLoop, hmemI]; exact this
  have hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 100)) psBlkS1CBody := ps_sub hcode 100 3 (by decide)
  have hstB : Steps image _ 3 3 _ := Steps.of_eq (symRun_reloc psSymS1CBody psIndepS1CBody hsubB s2 hs2pc trivial) rfl rfl
  set s3 := psSymS1CBody.res.st.toState s2 (psSymS1CBody.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 100) - 0x1000#64)) with hs3
  have hs3pc : s3.pc = base + BitVec.ofNat 64 (4 * 103) := by
    simp only [hs3, SymState.toState_pc, psSymS1CBody.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 100)) (BitVec.ofNat 64 (4 * 3))
  have hs3_10 : s3.getReg .x10 = BitVec.ofNat 64 (141 ^ 4) := by
    simp only [hs3, SymState.toState_getReg, psSymS1CBody.res, RegFile.get, E.eval]; rfl
  have hs3_11 : s3.getReg .x11 = BitVec.ofNat 64 ((chunkDigits p)[4]'(by rw [chunkDigits_len]; decide)) := by
    rw [chunkDigits_s1c]
    simp only [hs3, SymState.toState_getReg, psSymS1CBody.res, RegFile.get, E.eval, hs2_9]
  have hregsB : RegsPreserved psBodyClob s2 s3 := SymState.regsPreserved psPresS1CBody s2 _
  have hmemB : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil psMemS1CBody s2 _
  have hs3_limbs : LimbsAt s3 ls := fun i hi => by
    have := hs2_limbs i hi; unfold MachineState.getWord32; simp only [hmemB]; exact this
  have hm4 := mulAdd_chunk_step hp 4 (by decide) hlen hof
  rw [chunkRadices_s1c] at hm4
  obtain ⟨hD_le, hd_lt32, _, hof'⟩ := hm4
  obtain ⟨t, hma1, htpc, ht_limbs, _, hregsM, hmemM⟩ :=
    ps_call_mulAddLimbs hcode hma 103 (by decide) 0xde1ff0ef#32 (BitVec.ofNat 21 0x1ffde0)
      rfl decode_jal_103 (by decide) s3 hs3pc (141 ^ 4) _ hD_le hd_lt32 ls hlen hok
      hs3_limbs hs3_10 hs3_11
  have hok' := (FracCodec.mulAddLimbs32_ok hD_le hok hd_lt32).1
  have hlen' : (FracCodec.mulAddLimbs32 (141 ^ 4) ls ((chunkDigits p)[4]'(by rw [chunkDigits_len]; decide))).1.length = N_LIMBS := by
    simp [hlen]
  exact ⟨t, _, Steps.of_eq (((hstI.trans hloop).trans hstB).trans hma1) (by omega) (by omega),
    htpc, hlen', hok', ht_limbs, hof',
    ((hregsI.trans hregsLoop (fun _ h => h) (fun _ h => h)).trans hregsB (fun _ h => h) (fun _ h => h)).trans
      hregsM (fun _ h => h) ma_sub_body,
    fun wa hwa => by rw [hmemM wa hwa, hmemB wa, hmemLoop wa, hmemI wa]⟩

private theorem ps_ctr_loop {image : Image} {base : Word}
    (hcode : CodeAt image base packSigCode)
    (hma : CodeAt image (base - 0x84#64) mulAddLimbsCode)
    (p : ParsedSig) (hp : Encodable p) :
    ∀ (rem l : Nat) (_hsum : l = rem) (_hl4 : l < 4) (ls : List Nat) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 105) →
      s.getReg .x8 = BitVec.ofNat 64 l →
      RoDataAt s → CtrsAt s p.ctrsHt →
      ls.length = N_LIMBS → FracCodec.LimbsOK ls → LimbsAt s ls →
      FracCodec.ofLimbs ls =
        FracCodec.encode (chunkRadices.drop (l + 1)) ((chunkDigits p).drop (l + 1)) →
      ∃ t : MachineState, ∃ ls', Steps image s (277 * (rem + 1)) (388 * (rem + 1)) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 118) ∧
        ls'.length = N_LIMBS ∧ FracCodec.LimbsOK ls' ∧ LimbsAt t ls' ∧
        FracCodec.ofLimbs ls' = smallOf p ∧
        RegsPreserved psBodyClob s t ∧
        (∀ wa : Word, (wa.toNat < 0x1600 ∨ 0x1700 ≤ wa.toNat) → t.getMem wa = s.getMem wa) := by
  intro rem
  induction rem with
  | zero =>
    intro l hsum _hl4 ls s hpc hx8 hro hctrs hlen hok hlimbs hof
    subst hsum
    have h6 : (6#64 : Word).toNat % 64 = 6 := rfl
    have h3 : (3#64 : Word).toNat % 64 = 3 := rfl
    have hsubP : CodeAt image (base + BitVec.ofNat 64 (4 * 105)) psBlkCtrPre := ps_sub hcode 105 10 (by decide)
    have hoblP : psSymCtrPre.res.obligs s := by
      simp only [Result.obligs, psSymCtrPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hx8, h6, h3]
      rw [ctr_ro_addr (by decide : 0 < 4), ctr_in_addr (by decide : 0 < 4)]
      repeat' apply And.intro <;> exact ctr_ro_valid (l := 0) (by decide)
    have hstP : Steps image _ 10 10 _ := Steps.of_eq (symRun_reloc psSymCtrPre psIndepCtrPre hsubP s hpc hoblP) rfl rfl
    set s1 := psSymCtrPre.res.st.toState s (psSymCtrPre.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 105) - 0x1000#64)) with hs1
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 115) := by
      simp only [hs1, SymState.toState_pc, psSymCtrPre.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 105)) (BitVec.ofNat 64 (4 * 10))
    have hs1_8 : s1.getReg .x8 = BitVec.ofNat 64 0 := by
      simp only [hs1, SymState.toState_getReg, psSymCtrPre.res, RegFile.get, E.eval, hx8]
    have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 (htMaxCtr 0) := by
      simp only [hs1, SymState.toState_getReg, psSymCtrPre.res, RegFile.get, E.eval, BinOp.eval, hx8, h6]
      rw [ctr_ro_addr (by decide : 0 < 4)]
      exact roData_htMaxCtr hro ⟨0, by decide⟩
    have hs1_11 : s1.getReg .x11 = BitVec.ofNat 64 (p.ctrsHt ⟨0, by decide⟩) := by
      simp only [hs1, SymState.toState_getReg, psSymCtrPre.res, RegFile.get, E.eval, BinOp.eval, hx8, h3]
      rw [ctr_in_addr (by decide : 0 < 4)]
      exact hctrs ⟨0, by decide⟩
    have hregsP : RegsPreserved psBodyClob s s1 := SymState.regsPreserved psPresCtrPre s _
    have hmemP : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemCtrPre s _
    have hs1_limbs : LimbsAt s1 ls := fun i hi => by
      have := hlimbs i hi; unfold MachineState.getWord32; simp only [hmemP]; exact this
    have hm0 := mulAdd_chunk_step hp 0 (by decide) hlen hof
    simp only [chunkRadices_ctr (by decide : 0 < 4), chunkDigits_ctr p (by decide : 0 < 4)] at hm0
    obtain ⟨hD_le, hd_lt32, _, hof'⟩ := hm0
    obtain ⟨t1, hma1, ht1pc, ht1_limbs, _, hregsM, hmemM⟩ :=
      ps_call_mulAddLimbs hcode hma 115 (by decide) 0xdb1ff0ef#32 (BitVec.ofNat 21 0x1ffdb0)
        rfl decode_jal_115 (by decide) s1 hs1pc (htMaxCtr 0) (p.ctrsHt ⟨0, by decide⟩) hD_le hd_lt32 ls hlen hok
        hs1_limbs hs1_10 hs1_11
    have hok' := (FracCodec.mulAddLimbs32_ok hD_le hok hd_lt32).1
    have hlen' : (FracCodec.mulAddLimbs32 (htMaxCtr 0) ls (p.ctrsHt ⟨0, by decide⟩)).1.length = N_LIMBS := by simp [hlen]
    have ht1_8 : t1.getReg .x8 = BitVec.ofNat 64 0 := by rw [hregsM .x8 (by decide), hs1_8]
    have hsubN : CodeAt image (base + BitVec.ofNat 64 (4 * 116)) psBlkCtrNext := ps_sub hcode 116 2 (by decide)
    have hstN : Steps image _ 2 2 _ := Steps.of_eq (symRun_reloc psSymCtrNext psIndepCtrNext hsubN t1 ht1pc trivial) rfl rfl
    set t := psSymCtrNext.res.st.toState t1 (psSymCtrNext.res.pc.eval t1 + (base + BitVec.ofNat 64 (4 * 116) - 0x1000#64)) with ht
    have htpc : t.pc = base + BitVec.ofNat 64 (4 * 118) := by
      have hm : (0#64 : Word) + 0xffffffffffffffff#64 = 0xffffffffffffffff#64 := rfl
      simp only [ht, SymState.toState_pc, psSymCtrNext.res, E.eval, BinOp.eval, CmpOp.eval, ht1_8, hm, slt_neg1_zero_true]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 116)) (BitVec.ofNat 64 (4 * 2))
    have hregsN : RegsPreserved psBodyClob t1 t := SymState.regsPreserved psPresCtrNext t1 _
    have hmemN : ∀ a, t.getMem a = t1.getMem a := SymState.memEq_of_nil psMemCtrNext t1 _
    have ht_limbs : LimbsAt t _ := fun i hi => by
      have := ht1_limbs i hi; unfold MachineState.getWord32; simp only [hmemN]; exact this
    have hof_small : FracCodec.ofLimbs (FracCodec.mulAddLimbs32 (htMaxCtr 0) ls (p.ctrsHt ⟨0, by decide⟩)).1 = smallOf p := by
      simpa [(encode_chunkDigits hp).2] using hof'
    exact ⟨t, _, Steps.of_eq ((hstP.trans hma1).trans hstN) (by omega) (by omega), htpc, hlen', hok', ht_limbs, hof_small,
      (hregsP.trans hregsM (fun _ h => h) ma_sub_body).trans hregsN (fun _ h => h) (fun _ h => h),
      fun wa hwa => by rw [hmemN wa, hmemM wa hwa, hmemP wa]⟩
  | succ rem ih =>
    intro l hsum hl4 ls s hpc hx8 hro hctrs hlen hok hlimbs hof
    have hl1 : l = rem + 1 := hsum
    have h6 : (6#64 : Word).toNat % 64 = 6 := rfl
    have h3 : (3#64 : Word).toNat % 64 = 3 := rfl
    have hsubP : CodeAt image (base + BitVec.ofNat 64 (4 * 105)) psBlkCtrPre := ps_sub hcode 105 10 (by decide)
    have hoblP : psSymCtrPre.res.obligs s := by
      simp only [Result.obligs, psSymCtrPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hx8, h6, h3]
      rw [ctr_ro_addr hl4, ctr_in_addr hl4]
      repeat' apply And.intro <;> first | exact ctr_ro_valid (l := l) hl4 | exact ctr_in_valid (l := l) hl4
    have hstP : Steps image _ 10 10 _ := Steps.of_eq (symRun_reloc psSymCtrPre psIndepCtrPre hsubP s hpc hoblP) rfl rfl
    set s1 := psSymCtrPre.res.st.toState s (psSymCtrPre.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 105) - 0x1000#64)) with hs1
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 115) := by
      simp only [hs1, SymState.toState_pc, psSymCtrPre.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 105)) (BitVec.ofNat 64 (4 * 10))
    have hs1_8 : s1.getReg .x8 = BitVec.ofNat 64 l := by
      simp only [hs1, SymState.toState_getReg, psSymCtrPre.res, RegFile.get, E.eval, hx8]
    have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 (htMaxCtr l) := by
      simp only [hs1, SymState.toState_getReg, psSymCtrPre.res, RegFile.get, E.eval, BinOp.eval, hx8, h6]
      rw [ctr_ro_addr hl4]
      exact roData_htMaxCtr hro ⟨l, hl4⟩
    have hs1_11 : s1.getReg .x11 = BitVec.ofNat 64 (p.ctrsHt ⟨l, hl4⟩) := by
      simp only [hs1, SymState.toState_getReg, psSymCtrPre.res, RegFile.get, E.eval, BinOp.eval, hx8, h3]
      rw [ctr_in_addr hl4]
      exact hctrs ⟨l, hl4⟩
    have hregsP : RegsPreserved psBodyClob s s1 := SymState.regsPreserved psPresCtrPre s _
    have hmemP : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemCtrPre s _
    have hs1_limbs : LimbsAt s1 ls := fun i hi => by
      have := hlimbs i hi; unfold MachineState.getWord32; simp only [hmemP]; exact this
    have hml := mulAdd_chunk_step hp l (by omega) hlen hof
    simp only [chunkRadices_ctr hl4, chunkDigits_ctr p hl4] at hml
    obtain ⟨hD_le, hd_lt32, _, hof'⟩ := hml
    obtain ⟨t1, hma1, ht1pc, ht1_limbs, _, hregsM, hmemM⟩ :=
      ps_call_mulAddLimbs hcode hma 115 (by decide) 0xdb1ff0ef#32 (BitVec.ofNat 21 0x1ffdb0)
        rfl decode_jal_115 (by decide) s1 hs1pc (htMaxCtr l) (p.ctrsHt ⟨l, hl4⟩) hD_le hd_lt32 ls hlen hok
        hs1_limbs hs1_10 hs1_11
    have hok' := (FracCodec.mulAddLimbs32_ok hD_le hok hd_lt32).1
    have hlen' : (FracCodec.mulAddLimbs32 (htMaxCtr l) ls (p.ctrsHt ⟨l, hl4⟩)).1.length = N_LIMBS := by simp [hlen]
    have ht1_8 : t1.getReg .x8 = BitVec.ofNat 64 l := by rw [hregsM .x8 (by decide), hs1_8]
    have hsubN : CodeAt image (base + BitVec.ofNat 64 (4 * 116)) psBlkCtrNext := ps_sub hcode 116 2 (by decide)
    have hstN : Steps image _ 2 2 _ := Steps.of_eq (symRun_reloc psSymCtrNext psIndepCtrNext hsubN t1 ht1pc trivial) rfl rfl
    set s2 := psSymCtrNext.res.st.toState t1 (psSymCtrNext.res.pc.eval t1 + (base + BitVec.ofNat 64 (4 * 116) - 0x1000#64)) with hs2
    have hdec_l : BitVec.ofNat 64 l + 0xffffffffffffffff#64 = BitVec.ofNat 64 rem := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 105) := by
      simp only [hs2, SymState.toState_pc, psSymCtrNext.res, E.eval, BinOp.eval, CmpOp.eval, ht1_8, hdec_l,
        slt_ofNat_zero_false (by omega : rem < 2 ^ 63)]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 116)) 0xffffffffffffffd4#64
    have hs2_8 : s2.getReg .x8 = BitVec.ofNat 64 rem := by
      simp only [hs2, SymState.toState_getReg, psSymCtrNext.res, RegFile.get, E.eval, BinOp.eval, ht1_8, hdec_l]
    have hregsN : RegsPreserved psBodyClob t1 s2 := SymState.regsPreserved psPresCtrNext t1 _
    have hmemN : ∀ a, s2.getMem a = t1.getMem a := SymState.memEq_of_nil psMemCtrNext t1 _
    have hs2_limbs : LimbsAt s2 _ := fun i hi => by
      have := ht1_limbs i hi; unfold MachineState.getWord32; simp only [hmemN]; exact this
    have hmem_head : MemEqOutside packBodyRanges s s2 :=
      memEq_of_limbs (fun wa hwa => by rw [hmemN wa, hmemM wa hwa, hmemP wa])
    have hs2_ro := memEq_roData hmem_head hro
    have hs2_ctrs := memEq_ctrsAt hmem_head hctrs
    have hof'' : FracCodec.ofLimbs (FracCodec.mulAddLimbs32 (htMaxCtr l) ls (p.ctrsHt ⟨l, hl4⟩)).1 =
        FracCodec.encode (chunkRadices.drop (rem + 1)) ((chunkDigits p).drop (rem + 1)) := by
      simpa [hl1] using hof'
    obtain ⟨t, ls', htail, htpc, hlen_t, hok_t, ht_limbs, ht_small, hregsTail, hmemTail⟩ :=
      ih rem rfl (by omega) _ s2 hs2pc hs2_8 hs2_ro hs2_ctrs hlen' hok' hs2_limbs hof''
    exact ⟨t, ls', Steps.of_eq (((hstP.trans hma1).trans hstN).trans htail) (by omega) (by omega),
      htpc, hlen_t, hok_t, ht_limbs, ht_small,
      ((hregsP.trans hregsM (fun _ h => h) ma_sub_body).trans hregsN (fun _ h => h) (fun _ h => h)).trans
        hregsTail (fun _ h => h) (fun _ h => h),
      fun wa hwa => by rw [hmemTail wa hwa, hmemN wa, hmemM wa hwa, hmemP wa]⟩

private theorem ps_ctr {image : Image} {base : Word}
    (hcode : CodeAt image base packSigCode)
    (hma : CodeAt image (base - 0x84#64) mulAddLimbsCode)
    (p : ParsedSig) (hp : Encodable p) (ls : List Nat)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 104))
    (hro : RoDataAt s) (hctrs : CtrsAt s p.ctrsHt)
    (hlen : ls.length = N_LIMBS) (hok : FracCodec.LimbsOK ls) (hlimbs : LimbsAt s ls)
    (hof : FracCodec.ofLimbs ls =
      FracCodec.encode (chunkRadices.drop 4) ((chunkDigits p).drop 4)) :
    ∃ t : MachineState, ∃ ls', Steps image s 1109 1553 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 118) ∧
      ls'.length = N_LIMBS ∧ FracCodec.LimbsOK ls' ∧ LimbsAt t ls' ∧
      FracCodec.ofLimbs ls' = smallOf p ∧
      RegsPreserved psBodyClob s t ∧
      (∀ wa : Word, (wa.toNat < 0x1600 ∨ 0x1700 ≤ wa.toNat) → t.getMem wa = s.getMem wa) := by
  have hsubI : CodeAt image (base + BitVec.ofNat 64 (4 * 104)) psBlkCtrInit := ps_sub hcode 104 1 (by decide)
  have hstI : Steps image _ 1 1 _ := Steps.of_eq (symRun_reloc psSymCtrInit psIndepCtrInit hsubI s hpc trivial) rfl rfl
  set s1 := psSymCtrInit.res.st.toState s (psSymCtrInit.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 104) - 0x1000#64)) with hs1
  have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 105) := by
    simp only [hs1, SymState.toState_pc, psSymCtrInit.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 104)) (BitVec.ofNat 64 (4 * 1))
  have hs1_8 : s1.getReg .x8 = BitVec.ofNat 64 3 := by
    simp only [hs1, SymState.toState_getReg, psSymCtrInit.res, RegFile.get, E.eval]
  have hregsI : RegsPreserved psBodyClob s s1 := SymState.regsPreserved psPresCtrInit s _
  have hmemI : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemCtrInit s _
  have hs1_limbs : LimbsAt s1 ls := fun i hi => by
    have := hlimbs i hi; unfold MachineState.getWord32; simp only [hmemI]; exact this
  obtain ⟨t, ls', hloop, htpc, hlen', hok', ht_limbs, ht_small, hregsLoop, hmemLoop⟩ :=
    ps_ctr_loop hcode hma p hp 3 3 rfl (by decide) ls s1 hs1pc hs1_8
      (memEq_roData (fun _ _ => hmemI _) hro) (memEq_ctrsAt (fun _ _ => hmemI _) hctrs)
      hlen hok hs1_limbs hof
  exact ⟨t, ls', Steps.of_eq (hstI.trans hloop) (by omega) (by omega), htpc, hlen', hok', ht_limbs, ht_small,
    hregsI.trans hregsLoop (fun _ h => h) (fun _ h => h),
    fun wa hwa => by rw [hmemLoop wa hwa, hmemI wa]⟩

private theorem bv32_zeroExtend_eq_ofNat {w : BitVec 32} {v : Nat} (hv : w.toNat = v) :
    w.zeroExtend 64 = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq
  have hvlt : v < 2 ^ 64 := lt_trans (hv ▸ w.isLt) (by decide)
  change (BitVec.setWidth 64 w).toNat = (BitVec.ofNat 64 v).toNat
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans w.isLt (by decide)),
    Nat.mod_eq_of_lt hvlt, hv]

private theorem sigBit_small {p : ParsedSig} {b : Nat} (hb : b < 1161) :
    sigBit p b = (smallOf p).testBit b := by
  unfold sigBit; rw [if_pos hb]

private theorem ps_wlimbs_loop {image : Image} {base : Word}
    (hcode : CodeAt image base packSigCode)
    (hpb : CodeAt image (base - 0x54#64) putBitsCode)
    (p : ParsedSig) (hp : Encodable p) (ls : List Nat)
    (hlen : ls.length = N_LIMBS) (hok : FracCodec.LimbsOK ls) (hof : FracCodec.ofLimbs ls = smallOf p) :
    ∀ (rem i : Nat) (_hsum : i + (rem + 1) = 36) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 121) →
      s.getReg .x8 = BitVec.ofNat 64 i →
      s.getReg .x9 = BitVec.ofNat 64 (32 * i) →
      s.getReg .x18 = BitVec.ofNat 64 36 →
      LimbsAt s ls →
      (∀ b < 32 * i, SigBit s b = sigBit p b) →
      (∀ b, 32 * i ≤ b → b < 8 * S_BYTES → SigBit s b = false) →
      ∃ t : MachineState, ∃ k, k ≤ 32 * (rem + 1) ∧ Steps image s k k t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 132) ∧
        t.getReg .x9 = BitVec.ofNat 64 1152 ∧
        (∀ b < 1152, SigBit t b = sigBit p b) ∧
        (∀ b, 1152 ≤ b → b < 8 * S_BYTES → SigBit t b = false) ∧
        RegsPreserved psBodyClob s t ∧
        MemEqOutside [(0x50, 0xb80)] s t := by
  intro rem
  induction rem with
  | zero =>
    intro i hsum s hpc hx8 hx9 hx18 hlimbs hlo hzero
    have hi : i = 35 := by omega
    subst hi
    have h2 : (2#64 : Word).toNat % 64 = 2 := rfl
    have hsub0 : CodeAt image (base + BitVec.ofNat 64 (4 * 121)) psBlkWL0 := ps_sub hcode 121 4 (by decide)
    have hst0 : Steps image _ 4 4 _ := Steps.of_eq (symRun_reloc psSymWL0 psIndepWL0 hsub0 s hpc trivial) rfl rfl
    set s1 := psSymWL0.res.st.toState s (psSymWL0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 121) - 0x1000#64)) with hs1
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 125) := by
      simp only [hs1, SymState.toState_pc, psSymWL0.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 121)) (BitVec.ofNat 64 (4 * 4))
    have hs1_5 : s1.getReg .x5 = limbA 35 := by
      simp only [hs1, SymState.toState_getReg, psSymWL0.res, RegFile.get, E.eval, BinOp.eval, hx8, h2]
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, bv_ofNat_shl, limbA_toNat (by decide)]; simp
    have hs1_8 : s1.getReg .x8 = BitVec.ofNat 64 35 := by
      simp only [hs1, SymState.toState_getReg, psSymWL0.res, RegFile.get, E.eval, hx8]
    have hs1_9 : s1.getReg .x9 = BitVec.ofNat 64 (32 * 35) := by
      simp only [hs1, SymState.toState_getReg, psSymWL0.res, RegFile.get, E.eval, hx9]
    have hs1_18 : s1.getReg .x18 = BitVec.ofNat 64 36 := by
      simp only [hs1, SymState.toState_getReg, psSymWL0.res, RegFile.get, E.eval, hx18]
    have hregs0 : RegsPreserved psBodyClob s s1 := SymState.regsPreserved psPresWL0 s _
    have hmem0 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemWL0 s _
    have hlwu_f : fetch image s1 = some (.base (.LWU .x12 .x5 0#12)) := by
      rw [CodeAt.fetch_at hcode 125 0x0002e603#32 rfl s1 hs1pc, decode_lwu_a2_t0]
    have hlwu_v : accessValid (s1.getReg .x5 + signExtend12 0#12) 4 = true := by
      rw [hs1_5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]; exact limbA_valid (by decide)
    have hst1 := Steps.of_lwu hlwu_f hlwu_v
    set s2 := (s1.setReg .x12 ((s1.getWord32 (s1.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (s1.pc + 4#64) with hs2
    have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 126) := by
      simp only [hs2, hs1pc, BitVec.add_assoc]; rfl
    have hs2_8 : s2.getReg .x8 = BitVec.ofNat 64 35 := by
      rw [hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s1 .x12 .x8 _ (by decide), hs1_8]
    have hs2_9 : s2.getReg .x9 = BitVec.ofNat 64 (32 * 35) := by
      rw [hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s1 .x12 .x9 _ (by decide), hs1_9]
    have hs2_18 : s2.getReg .x18 = BitVec.ofNat 64 36 := by
      rw [hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s1 .x12 .x18 _ (by decide), hs1_18]
    have hs2_12 : s2.getReg .x12 = BitVec.ofNat 64 (ls.getD 35 0) := by
      rw [hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq, hs1_5,
        show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      · exact bv32_zeroExtend_eq_ofNat (by
          have := hlimbs 35 (by unfold N_LIMBS SMALL_LIMBS; decide)
          unfold MachineState.getWord32 at this ⊢; simp only [hmem0]; exact this)
      · decide
    have hregs1 : RegsPreserved psBodyClob s1 s2 := fun r hr => by
      simp only [hs2, MachineState.getReg_setPC]
      exact MachineState.getReg_setReg_ne s1 .x12 r _ (fun h => hr (by simp [psBodyClob, h]))
    have hmem1 : ∀ a, s2.getMem a = s1.getMem a := fun _ => rfl
    have hsub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 126)) psBlkWL1 := ps_sub hcode 126 2 (by decide)
    have hst2 : Steps image _ 2 2 _ := Steps.of_eq (symRun_reloc psSymWL1 psIndepWL1 hsub1 s2 hs2pc trivial) rfl rfl
    set s3 := psSymWL1.res.st.toState s2 (psSymWL1.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 126) - 0x1000#64)) with hs3
    have hs3pc : s3.pc = base + BitVec.ofNat 64 (4 * 128) := by
      simp only [hs3, SymState.toState_pc, psSymWL1.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 126)) (BitVec.ofNat 64 (4 * 2))
    have hs3_8 : s3.getReg .x8 = BitVec.ofNat 64 35 := by
      simp only [hs3, SymState.toState_getReg, psSymWL1.res, RegFile.get, E.eval, hs2_8]
    have hs3_9 : s3.getReg .x9 = BitVec.ofNat 64 (32 * 35) := by
      simp only [hs3, SymState.toState_getReg, psSymWL1.res, RegFile.get, E.eval, hs2_9]
    have hs3_10 : s3.getReg .x10 = BitVec.ofNat 64 (32 * 35) := by
      simp only [hs3, SymState.toState_getReg, psSymWL1.res, RegFile.get, E.eval, hs2_9]
    have hs3_11 : s3.getReg .x11 = BitVec.ofNat 64 32 := by
      simp only [hs3, SymState.toState_getReg, psSymWL1.res, RegFile.get, E.eval]
    have hs3_12 : s3.getReg .x12 = BitVec.ofNat 64 (ls.getD 35 0) := by
      simp only [hs3, SymState.toState_getReg, psSymWL1.res, RegFile.get, E.eval, hs2_12]
    have hs3_18 : s3.getReg .x18 = BitVec.ofNat 64 36 := by
      simp only [hs3, SymState.toState_getReg, psSymWL1.res, RegFile.get, E.eval, hs2_18]
    have hregs2 : RegsPreserved psBodyClob s2 s3 := SymState.regsPreserved psPresWL1 s2 _
    have hmem2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil psMemWL1 s2 _
    have hs3_sig : ∀ b, SigBit s3 b = SigBit s b := fun b => by unfold SigBit; rw [hmem2, hmem1, hmem0]
    have hv_bits : ∀ j < 32, (BitVec.ofNat 64 (ls.getD 35 0)).getLsbD j = sigBit p (32 * 35 + j) := by
      intro j hj
      rw [testBit_smallOf_eq hp hlen hok hof (by decide : 35 < 37) (by simp only [show 35 < 36 by decide, ↓reduceIte]; exact hj),
        sigBit_small (by omega)]
    obtain ⟨t1, k1, hk1, hpb1, ht1pc, ht1_lo, ht1_zero, hmemPb, hregsPb⟩ :=
      ps_call_putBits hcode hpb 128 (by decide) 0xdadff0ef#32 (BitVec.ofNat 21 0x1ffdac)
        rfl decode_jal_128 (by decide) s3 hs3pc (32 * 35) 32 (BitVec.ofNat 64 (ls.getD 35 0))
        (by decide) (by decide) (by decide) hs3_10 hs3_11 hs3_12 p
        (fun b hb => by rw [hs3_sig]; exact hlo b hb)
        (fun b hb1 hb2 => by rw [hs3_sig]; exact hzero b hb1 hb2) hv_bits
    have ht1_8 : t1.getReg .x8 = BitVec.ofNat 64 35 := by rw [hregsPb .x8 (by decide), hs3_8]
    have ht1_9 : t1.getReg .x9 = BitVec.ofNat 64 (32 * 35) := by rw [hregsPb .x9 (by decide), hs3_9]
    have ht1_18 : t1.getReg .x18 = BitVec.ofNat 64 36 := by rw [hregsPb .x18 (by decide), hs3_18]
    have hsubN : CodeAt image (base + BitVec.ofNat 64 (4 * 129)) psBlkWLNext := ps_sub hcode 129 3 (by decide)
    have hstN : Steps image _ 3 3 _ := Steps.of_eq (symRun_reloc psSymWLNext psIndepWLNext hsubN t1 ht1pc trivial) rfl rfl
    set t := psSymWLNext.res.st.toState t1 (psSymWLNext.res.pc.eval t1 + (base + BitVec.ofNat 64 (4 * 129) - 0x1000#64)) with ht
    have htpc : t.pc = base + BitVec.ofNat 64 (4 * 132) := by
      have hm : (35#64 : Word) + 1#64 = 36#64 := rfl
      have hu : BitVec.ult 36#64 36#64 = false := rfl
      simp only [ht, SymState.toState_pc, psSymWLNext.res, E.eval, BinOp.eval, CmpOp.eval, ht1_8, ht1_18, hm, hu]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 129)) (BitVec.ofNat 64 (4 * 3))
    have ht9 : t.getReg .x9 = BitVec.ofNat 64 1152 := by
      simp only [ht, SymState.toState_getReg, psSymWLNext.res, RegFile.get, E.eval, BinOp.eval, ht1_9]; rfl
    have hregsN : RegsPreserved psBodyClob t1 t := SymState.regsPreserved psPresWLNext t1 _
    have hmemN : ∀ a, t.getMem a = t1.getMem a := SymState.memEq_of_nil psMemWLNext t1 _
    have ht_sig : ∀ b, SigBit t b = SigBit t1 b := fun b => by unfold SigBit; rw [hmemN]
    exact ⟨t, 4 + 1 + 2 + k1 + 3, by omega,
      Steps.of_eq ((((hst0.trans hst1).trans hst2).trans hpb1).trans hstN) (by omega) (by omega),
      htpc, ht9,
      fun b hb => by rw [ht_sig]; exact ht1_lo b (by omega),
      fun b hb1 hb2 => by rw [ht_sig]; exact ht1_zero b (by omega) hb2,
      (((hregs0.trans hregs1 (fun _ h => h) (fun _ h => h)).trans hregs2 (fun _ h => h) (fun _ h => h)).trans
        hregsPb (fun _ h => h) pb_sub_body).trans hregsN (fun _ h => h) (fun _ h => h),
      fun a ha => by rw [hmemN a, hmemPb a ha, hmem2 a, hmem1 a, hmem0 a]⟩
  | succ rem ih =>
    intro i hsum s hpc hx8 hx9 hx18 hlimbs hlo hzero
    have hi35 : i < 35 := by omega
    have h2 : (2#64 : Word).toNat % 64 = 2 := rfl
    have hsub0 : CodeAt image (base + BitVec.ofNat 64 (4 * 121)) psBlkWL0 := ps_sub hcode 121 4 (by decide)
    have hst0 : Steps image _ 4 4 _ := Steps.of_eq (symRun_reloc psSymWL0 psIndepWL0 hsub0 s hpc trivial) rfl rfl
    set s1 := psSymWL0.res.st.toState s (psSymWL0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 121) - 0x1000#64)) with hs1
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 125) := by
      simp only [hs1, SymState.toState_pc, psSymWL0.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 121)) (BitVec.ofNat 64 (4 * 4))
    have hs1_5 : s1.getReg .x5 = limbA i := by
      simp only [hs1, SymState.toState_getReg, psSymWL0.res, RegFile.get, E.eval, BinOp.eval, hx8, h2]
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, bv_ofNat_shl, limbA_toNat (by omega)]; simp; omega
    have hs1_8 : s1.getReg .x8 = BitVec.ofNat 64 i := by
      simp only [hs1, SymState.toState_getReg, psSymWL0.res, RegFile.get, E.eval, hx8]
    have hs1_9 : s1.getReg .x9 = BitVec.ofNat 64 (32 * i) := by
      simp only [hs1, SymState.toState_getReg, psSymWL0.res, RegFile.get, E.eval, hx9]
    have hs1_18 : s1.getReg .x18 = BitVec.ofNat 64 36 := by
      simp only [hs1, SymState.toState_getReg, psSymWL0.res, RegFile.get, E.eval, hx18]
    have hregs0 : RegsPreserved psBodyClob s s1 := SymState.regsPreserved psPresWL0 s _
    have hmem0 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemWL0 s _
    have hlwu_f : fetch image s1 = some (.base (.LWU .x12 .x5 0#12)) := by
      rw [CodeAt.fetch_at hcode 125 0x0002e603#32 rfl s1 hs1pc, decode_lwu_a2_t0]
    have hlwu_v : accessValid (s1.getReg .x5 + signExtend12 0#12) 4 = true := by
      rw [hs1_5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]; exact limbA_valid (by omega)
    have hst1 := Steps.of_lwu hlwu_f hlwu_v
    set s2 := (s1.setReg .x12 ((s1.getWord32 (s1.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (s1.pc + 4#64) with hs2
    have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 126) := by
      simp only [hs2, hs1pc, BitVec.add_assoc]; rfl
    have hs2_8 : s2.getReg .x8 = BitVec.ofNat 64 i := by
      rw [hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s1 .x12 .x8 _ (by decide), hs1_8]
    have hs2_9 : s2.getReg .x9 = BitVec.ofNat 64 (32 * i) := by
      rw [hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s1 .x12 .x9 _ (by decide), hs1_9]
    have hs2_18 : s2.getReg .x18 = BitVec.ofNat 64 36 := by
      rw [hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s1 .x12 .x18 _ (by decide), hs1_18]
    have hs2_12 : s2.getReg .x12 = BitVec.ofNat 64 (ls.getD i 0) := by
      rw [hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq, hs1_5,
        show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      · exact bv32_zeroExtend_eq_ofNat (by
          have := hlimbs i (by unfold N_LIMBS SMALL_LIMBS; omega)
          unfold MachineState.getWord32 at this ⊢; simp only [hmem0]; exact this)
      · decide
    have hregs1 : RegsPreserved psBodyClob s1 s2 := fun r hr => by
      simp only [hs2, MachineState.getReg_setPC]
      exact MachineState.getReg_setReg_ne s1 .x12 r _ (fun h => hr (by simp [psBodyClob, h]))
    have hmem1 : ∀ a, s2.getMem a = s1.getMem a := fun _ => rfl
    have hsub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 126)) psBlkWL1 := ps_sub hcode 126 2 (by decide)
    have hst2 : Steps image _ 2 2 _ := Steps.of_eq (symRun_reloc psSymWL1 psIndepWL1 hsub1 s2 hs2pc trivial) rfl rfl
    set s3 := psSymWL1.res.st.toState s2 (psSymWL1.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 126) - 0x1000#64)) with hs3
    have hs3pc : s3.pc = base + BitVec.ofNat 64 (4 * 128) := by
      simp only [hs3, SymState.toState_pc, psSymWL1.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 126)) (BitVec.ofNat 64 (4 * 2))
    have hs3_8 : s3.getReg .x8 = BitVec.ofNat 64 i := by
      simp only [hs3, SymState.toState_getReg, psSymWL1.res, RegFile.get, E.eval, hs2_8]
    have hs3_9 : s3.getReg .x9 = BitVec.ofNat 64 (32 * i) := by
      simp only [hs3, SymState.toState_getReg, psSymWL1.res, RegFile.get, E.eval, hs2_9]
    have hs3_10 : s3.getReg .x10 = BitVec.ofNat 64 (32 * i) := by
      simp only [hs3, SymState.toState_getReg, psSymWL1.res, RegFile.get, E.eval, hs2_9]
    have hs3_11 : s3.getReg .x11 = BitVec.ofNat 64 32 := by
      simp only [hs3, SymState.toState_getReg, psSymWL1.res, RegFile.get, E.eval]
    have hs3_12 : s3.getReg .x12 = BitVec.ofNat 64 (ls.getD i 0) := by
      simp only [hs3, SymState.toState_getReg, psSymWL1.res, RegFile.get, E.eval, hs2_12]
    have hs3_18 : s3.getReg .x18 = BitVec.ofNat 64 36 := by
      simp only [hs3, SymState.toState_getReg, psSymWL1.res, RegFile.get, E.eval, hs2_18]
    have hregs2 : RegsPreserved psBodyClob s2 s3 := SymState.regsPreserved psPresWL1 s2 _
    have hmem2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil psMemWL1 s2 _
    have hs3_sig : ∀ b, SigBit s3 b = SigBit s b := fun b => by unfold SigBit; rw [hmem2, hmem1, hmem0]
    have hv_bits : ∀ j < 32, (BitVec.ofNat 64 (ls.getD i 0)).getLsbD j = sigBit p (32 * i + j) := by
      intro j hj
      rw [testBit_smallOf_eq hp hlen hok hof (by omega : i < 37) (by simp only [show i < 36 by omega, ↓reduceIte]; exact hj),
        sigBit_small (by omega)]
    obtain ⟨t1, k1, hk1, hpb1, ht1pc, ht1_lo, ht1_zero, hmemPb, hregsPb⟩ :=
      ps_call_putBits hcode hpb 128 (by decide) 0xdadff0ef#32 (BitVec.ofNat 21 0x1ffdac)
        rfl decode_jal_128 (by decide) s3 hs3pc (32 * i) 32 (BitVec.ofNat 64 (ls.getD i 0))
        (by omega) (by decide) (by decide) hs3_10 hs3_11 hs3_12 p
        (fun b hb => by rw [hs3_sig]; exact hlo b hb)
        (fun b hb1 hb2 => by rw [hs3_sig]; exact hzero b hb1 hb2) hv_bits
    have ht1_8 : t1.getReg .x8 = BitVec.ofNat 64 i := by rw [hregsPb .x8 (by decide), hs3_8]
    have ht1_9 : t1.getReg .x9 = BitVec.ofNat 64 (32 * i) := by rw [hregsPb .x9 (by decide), hs3_9]
    have ht1_18 : t1.getReg .x18 = BitVec.ofNat 64 36 := by rw [hregsPb .x18 (by decide), hs3_18]
    have hsubN : CodeAt image (base + BitVec.ofNat 64 (4 * 129)) psBlkWLNext := ps_sub hcode 129 3 (by decide)
    have hstN : Steps image _ 3 3 _ := Steps.of_eq (symRun_reloc psSymWLNext psIndepWLNext hsubN t1 ht1pc trivial) rfl rfl
    set s4 := psSymWLNext.res.st.toState t1 (psSymWLNext.res.pc.eval t1 + (base + BitVec.ofNat 64 (4 * 129) - 0x1000#64)) with hs4
    have hs4pc : s4.pc = base + BitVec.ofNat 64 (4 * 121) := by
      have hlt36 : BitVec.ult (BitVec.ofNat 64 i + 1#64) (BitVec.ofNat 64 36) = true := by
        rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, bv_ult_ofNat (by omega) (by decide)]
        exact decide_eq_true (by omega)
      simp only [hs4, SymState.toState_pc, psSymWLNext.res, E.eval, BinOp.eval, CmpOp.eval, ht1_8, ht1_18, hlt36]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 129)) 0xffffffffffffffe0#64
    have hs4_8 : s4.getReg .x8 = BitVec.ofNat 64 (i + 1) := by
      simp only [hs4, SymState.toState_getReg, psSymWLNext.res, RegFile.get, E.eval, BinOp.eval, ht1_8, bv_ofNat_add]
    have hs4_9 : s4.getReg .x9 = BitVec.ofNat 64 (32 * (i + 1)) := by
      simp only [hs4, SymState.toState_getReg, psSymWLNext.res, RegFile.get, E.eval, BinOp.eval, ht1_9, bv_ofNat_add]
      congr 1
    have hs4_18 : s4.getReg .x18 = BitVec.ofNat 64 36 := by
      simp only [hs4, SymState.toState_getReg, psSymWLNext.res, RegFile.get, E.eval, ht1_18]
    have hregsN : RegsPreserved psBodyClob t1 s4 := SymState.regsPreserved psPresWLNext t1 _
    have hmemN : ∀ a, s4.getMem a = t1.getMem a := SymState.memEq_of_nil psMemWLNext t1 _
    have hs4_sig : ∀ b, SigBit s4 b = SigBit t1 b := fun b => by unfold SigBit; rw [hmemN]
    have hs4_limbs : LimbsAt s4 ls :=
      limbsAt_of_sigOnly_memEq (fun a ha => by rw [hmemN a, hmemPb a ha, hmem2 a, hmem1 a, hmem0 a]) hlimbs
    obtain ⟨t, ktail, hktail, hstTail, htpc, ht9, ht_lo, ht_zero, hregsTail, hmemTail⟩ :=
      ih (i + 1) (by omega) s4 hs4pc hs4_8 hs4_9 hs4_18 hs4_limbs
        (fun b hb => by rw [hs4_sig]; exact ht1_lo b (by omega))
        (fun b hb1 hb2 => by rw [hs4_sig]; exact ht1_zero b (by omega) hb2)
    exact ⟨t, 4 + 1 + 2 + k1 + 3 + ktail, by omega,
      Steps.of_eq (((((hst0.trans hst1).trans hst2).trans hpb1).trans hstN).trans hstTail) (by omega) (by omega),
      htpc, ht9, ht_lo, ht_zero,
      ((((hregs0.trans hregs1 (fun _ h => h) (fun _ h => h)).trans hregs2 (fun _ h => h) (fun _ h => h)).trans
        hregsPb (fun _ h => h) pb_sub_body).trans hregsN (fun _ h => h) (fun _ h => h)).trans
        hregsTail (fun _ h => h) (fun _ h => h),
      fun a ha => by rw [hmemTail a ha, hmemN a, hmemPb a ha, hmem2 a, hmem1 a, hmem0 a]⟩

private theorem ps_wtop {image : Image} {base : Word}
    (hcode : CodeAt image base packSigCode)
    (hpb : CodeAt image (base - 0x54#64) putBitsCode)
    (p : ParsedSig) (hp : Encodable p) (ls : List Nat)
    (hlen : ls.length = N_LIMBS) (hok : FracCodec.LimbsOK ls) (hof : FracCodec.ofLimbs ls = smallOf p)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 132))
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 1152) (hlimbs : LimbsAt s ls)
    (hlo : ∀ b < 1152, SigBit s b = sigBit p b)
    (hzero : ∀ b, 1152 ≤ b → b < 8 * S_BYTES → SigBit s b = false) :
    ∃ t : MachineState, ∃ k, k ≤ 27 ∧ Steps image s k k t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 138) ∧
      t.getReg .x9 = BitVec.ofNat 64 1152 ∧
      (∀ b < 1161, SigBit t b = sigBit p b) ∧
      (∀ b, 1161 ≤ b → b < 8 * S_BYTES → SigBit t b = false) ∧
      RegsPreserved psBodyClob s t ∧
      MemEqOutside [(0x50, 0xb80)] s t := by
  have hsub0 : CodeAt image (base + BitVec.ofNat 64 (4 * 132)) psBlkWTop0 := ps_sub hcode 132 2 (by decide)
  have hst0 : Steps image _ 2 2 _ := Steps.of_eq (symRun_reloc psSymWTop0 psIndepWTop0 hsub0 s hpc trivial) rfl rfl
  set s1 := psSymWTop0.res.st.toState s (psSymWTop0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 132) - 0x1000#64)) with hs1
  have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 134) := by
    simp only [hs1, SymState.toState_pc, psSymWTop0.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 132)) (BitVec.ofNat 64 (4 * 2))
  have hs1_5 : s1.getReg .x5 = limbA 36 := by
    simp only [hs1, SymState.toState_getReg, psSymWTop0.res, RegFile.get, E.eval]; rfl
  have hs1_9 : s1.getReg .x9 = BitVec.ofNat 64 1152 := by
    simp only [hs1, SymState.toState_getReg, psSymWTop0.res, RegFile.get, E.eval, hx9]
  have hregs0 : RegsPreserved psBodyClob s s1 := SymState.regsPreserved psPresWTop0 s _
  have hmem0 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemWTop0 s _
  have hlwu_f : fetch image s1 = some (.base (.LWU .x12 .x5 0#12)) := by
    rw [CodeAt.fetch_at hcode 134 0x0002e603#32 rfl s1 hs1pc, decode_lwu_a2_t0]
  have hlwu_v : accessValid (s1.getReg .x5 + signExtend12 0#12) 4 = true := by
    rw [hs1_5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]; exact limbA_valid (by decide)
  have hst1 := Steps.of_lwu hlwu_f hlwu_v
  set s2 := (s1.setReg .x12 ((s1.getWord32 (s1.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (s1.pc + 4#64) with hs2
  have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 135) := by
    simp only [hs2, hs1pc, BitVec.add_assoc]; rfl
  have hs2_9 : s2.getReg .x9 = BitVec.ofNat 64 1152 := by
    rw [hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s1 .x12 .x9 _ (by decide), hs1_9]
  have hs2_12 : s2.getReg .x12 = BitVec.ofNat 64 (ls.getD 36 0) := by
    rw [hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq, hs1_5,
      show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    · exact bv32_zeroExtend_eq_ofNat (by
        have := hlimbs 36 (by unfold N_LIMBS SMALL_LIMBS; decide)
        unfold MachineState.getWord32 at this ⊢; simp only [hmem0]; exact this)
    · decide
  have hregs1 : RegsPreserved psBodyClob s1 s2 := fun r hr => by
    have hne : r ≠ .x12 := fun h => hr (by subst h; decide)
    simp only [hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s1 .x12 r _ hne.symm]
  have hmem1 : ∀ a, s2.getMem a = s1.getMem a := fun _ => rfl
  have hsub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 135)) psBlkWTop1 := ps_sub hcode 135 2 (by decide)
  have hst2 : Steps image _ 2 2 _ := Steps.of_eq (symRun_reloc psSymWTop1 psIndepWTop1 hsub1 s2 hs2pc trivial) rfl rfl
  set s3 := psSymWTop1.res.st.toState s2 (psSymWTop1.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 135) - 0x1000#64)) with hs3
  have hs3pc : s3.pc = base + BitVec.ofNat 64 (4 * 137) := by
    simp only [hs3, SymState.toState_pc, psSymWTop1.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 135)) (BitVec.ofNat 64 (4 * 2))
  have hs3_9 : s3.getReg .x9 = BitVec.ofNat 64 1152 := by
    simp only [hs3, SymState.toState_getReg, psSymWTop1.res, RegFile.get, E.eval, hs2_9]
  have hs3_10 : s3.getReg .x10 = BitVec.ofNat 64 1152 := by
    simp only [hs3, SymState.toState_getReg, psSymWTop1.res, RegFile.get, E.eval, hs2_9]
  have hs3_11 : s3.getReg .x11 = BitVec.ofNat 64 9 := by
    simp only [hs3, SymState.toState_getReg, psSymWTop1.res, RegFile.get, E.eval]
  have hs3_12 : s3.getReg .x12 = BitVec.ofNat 64 (ls.getD 36 0) := by
    simp only [hs3, SymState.toState_getReg, psSymWTop1.res, RegFile.get, E.eval, hs2_12]
  have hregs2 : RegsPreserved psBodyClob s2 s3 := SymState.regsPreserved psPresWTop1 s2 _
  have hmem2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil psMemWTop1 s2 _
  have hs3_sig : ∀ b, SigBit s3 b = SigBit s b := fun b => by unfold SigBit; rw [hmem2, hmem1, hmem0]
  have hv_bits : ∀ j < 9, (BitVec.ofNat 64 (ls.getD 36 0)).getLsbD j = sigBit p (1152 + j) := by
    intro j hj
    rw [testBit_smallOf_eq hp hlen hok hof (by decide : 36 < 37) (by simp only [show ¬ 36 < 36 by decide, ↓reduceIte]; exact hj),
      sigBit_small (by omega)]
  obtain ⟨t, k1, hk1, hpb1, htpc, ht_lo, ht_zero, hmemPb, hregsPb⟩ :=
    ps_call_putBits hcode hpb 137 (by decide) 0xd89ff0ef#32 (BitVec.ofNat 21 0x1ffd88)
      rfl decode_jal_137 (by decide) s3 hs3pc 1152 9 (BitVec.ofNat 64 (ls.getD 36 0))
      (by decide) (by decide) (by decide) hs3_10 hs3_11 hs3_12 p
      (fun b hb => by rw [hs3_sig]; exact hlo b hb)
      (fun b hb1 hb2 => by rw [hs3_sig]; exact hzero b hb1 hb2) hv_bits
  exact ⟨t, 2 + 1 + 2 + k1, by omega,
    Steps.of_eq (((hst0.trans hst1).trans hst2).trans hpb1) (by omega) (by omega),
    htpc, by rw [hregsPb .x9 (by decide), hs3_9], ht_lo, ht_zero,
    ((hregs0.trans hregs1 (fun _ h => h) (fun _ h => h)).trans hregs2 (fun _ h => h) (fun _ h => h)).trans
      hregsPb (fun _ h => h) pb_sub_body,
    fun a ha => by rw [hmemPb a ha, hmem2 a, hmem1 a, hmem0 a]⟩

private theorem nodeLo0_getLsbD (x : Node) {j : Nat} (hj : j < 64) :
    (nodeLo0 x).getLsbD j = x.getLsbD j := by
  rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat, nodeLo0_toNat,
    Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and]

private theorem nodeLo1_getLsbD (x : Node) {j : Nat} (hj : j < 64) :
    (nodeLo1 x).getLsbD j = x.getLsbD (64 + j) := by
  rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat, nodeLo1_toNat,
    Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and,
    Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul, ← pow_add, Nat.add_comm 64 j]

private theorem r_zeroExtend_getLsbD (r : RVal) (j : Nat) :
    (r.zeroExtend 129).getLsbD j = r.getLsbD j := by
  rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat]
  change (BitVec.setWidth 129 r).toNat.testBit j = r.toNat.testBit j
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans r.isLt (by decide))]

private theorem ps_r97 {image : Image} {base : Word}
    (hcode : CodeAt image base packSigCode)
    (hpb : CodeAt image (base - 0x54#64) putBitsCode)
    (p : ParsedSig) (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 138))
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 1152)
    (hnarr : NarrSigAt s p)
    (hlo : ∀ b < 1161, SigBit s b = sigBit p b)
    (hzero : ∀ b, 1161 ≤ b → b < 8 * S_BYTES → SigBit s b = false) :
    ∃ t : MachineState, ∃ k, k ≤ 56 ∧ Steps image s k k t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 152) ∧
      t.getReg .x9 = BitVec.ofNat 64 1225 ∧
      (∀ b < 1258, SigBit t b = sigBit p b) ∧
      (∀ b, 1258 ≤ b → b < 8 * S_BYTES → SigBit t b = false) ∧
      RegsPreserved psBodyClob s t ∧
      MemEqOutside [(0x50, 0xb80)] s t := by
  have hr_mem := hnarr.2.2.2
  unfold NarrAt NodeAt TOTAL_NODES narrAddr at hr_mem
  have hsubA : CodeAt image (base + BitVec.ofNat 64 (4 * 138)) psBlkR97A := ps_sub hcode 138 6 (by decide)
  have hoblA : psSymR97A.res.obligs s := by
    simp only [Result.obligs, psSymR97A.res, Oblig.all]
  have hstA : Steps image _ 6 6 _ := Steps.of_eq (symRun_reloc psSymR97A psIndepR97A hsubA s hpc hoblA) rfl rfl
  set s1 := psSymR97A.res.st.toState s (psSymR97A.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 138) - 0x1000#64)) with hs1
  have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 144) := by
    simp only [hs1, SymState.toState_pc, psSymR97A.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 138)) (BitVec.ofNat 64 (4 * 6))
  have hs1_9 : s1.getReg .x9 = BitVec.ofNat 64 1161 := by
    simp only [hs1, SymState.toState_getReg, psSymR97A.res, RegFile.get, E.eval, BinOp.eval, hx9]; rfl
  have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 1161 := by
    simp only [hs1, SymState.toState_getReg, psSymR97A.res, RegFile.get, E.eval, BinOp.eval, hx9]; rfl
  have hs1_11 : s1.getReg .x11 = BitVec.ofNat 64 64 := by
    simp only [hs1, SymState.toState_getReg, psSymR97A.res, RegFile.get, E.eval]
  have hs1_12 : s1.getReg .x12 = nodeLo0 (p.r.zeroExtend 129) := by
    simp only [hs1, SymState.toState_getReg, psSymR97A.res, RegFile.get, E.eval]
    exact hr_mem.1
  have hregsA : RegsPreserved psBodyClob s s1 := SymState.regsPreserved psPresR97A s _
  have hmemA : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemR97A s _
  have hs1_sig : ∀ b, SigBit s1 b = SigBit s b := fun b => by unfold SigBit; rw [hmemA]
  have hv_r0 : ∀ j < 64, (nodeLo0 (p.r.zeroExtend 129)).getLsbD j = sigBit p (1161 + j) := by
    intro j hj
    rw [nodeLo0_getLsbD _ hj, r_zeroExtend_getLsbD]
    unfold sigBit
    rw [if_neg (by omega), if_pos (by omega)]
    conv_lhs => rw [show j = 1161 + j - 1161 from by omega]
  obtain ⟨t1, k1, hk1, hpb1, ht1pc, ht1_lo, ht1_zero, hmem1, hregs1⟩ :=
    ps_call_putBits hcode hpb 144 (by decide) 0xd6dff0ef#32 (BitVec.ofNat 21 0x1ffd6c)
      rfl decode_jal_144 (by decide) s1 hs1pc 1161 64 (nodeLo0 (p.r.zeroExtend 129)) (by decide) (by decide) (by decide)
      hs1_10 hs1_11 hs1_12 p
      (fun b hb => by rw [hs1_sig]; exact hlo b hb)
      (fun b hb1 hb2 => by rw [hs1_sig]; exact hzero b hb1 hb2) hv_r0
  have ht1_9 : t1.getReg .x9 = BitVec.ofNat 64 1161 := by rw [hregs1 .x9 (by decide), hs1_9]
  have hr_mem1 : t1.getMem 13864#64 = nodeLo1 (p.r.zeroExtend 129) := by
    have hdisj : ∀ rng ∈ [(0x50, 0xb80)], (13864#64 : Word).toNat < rng.1 ∨ rng.2 ≤ (13864#64 : Word).toNat := by
      intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; simp
    rw [hmem1 _ hdisj, hmemA]
    exact hr_mem.2.1
  have hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 145)) psBlkR97B := ps_sub hcode 145 6 (by decide)
  have hoblB : psSymR97B.res.obligs t1 := by
    simp only [Result.obligs, psSymR97B.res, Oblig.all]
  have hstB : Steps image _ 6 6 _ := Steps.of_eq (symRun_reloc psSymR97B psIndepR97B hsubB t1 ht1pc hoblB) rfl rfl
  set s2 := psSymR97B.res.st.toState t1 (psSymR97B.res.pc.eval t1 + (base + BitVec.ofNat 64 (4 * 145) - 0x1000#64)) with hs2
  have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 151) := by
    simp only [hs2, SymState.toState_pc, psSymR97B.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 145)) (BitVec.ofNat 64 (4 * 6))
  have hs2_9 : s2.getReg .x9 = BitVec.ofNat 64 1225 := by
    simp only [hs2, SymState.toState_getReg, psSymR97B.res, RegFile.get, E.eval, BinOp.eval, ht1_9]; rfl
  have hs2_10 : s2.getReg .x10 = BitVec.ofNat 64 1225 := by
    simp only [hs2, SymState.toState_getReg, psSymR97B.res, RegFile.get, E.eval, BinOp.eval, ht1_9]; rfl
  have hs2_11 : s2.getReg .x11 = BitVec.ofNat 64 33 := by
    simp only [hs2, SymState.toState_getReg, psSymR97B.res, RegFile.get, E.eval]
  have hs2_12 : s2.getReg .x12 = nodeLo1 (p.r.zeroExtend 129) := by
    simp only [hs2, SymState.toState_getReg, psSymR97B.res, RegFile.get, E.eval]
    exact hr_mem1
  have hregsB : RegsPreserved psBodyClob t1 s2 := SymState.regsPreserved psPresR97B t1 _
  have hmemB : ∀ a, s2.getMem a = t1.getMem a := SymState.memEq_of_nil psMemR97B t1 _
  have hs2_sig : ∀ b, SigBit s2 b = SigBit t1 b := fun b => by unfold SigBit; rw [hmemB]
  have hv_r1 : ∀ j < 33, (nodeLo1 (p.r.zeroExtend 129)).getLsbD j = sigBit p (1225 + j) := by
    intro j hj
    rw [nodeLo1_getLsbD _ (by omega), r_zeroExtend_getLsbD]
    unfold sigBit
    rw [if_neg (by omega), if_pos (by omega)]
    conv_lhs => rw [show 64 + j = 1225 + j - 1161 from by omega]
  obtain ⟨t, k2, hk2, hpb2, htpc, ht_lo, ht_zero, hmem2, hregs2⟩ :=
    ps_call_putBits hcode hpb 151 (by decide) 0xd51ff0ef#32 (BitVec.ofNat 21 0x1ffd50)
      rfl decode_jal_151 (by decide) s2 hs2pc 1225 33 (nodeLo1 (p.r.zeroExtend 129)) (by decide) (by decide) (by decide)
      hs2_10 hs2_11 hs2_12 p
      (fun b hb => by rw [hs2_sig]; exact ht1_lo b hb)
      (fun b hb1 hb2 => by rw [hs2_sig]; exact ht1_zero b hb1 hb2) hv_r1
  exact ⟨t, 6 + k1 + 6 + k2, by omega,
    Steps.of_eq (((hstA.trans hpb1).trans hstB).trans hpb2) (by omega) (by omega),
    htpc, by rw [hregs2 .x9 (by decide), hs2_9], ht_lo, ht_zero,
    ((hregsA.trans hregs1 (fun _ h => h) pb_sub_body).trans hregsB (fun _ h => h) (fun _ h => h)).trans
      hregs2 (fun _ h => h) pb_sub_body,
    fun a ha => by rw [hmem2 a ha, hmemB a, hmem1 a ha, hmemA a]⟩

private def wloBitPos (i : Nat) : Nat :=
  if i < 5 then 1258 + 121 * i
  else if i < 137 then 1863 + 122 * (i - 5)
  else 17967 + 121 * (i - 137)

private def wloSh (i : Nat) : Nat := if i < 5 then 57 else if i < 137 then 58 else 57
private def wloBudget (i : Nat) : Nat := if i < 5 then 61 else if i < 137 then 62 else 63

private def wloRemBudget (i : Nat) : Nat :=
  if i < 5 then (5 - i) * 61 + 132 * 62 + 40 * 63
  else if i < 137 then (137 - i) * 62 + 40 * 63
  else (177 - i) * 63

private theorem wloRemBudget_step {i : Nat} (hi : i < 177) :
    wloBudget i + wloRemBudget (i + 1) = wloRemBudget i := by
  unfold wloBudget wloRemBudget; split_ifs <;> omega

private theorem wloBitPos_step {i : Nat} (hi : i < 177) :
    wloBitPos (i + 1) = wloBitPos i + 64 + wloSh i := by
  unfold wloBitPos wloSh; split_ifs <;> omega

private def wloNode (p : ParsedSig) (i : Nat) : Node :=
  if hi : i < 5 then p.step1 ⟨i, by unfold STEP1_SLOTS; exact hi⟩
  else if hc : i < 137 then p.chains ⟨i - 5, by unfold CHAIN_SLOTS; omega⟩
  else if hm : i < 177 then p.merkle ⟨i - 137, by unfold MERKLE_SLOTS; omega⟩
  else 0#129

private theorem narrAt_wloNode {s : MachineState} {p : ParsedSig} (hn : NarrSigAt s p)
    {i : Nat} (hi : i < 177) : NarrAt s i (wloNode p i) := by
  unfold wloNode
  by_cases hi5 : i < 5
  · rw [dif_pos hi5]; exact hn.1 ⟨i, by unfold STEP1_SLOTS; exact hi5⟩
  · rw [dif_neg hi5]
    by_cases hi137 : i < 137
    · rw [dif_pos hi137]
      have h1 := hn.2.1 ⟨i - 5, by unfold CHAIN_SLOTS; omega⟩
      simpa only [STEP1_SLOTS, show 5 + (i - 5) = i by omega] using h1
    · rw [dif_neg hi137, dif_pos hi]
      have h1 := hn.2.2.1 ⟨i - 137, by unfold MERKLE_SLOTS; omega⟩
      simpa only [STEP1_SLOTS, CHAIN_SLOTS, show 5 + 132 + (i - 137) = i by omega] using h1

private theorem wloNode_getLsbD_eq_sigBit (p : ParsedSig) {i m : Nat}
    (hi : i < 177) (hm : m < 64 + wloSh i) :
    (wloNode p i).getLsbD m = sigBit p (wloBitPos i + m) := by
  unfold wloSh at hm
  unfold wloNode wloBitPos sigBit
  by_cases hi5 : i < 5
  · rw [if_pos hi5] at hm
    rw [dif_pos hi5, if_pos hi5]
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have hdiv : (1258 + 121 * i + m - 1258) / 121 = i := by
      rw [show 1258 + 121 * i + m - 1258 = 121 * i + m by omega,
        Nat.mul_add_div (by decide), Nat.div_eq_of_lt hm, Nat.add_zero]
    have hmod : (1258 + 121 * i + m - 1258) % 121 = m := by
      rw [show 1258 + 121 * i + m - 1258 = 121 * i + m by omega,
        Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
    simp only [hdiv, hmod, STEP1_SLOTS, hi5, ↓reduceDIte]
  · rw [if_neg hi5] at hm
    rw [dif_neg hi5, if_neg hi5]
    by_cases hi137 : i < 137
    · rw [if_pos hi137] at hm
      rw [dif_pos hi137, if_pos hi137]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      have hdiv : (1863 + 122 * (i - 5) + m - 1863) / 122 = i - 5 := by
        rw [show 1863 + 122 * (i - 5) + m - 1863 = 122 * (i - 5) + m by omega,
          Nat.mul_add_div (by decide), Nat.div_eq_of_lt hm, Nat.add_zero]
      have hmod : (1863 + 122 * (i - 5) + m - 1863) % 122 = m := by
        rw [show 1863 + 122 * (i - 5) + m - 1863 = 122 * (i - 5) + m by omega,
          Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
      simp only [hdiv, hmod, CHAIN_SLOTS, show i - 5 < 132 by omega, ↓reduceDIte]
    · rw [if_neg hi137] at hm
      rw [dif_neg hi137, dif_pos hi, if_neg hi137]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      have hdiv : (17967 + 121 * (i - 137) + m - 17967) / 121 = i - 137 := by
        rw [show 17967 + 121 * (i - 137) + m - 17967 = 121 * (i - 137) + m by omega,
          Nat.mul_add_div (by decide), Nat.div_eq_of_lt hm, Nat.add_zero]
      have hmod : (17967 + 121 * (i - 137) + m - 17967) % 121 = m := by
        rw [show 17967 + 121 * (i - 137) + m - 17967 = 121 * (i - 137) + m by omega,
          Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
      simp only [hdiv, hmod, MERKLE_SLOTS, show i - 137 < 40 by omega, ↓reduceDIte]

private theorem ps_wlo_step {image : Image} {base : Word}
    (hcode : CodeAt image base packSigCode)
    (hpb : CodeAt image (base - 0x54#64) putBitsCode)
    (p : ParsedSig) (s : MachineState) (i : Nat) (hi : i < 177)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 155))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 i)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 (wloBitPos i))
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 177)
    (hnarr : NarrSigAt s p)
    (hlo : ∀ b < wloBitPos i, SigBit s b = sigBit p b)
    (hzero : ∀ b, wloBitPos i ≤ b → b < 8 * S_BYTES → SigBit s b = false) :
    ∃ t : MachineState, ∃ k, k ≤ wloBudget i ∧ Steps image s k k t ∧
      t.pc = base + BitVec.ofNat 64 (if i + 1 < 177 then 4 * 155 else 4 * 179) ∧
      t.getReg .x8 = BitVec.ofNat 64 (i + 1) ∧
      t.getReg .x9 = BitVec.ofNat 64 (wloBitPos (i + 1)) ∧
      t.getReg .x18 = BitVec.ofNat 64 177 ∧
      (∀ b < wloBitPos (i + 1), SigBit t b = sigBit p b) ∧
      (∀ b, wloBitPos (i + 1) ≤ b → b < 8 * S_BYTES → SigBit t b = false) ∧
      RegsPreserved psBodyClob s t ∧
      MemEqOutside [(0x50, 0xb80)] s t := by
  have h5 : (5#64 : Word).toNat % 64 = 5 := rfl
  have hpos_bd : wloBitPos i + (64 + wloSh i) ≤ 22807 := by
    unfold wloBitPos wloSh; split_ifs <;> omega
  have hsh_bd : 1 ≤ wloSh i ∧ wloSh i ≤ 64 := by unfold wloSh; split_ifs <;> omega
  have hnode := narrAt_wloNode hnarr hi
  have hsub0 : CodeAt image (base + BitVec.ofNat 64 (4 * 155)) psBlkWLo0 := ps_sub hcode 155 6 (by decide)
  have hobl0 : psSymWLo0.res.obligs s := by
    simp only [Result.obligs, psSymWLo0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hx8, h5, narr0_addr_eq (by omega : i ≤ 177)]
    rw [← BitVec.add_zero (narrAddr i)]
    exact narrAddr_valid (by omega) (by decide) (by decide)
  have hst0 : Steps image _ 6 6 _ := Steps.of_eq (symRun_reloc psSymWLo0 psIndepWLo0 hsub0 s hpc hobl0) rfl rfl
  set s1 := psSymWLo0.res.st.toState s (psSymWLo0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 155) - 0x1000#64)) with hs1
  have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 161) := by
    simp only [hs1, SymState.toState_pc, psSymWLo0.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 155)) (BitVec.ofNat 64 (4 * 6))
  have hs1_8 : s1.getReg .x8 = BitVec.ofNat 64 i := by
    simp only [hs1, SymState.toState_getReg, psSymWLo0.res, RegFile.get, E.eval, hx8]
  have hs1_9 : s1.getReg .x9 = BitVec.ofNat 64 (wloBitPos i) := by
    simp only [hs1, SymState.toState_getReg, psSymWLo0.res, RegFile.get, E.eval, hx9]
  have hs1_18 : s1.getReg .x18 = BitVec.ofNat 64 177 := by
    simp only [hs1, SymState.toState_getReg, psSymWLo0.res, RegFile.get, E.eval, hx18]
  have hs1_19 : s1.getReg .x19 = narrAddr i := by
    simp only [hs1, SymState.toState_getReg, psSymWLo0.res, RegFile.get, E.eval, BinOp.eval, hx8, h5,
      narr0_addr_eq (by omega : i ≤ 177)]
  have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 (wloBitPos i) := by
    simp only [hs1, SymState.toState_getReg, psSymWLo0.res, RegFile.get, E.eval, hx9]
  have hs1_11 : s1.getReg .x11 = BitVec.ofNat 64 64 := by
    simp only [hs1, SymState.toState_getReg, psSymWLo0.res, RegFile.get, E.eval]
  have hs1_12 : s1.getReg .x12 = nodeLo0 (wloNode p i) := by
    simp only [hs1, SymState.toState_getReg, psSymWLo0.res, RegFile.get, E.eval, BinOp.eval,
      hx8, h5, narr0_addr_eq (by omega : i ≤ 177)]
    exact hnode.1
  have hregs0 : RegsPreserved psBodyClob s s1 := SymState.regsPreserved psPresWLo0 s _
  have hmem0 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil psMemWLo0 s _
  have hs1_sig : ∀ b, SigBit s1 b = SigBit s b := fun b => by unfold SigBit; rw [hmem0]
  have hv_lo0 : ∀ j < 64, (nodeLo0 (wloNode p i)).getLsbD j = sigBit p (wloBitPos i + j) := by
    intro j hj
    rw [nodeLo0_getLsbD _ hj, wloNode_getLsbD_eq_sigBit p hi (by omega)]
  obtain ⟨t1, k1, hk1, hpb1, ht1pc, ht1_lo, ht1_zero, hmem1, hregs1⟩ :=
    ps_call_putBits hcode hpb 161 (by decide) 0xd29ff0ef#32 (BitVec.ofNat 21 0x1ffd28)
      rfl decode_jal_161 (by decide) s1 hs1pc (wloBitPos i) 64 (nodeLo0 (wloNode p i)) (by omega) (by decide) (by decide)
      hs1_10 hs1_11 hs1_12 p
      (fun b hb => by rw [hs1_sig]; exact hlo b hb)
      (fun b hb1 hb2 => by rw [hs1_sig]; exact hzero b hb1 hb2) hv_lo0
  have ht1_8 : t1.getReg .x8 = BitVec.ofNat 64 i := by rw [hregs1 .x8 (by decide), hs1_8]
  have ht1_9 : t1.getReg .x9 = BitVec.ofNat 64 (wloBitPos i) := by rw [hregs1 .x9 (by decide), hs1_9]
  have ht1_18 : t1.getReg .x18 = BitVec.ofNat 64 177 := by rw [hregs1 .x18 (by decide), hs1_18]
  have ht1_19 : t1.getReg .x19 = narrAddr i := by rw [hregs1 .x19 (by decide), hs1_19]
  have hsubBr1 : CodeAt image (base + BitVec.ofNat 64 (4 * 162)) psBlkWLoBr1 := ps_sub hcode 162 3 (by decide)
  have hstBr1 : Steps image _ 3 3 _ := Steps.of_eq (symRun_reloc psSymWLoBr1 psIndepWLoBr1 hsubBr1 t1 ht1pc trivial) rfl rfl
  set s2 := psSymWLoBr1.res.st.toState t1 (psSymWLoBr1.res.pc.eval t1 + (base + BitVec.ofNat 64 (4 * 162) - 0x1000#64)) with hs2
  have hs2_8 : s2.getReg .x8 = BitVec.ofNat 64 i := by
    simp only [hs2, SymState.toState_getReg, psSymWLoBr1.res, RegFile.get, E.eval, ht1_8]
  have hs2_9 : s2.getReg .x9 = BitVec.ofNat 64 (wloBitPos i + 64) := by
    simp only [hs2, SymState.toState_getReg, psSymWLoBr1.res, RegFile.get, E.eval, BinOp.eval, ht1_9, bv_ofNat_add]
  have hs2_18 : s2.getReg .x18 = BitVec.ofNat 64 177 := by
    simp only [hs2, SymState.toState_getReg, psSymWLoBr1.res, RegFile.get, E.eval, ht1_18]
  have hs2_19 : s2.getReg .x19 = narrAddr i := by
    simp only [hs2, SymState.toState_getReg, psSymWLoBr1.res, RegFile.get, E.eval, ht1_19]
  have hregsBr1 : RegsPreserved psBodyClob t1 s2 := SymState.regsPreserved psPresWLoBr1 t1 _
  have hmemBr1 : ∀ a, s2.getMem a = t1.getMem a := SymState.memEq_of_nil psMemWLoBr1 t1 _
  have hbranch : ∃ s3 : MachineState, ∃ kbr, kbr ≤ (if i < 5 then 2 else if i < 137 then 3 else 4) ∧
      Steps image s2 kbr kbr s3 ∧
      s3.pc = base + BitVec.ofNat 64 (4 * 172) ∧
      s3.getReg .x8 = BitVec.ofNat 64 i ∧
      s3.getReg .x9 = BitVec.ofNat 64 (wloBitPos i + 64) ∧
      s3.getReg .x18 = BitVec.ofNat 64 177 ∧
      s3.getReg .x19 = narrAddr i ∧
      s3.getReg .x20 = BitVec.ofNat 64 (wloSh i) ∧
      RegsPreserved psBodyClob s2 s3 ∧
      (∀ a, s3.getMem a = s2.getMem a) := by
    by_cases hi5 : i < 5
    · have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 169) := by
        have hult : BitVec.ult (BitVec.ofNat 64 i) 5#64 = true := by
          rw [show (5#64 : Word) = BitVec.ofNat 64 5 from rfl, bv_ult_ofNat (by omega) (by decide)]
          exact decide_eq_true hi5
        simp only [hs2, SymState.toState_pc, psSymWLoBr1.res, E.eval, CmpOp.eval, ht1_8, hult]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 162)) (BitVec.ofNat 64 (4 * 7))
      have hsubS1 : CodeAt image (base + BitVec.ofNat 64 (4 * 169)) psBlkWLoS1 := ps_sub hcode 169 2 (by decide)
      have hstS1 : Steps image _ 2 2 _ := Steps.of_eq (symRun_reloc psSymWLoS1 psIndepWLoS1 hsubS1 s2 hs2pc trivial) rfl rfl
      set s3 := psSymWLoS1.res.st.toState s2 (psSymWLoS1.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 169) - 0x1000#64)) with hs3
      refine ⟨s3, 2, by simp [hi5], hstS1, ?_, ?_, ?_, ?_, ?_, ?_,
        SymState.regsPreserved psPresWLoS1 s2 _, SymState.memEq_of_nil psMemWLoS1 s2 _⟩
      · simp only [hs3, SymState.toState_pc, psSymWLoS1.res, E.eval]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 169)) (BitVec.ofNat 64 (4 * 3))
      · simp only [hs3, SymState.toState_getReg, psSymWLoS1.res, RegFile.get, E.eval, hs2_8]
      · simp only [hs3, SymState.toState_getReg, psSymWLoS1.res, RegFile.get, E.eval, hs2_9]
      · simp only [hs3, SymState.toState_getReg, psSymWLoS1.res, RegFile.get, E.eval, hs2_18]
      · simp only [hs3, SymState.toState_getReg, psSymWLoS1.res, RegFile.get, E.eval, hs2_19]
      · simp only [hs3, SymState.toState_getReg, psSymWLoS1.res, RegFile.get, E.eval, wloSh, hi5, ↓reduceIte]
    · have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 165) := by
        have hult : BitVec.ult (BitVec.ofNat 64 i) 5#64 = false := by
          rw [show (5#64 : Word) = BitVec.ofNat 64 5 from rfl, bv_ult_ofNat (by omega) (by decide)]
          exact decide_eq_false hi5
        simp only [hs2, SymState.toState_pc, psSymWLoBr1.res, E.eval, CmpOp.eval, ht1_8, hult]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 162)) (BitVec.ofNat 64 (4 * 3))
      have hsubBr2 : CodeAt image (base + BitVec.ofNat 64 (4 * 165)) psBlkWLoBr2 := ps_sub hcode 165 2 (by decide)
      have hstBr2 : Steps image _ 2 2 _ := Steps.of_eq (symRun_reloc psSymWLoBr2 psIndepWLoBr2 hsubBr2 s2 hs2pc trivial) rfl rfl
      set s2b := psSymWLoBr2.res.st.toState s2 (psSymWLoBr2.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 165) - 0x1000#64)) with hs2b
      have hs2b_8 : s2b.getReg .x8 = BitVec.ofNat 64 i := by
        simp only [hs2b, SymState.toState_getReg, psSymWLoBr2.res, RegFile.get, E.eval, hs2_8]
      have hs2b_9 : s2b.getReg .x9 = BitVec.ofNat 64 (wloBitPos i + 64) := by
        simp only [hs2b, SymState.toState_getReg, psSymWLoBr2.res, RegFile.get, E.eval, hs2_9]
      have hs2b_18 : s2b.getReg .x18 = BitVec.ofNat 64 177 := by
        simp only [hs2b, SymState.toState_getReg, psSymWLoBr2.res, RegFile.get, E.eval, hs2_18]
      have hs2b_19 : s2b.getReg .x19 = narrAddr i := by
        simp only [hs2b, SymState.toState_getReg, psSymWLoBr2.res, RegFile.get, E.eval, hs2_19]
      have hregsBr2 : RegsPreserved psBodyClob s2 s2b := SymState.regsPreserved psPresWLoBr2 s2 _
      have hmemBr2 : ∀ a, s2b.getMem a = s2.getMem a := SymState.memEq_of_nil psMemWLoBr2 s2 _
      by_cases hi137 : i < 137
      · have hs2bpc : s2b.pc = base + BitVec.ofNat 64 (4 * 171) := by
          have hult : BitVec.ult (BitVec.ofNat 64 i) 137#64 = true := by
            rw [show (137#64 : Word) = BitVec.ofNat 64 137 from rfl, bv_ult_ofNat (by omega) (by decide)]
            exact decide_eq_true hi137
          simp only [hs2b, SymState.toState_pc, psSymWLoBr2.res, E.eval, CmpOp.eval, hs2_8, hult]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 165)) (BitVec.ofNat 64 (4 * 6))
        have hsubCh : CodeAt image (base + BitVec.ofNat 64 (4 * 171)) psBlkWLoCh := ps_sub hcode 171 1 (by decide)
        have hstCh : Steps image _ 1 1 _ := Steps.of_eq (symRun_reloc psSymWLoCh psIndepWLoCh hsubCh s2b hs2bpc trivial) rfl rfl
        set s3 := psSymWLoCh.res.st.toState s2b (psSymWLoCh.res.pc.eval s2b + (base + BitVec.ofNat 64 (4 * 171) - 0x1000#64)) with hs3
        refine ⟨s3, 3, by simp [hi5, hi137], Steps.of_eq (hstBr2.trans hstCh) (by omega) (by omega),
          ?_, ?_, ?_, ?_, ?_, ?_,
          hregsBr2.trans (SymState.regsPreserved psPresWLoCh s2b _) (fun _ h => h) (fun _ h => h),
          fun a => by rw [SymState.memEq_of_nil psMemWLoCh s2b _ a, hmemBr2 a]⟩
        · simp only [hs3, SymState.toState_pc, psSymWLoCh.res, E.eval]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 171)) (BitVec.ofNat 64 (4 * 1))
        · simp only [hs3, SymState.toState_getReg, psSymWLoCh.res, RegFile.get, E.eval, hs2b_8]
        · simp only [hs3, SymState.toState_getReg, psSymWLoCh.res, RegFile.get, E.eval, hs2b_9]
        · simp only [hs3, SymState.toState_getReg, psSymWLoCh.res, RegFile.get, E.eval, hs2b_18]
        · simp only [hs3, SymState.toState_getReg, psSymWLoCh.res, RegFile.get, E.eval, hs2b_19]
        · simp only [hs3, SymState.toState_getReg, psSymWLoCh.res, RegFile.get, E.eval, wloSh, hi5, hi137, ↓reduceIte]
      · have hs2bpc : s2b.pc = base + BitVec.ofNat 64 (4 * 167) := by
          have hult : BitVec.ult (BitVec.ofNat 64 i) 137#64 = false := by
            rw [show (137#64 : Word) = BitVec.ofNat 64 137 from rfl, bv_ult_ofNat (by omega) (by decide)]
            exact decide_eq_false hi137
          simp only [hs2b, SymState.toState_pc, psSymWLoBr2.res, E.eval, CmpOp.eval, hs2_8, hult]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 165)) (BitVec.ofNat 64 (4 * 2))
        have hsubMk : CodeAt image (base + BitVec.ofNat 64 (4 * 167)) psBlkWLoMk := ps_sub hcode 167 2 (by decide)
        have hstMk : Steps image _ 2 2 _ := Steps.of_eq (symRun_reloc psSymWLoMk psIndepWLoMk hsubMk s2b hs2bpc trivial) rfl rfl
        set s3 := psSymWLoMk.res.st.toState s2b (psSymWLoMk.res.pc.eval s2b + (base + BitVec.ofNat 64 (4 * 167) - 0x1000#64)) with hs3
        refine ⟨s3, 4, by simp [hi5, hi137], Steps.of_eq (hstBr2.trans hstMk) (by omega) (by omega),
          ?_, ?_, ?_, ?_, ?_, ?_,
          hregsBr2.trans (SymState.regsPreserved psPresWLoMk s2b _) (fun _ h => h) (fun _ h => h),
          fun a => by rw [SymState.memEq_of_nil psMemWLoMk s2b _ a, hmemBr2 a]⟩
        · simp only [hs3, SymState.toState_pc, psSymWLoMk.res, E.eval]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 167)) (BitVec.ofNat 64 (4 * 5))
        · simp only [hs3, SymState.toState_getReg, psSymWLoMk.res, RegFile.get, E.eval, hs2b_8]
        · simp only [hs3, SymState.toState_getReg, psSymWLoMk.res, RegFile.get, E.eval, hs2b_9]
        · simp only [hs3, SymState.toState_getReg, psSymWLoMk.res, RegFile.get, E.eval, hs2b_18]
        · simp only [hs3, SymState.toState_getReg, psSymWLoMk.res, RegFile.get, E.eval, hs2b_19]
        · simp only [hs3, SymState.toState_getReg, psSymWLoMk.res, RegFile.get, E.eval, wloSh, hi5, hi137, ↓reduceIte]
  obtain ⟨s3, kbr, hkbr, hstBr, hs3pc, hs3_8, hs3_9, hs3_18, hs3_19, hs3_20, hregsBr, hmemBr⟩ := hbranch
  have hs3_lo1 : s3.getMem (narrAddr i + 8#64) = nodeLo1 (wloNode p i) := by
    have hdisj : ∀ rng ∈ [(0x50, 0xb80)],
        (narrAddr i + 8#64).toNat < rng.1 ∨ rng.2 ≤ (narrAddr i + 8#64).toNat := by
      intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
      rw [narrAddr_off_toNat (by omega) (by decide)]; simp; omega
    rw [hmemBr, hmemBr1, hmem1 _ hdisj, hmem0]
    exact hnode.2.1
  have hsubHi : CodeAt image (base + BitVec.ofNat 64 (4 * 172)) psBlkWLoHi := ps_sub hcode 172 3 (by decide)
  have hoblHi : psSymWLoHi.res.obligs s3 := by
    simp only [Result.obligs, psSymWLoHi.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3_19]
    exact narrAddr_valid (by omega) (by decide) (by decide)
  have hstHi : Steps image _ 3 3 _ := Steps.of_eq (symRun_reloc psSymWLoHi psIndepWLoHi hsubHi s3 hs3pc hoblHi) rfl rfl
  set s4 := psSymWLoHi.res.st.toState s3 (psSymWLoHi.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 172) - 0x1000#64)) with hs4
  have hs4pc : s4.pc = base + BitVec.ofNat 64 (4 * 175) := by
    simp only [hs4, SymState.toState_pc, psSymWLoHi.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 172)) (BitVec.ofNat 64 (4 * 3))
  have hs4_8 : s4.getReg .x8 = BitVec.ofNat 64 i := by
    simp only [hs4, SymState.toState_getReg, psSymWLoHi.res, RegFile.get, E.eval, hs3_8]
  have hs4_9 : s4.getReg .x9 = BitVec.ofNat 64 (wloBitPos i + 64) := by
    simp only [hs4, SymState.toState_getReg, psSymWLoHi.res, RegFile.get, E.eval, hs3_9]
  have hs4_18 : s4.getReg .x18 = BitVec.ofNat 64 177 := by
    simp only [hs4, SymState.toState_getReg, psSymWLoHi.res, RegFile.get, E.eval, hs3_18]
  have hs4_20 : s4.getReg .x20 = BitVec.ofNat 64 (wloSh i) := by
    simp only [hs4, SymState.toState_getReg, psSymWLoHi.res, RegFile.get, E.eval, hs3_20]
  have hs4_10 : s4.getReg .x10 = BitVec.ofNat 64 (wloBitPos i + 64) := by
    simp only [hs4, SymState.toState_getReg, psSymWLoHi.res, RegFile.get, E.eval, hs3_9]
  have hs4_11 : s4.getReg .x11 = BitVec.ofNat 64 (wloSh i) := by
    simp only [hs4, SymState.toState_getReg, psSymWLoHi.res, RegFile.get, E.eval, hs3_20]
  have hs4_12 : s4.getReg .x12 = nodeLo1 (wloNode p i) := by
    simp only [hs4, SymState.toState_getReg, psSymWLoHi.res, RegFile.get, E.eval, BinOp.eval, hs3_19]
    exact hs3_lo1
  have hregsHi : RegsPreserved psBodyClob s3 s4 := SymState.regsPreserved psPresWLoHi s3 _
  have hmemHi : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil psMemWLoHi s3 _
  have hs4_sig : ∀ b, SigBit s4 b = SigBit t1 b := fun b => by
    unfold SigBit; rw [hmemHi, hmemBr, hmemBr1]
  have hv_lo1 : ∀ j < wloSh i, (nodeLo1 (wloNode p i)).getLsbD j = sigBit p (wloBitPos i + 64 + j) := by
    intro j hj
    rw [nodeLo1_getLsbD _ (by omega), wloNode_getLsbD_eq_sigBit p hi (by omega), Nat.add_assoc]
  obtain ⟨t2, k2, hk2, hpb2, ht2pc, ht2_lo, ht2_zero, hmem2, hregs2⟩ :=
    ps_call_putBits hcode hpb 175 (by decide) 0xcf1ff0ef#32 (BitVec.ofNat 21 0x1ffcf0)
      rfl decode_jal_175 (by decide) s4 hs4pc (wloBitPos i + 64) (wloSh i) (nodeLo1 (wloNode p i))
      (by omega : wloBitPos i + 64 + wloSh i ≤ 22807) hsh_bd.1 hsh_bd.2
      hs4_10 hs4_11 hs4_12 p
      (fun b hb => by rw [hs4_sig]; exact ht1_lo b hb)
      (fun b hb1 hb2 => by rw [hs4_sig]; exact ht1_zero b hb1 hb2) hv_lo1
  have ht2_8 : t2.getReg .x8 = BitVec.ofNat 64 i := by rw [hregs2 .x8 (by decide), hs4_8]
  have ht2_9 : t2.getReg .x9 = BitVec.ofNat 64 (wloBitPos i + 64) := by rw [hregs2 .x9 (by decide), hs4_9]
  have ht2_18 : t2.getReg .x18 = BitVec.ofNat 64 177 := by rw [hregs2 .x18 (by decide), hs4_18]
  have ht2_20 : t2.getReg .x20 = BitVec.ofNat 64 (wloSh i) := by rw [hregs2 .x20 (by decide), hs4_20]
  have hsubN : CodeAt image (base + BitVec.ofNat 64 (4 * 176)) psBlkWLoNext := ps_sub hcode 176 3 (by decide)
  have hstN : Steps image _ 3 3 _ := Steps.of_eq (symRun_reloc psSymWLoNext psIndepWLoNext hsubN t2 ht2pc trivial) rfl rfl
  set t := psSymWLoNext.res.st.toState t2 (psSymWLoNext.res.pc.eval t2 + (base + BitVec.ofNat 64 (4 * 176) - 0x1000#64)) with ht
  have htpc : t.pc = base + BitVec.ofNat 64 (if i + 1 < 177 then 4 * 155 else 4 * 179) := by
    by_cases hi' : i + 1 < 177
    · have hult : BitVec.ult (BitVec.ofNat 64 i + 1#64) 177#64 = true := by
        rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, show (177#64 : Word) = BitVec.ofNat 64 177 from rfl,
          bv_ofNat_add, bv_ult_ofNat (by omega) (by decide)]
        exact decide_eq_true hi'
      simp only [ht, SymState.toState_pc, psSymWLoNext.res, E.eval, BinOp.eval, CmpOp.eval, ht2_8, ht2_18,
        hult, hi']
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 176)) 0xffffffffffffffac#64
    · have hult : BitVec.ult (BitVec.ofNat 64 i + 1#64) 177#64 = false := by
        rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, show (177#64 : Word) = BitVec.ofNat 64 177 from rfl,
          bv_ofNat_add, bv_ult_ofNat (by omega) (by decide)]
        exact decide_eq_false hi'
      simp only [ht, SymState.toState_pc, psSymWLoNext.res, E.eval, BinOp.eval, CmpOp.eval, ht2_8, ht2_18,
        hult, hi', ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 176)) (BitVec.ofNat 64 (4 * 3))
  have ht8 : t.getReg .x8 = BitVec.ofNat 64 (i + 1) := by
    simp only [ht, SymState.toState_getReg, psSymWLoNext.res, RegFile.get, E.eval, BinOp.eval, ht2_8, bv_ofNat_add]
  have ht9 : t.getReg .x9 = BitVec.ofNat 64 (wloBitPos (i + 1)) := by
    simp only [ht, SymState.toState_getReg, psSymWLoNext.res, RegFile.get, E.eval, BinOp.eval, ht2_9, ht2_20, bv_ofNat_add]
    rw [wloBitPos_step hi, Nat.add_assoc]
  have ht18 : t.getReg .x18 = BitVec.ofNat 64 177 := by
    simp only [ht, SymState.toState_getReg, psSymWLoNext.res, RegFile.get, E.eval, ht2_18]
  have hregsN : RegsPreserved psBodyClob t2 t := SymState.regsPreserved psPresWLoNext t2 _
  have hmemN : ∀ a, t.getMem a = t2.getMem a := SymState.memEq_of_nil psMemWLoNext t2 _
  have ht_sig : ∀ b, SigBit t b = SigBit t2 b := fun b => by unfold SigBit; rw [hmemN]
  have hmemAll : MemEqOutside [(0x50, 0xb80)] s t := fun a ha => by
    rw [hmemN a, hmem2 a ha, hmemHi a, hmemBr a, hmemBr1 a, hmem1 a ha, hmem0 a]
  have hregsAll : RegsPreserved psBodyClob s t :=
    ((((((hregs0.trans hregs1 (fun _ h => h) pb_sub_body).trans hregsBr1 (fun _ h => h) (fun _ h => h)).trans
      hregsBr (fun _ h => h) (fun _ h => h)).trans hregsHi (fun _ h => h) (fun _ h => h)).trans
      hregs2 (fun _ h => h) pb_sub_body).trans hregsN (fun _ h => h) (fun _ h => h))
  exact ⟨t, 6 + k1 + 3 + kbr + 3 + k2 + 3, by unfold wloBudget; split_ifs at hkbr ⊢ <;> omega,
    Steps.of_eq ((((((hst0.trans hpb1).trans hstBr1).trans hstBr).trans hstHi).trans hpb2).trans hstN) (by omega) (by omega),
    htpc, ht8, ht9, ht18,
    fun b hb => by rw [ht_sig]; rw [wloBitPos_step hi] at hb; exact ht2_lo b hb,
    fun b hb1 hb2 => by rw [ht_sig]; rw [wloBitPos_step hi] at hb1; exact ht2_zero b hb1 hb2,
    hregsAll, hmemAll⟩

private theorem ps_wlo_loop {image : Image} {base : Word}
    (hcode : CodeAt image base packSigCode)
    (hpb : CodeAt image (base - 0x54#64) putBitsCode)
    (p : ParsedSig) :
    ∀ (rem i : Nat) (_hsum : i + (rem + 1) = 177) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 155) →
      s.getReg .x8 = BitVec.ofNat 64 i →
      s.getReg .x9 = BitVec.ofNat 64 (wloBitPos i) →
      s.getReg .x18 = BitVec.ofNat 64 177 →
      NarrSigAt s p →
      (∀ b < wloBitPos i, SigBit s b = sigBit p b) →
      (∀ b, wloBitPos i ≤ b → b < 8 * S_BYTES → SigBit s b = false) →
      ∃ t : MachineState, ∃ k, k ≤ wloRemBudget i ∧ Steps image s k k t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 179) ∧
        (∀ b < 22807, SigBit t b = sigBit p b) ∧
        (∀ b, 22807 ≤ b → b < 8 * S_BYTES → SigBit t b = false) ∧
        RegsPreserved psBodyClob s t ∧
        MemEqOutside [(0x50, 0xb80)] s t := by
  intro rem
  induction rem with
  | zero =>
    intro i hsum s hpc hx8 hx9 hx18 hnarr hlo hzero
    have hi : i = 176 := by omega
    subst hi
    obtain ⟨t, k, hk, hst, htpc, _, _, _, ht_lo, ht_zero, hregs, hmem⟩ :=
      ps_wlo_step hcode hpb p s 176 (by decide) hpc hx8 hx9 hx18 hnarr hlo hzero
    simp only [show ¬ (176 + 1 < 177) by decide, ↓reduceIte] at htpc
    have hpos177 : wloBitPos 177 = 22807 := by decide
    have hbd176 : wloBudget 176 ≤ wloRemBudget 176 := by decide
    rw [hpos177] at ht_lo ht_zero
    exact ⟨t, k, le_trans hk hbd176, hst, htpc, ht_lo, ht_zero, hregs, hmem⟩
  | succ rem ih =>
    intro i hsum s hpc hx8 hx9 hx18 hnarr hlo hzero
    have hi : i < 177 := by omega
    have hi1 : i + 1 < 177 := by omega
    obtain ⟨s1, k1, hk1, hst1, hs1pc, hs1_8, hs1_9, hs1_18, hs1_lo, hs1_zero, hregs1, hmem1⟩ :=
      ps_wlo_step hcode hpb p s i hi hpc hx8 hx9 hx18 hnarr hlo hzero
    simp only [hi1, ↓reduceIte] at hs1pc
    have hs1_narr : NarrSigAt s1 p := memEq_narrSigAt (memEq_sigOnly_to_body hmem1) hnarr
    obtain ⟨t, k2, hk2, hst2, htpc, ht_lo, ht_zero, hregs2, hmem2⟩ :=
      ih (i + 1) (by omega) s1 hs1pc hs1_8 hs1_9 hs1_18 hs1_narr hs1_lo hs1_zero
    have hbd := wloRemBudget_step hi
    exact ⟨t, k1 + k2, by omega, Steps.of_eq (hst1.trans hst2) (by omega) (by omega), htpc,
      ht_lo, ht_zero, hregs1.trans hregs2 (fun _ h => h) (fun _ h => h), hmem1.trans hmem2⟩

/-! ### 5. Top-Level `SG_CODE_pack_sig` Theorems (`packSig_spec`, `packSig_simRun`, `packSig_sign_spec`) -/

theorem packSig_spec {image : Image} {base : Word}
    (hcode : CodeAt image base packSigCode)
    (hma : CodeAt image (base - 0x84#64) mulAddLimbsCode)
    (hpb : CodeAt image (base - 0x54#64) putBitsCode)
    (s : MachineState) (hpc : s.pc = base)
    (hsp_lo : 0x10000 ≤ (s.getReg .x2).toNat)
    (hsp_hi : (s.getReg .x2).toNat ≤ RODATA_LO)
    (hsp8 : (s.getReg .x2).toNat % 8 = 0)
    (hro : RoDataAt s)
    (p : ParsedSig) (hp : Encodable p)
    (hctrs : CtrsAt s p.ctrsHt) (hnarr : NarrSigAt s p)
    (hsig0 : readBuffer s LAYOUT_SIG S_BYTES = 0) :
    ∃ t : MachineState, ∃ k cyc : Nat,
      k ≤ 27299 ∧ cyc ≤ 32996 ∧ Steps image s k cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved packSigClob s t ∧
      MemEqOutside (packSigRanges (s.getReg .x2)) s t ∧
      RoDataAt t ∧
      readBuffer t LAYOUT_SIG S_BYTES = encodeSig p := by
  obtain ⟨sp, hsp⟩ : ∃ sp, s.getReg .x2 = sp := ⟨_, rfl⟩
  rw [hsp] at hsp_lo hsp_hi hsp8 ⊢
  obtain ⟨s1, hpro, hs1pc, hs1_5, hs1_6, hstk1, hregsPro, hmemPro⟩ :=
    ps_prologue hcode s hpc (by rw [hsp]; exact hsp_lo) (by rw [hsp]; exact hsp_hi) (by rw [hsp]; exact hsp8)
  rw [hsp] at hstk1 hmemPro
  have hmem1_stack : MemEqOutside [(sp.toNat - 64, sp.toNat)] s s1 := hmemPro
  have hsig_s1 : ∀ b < 8 * S_BYTES, SigBit s1 b = false := by
    intro b hb
    unfold SigBit sigW
    rw [hmem1_stack _ (fun rng hrng => by
      simp only [List.mem_singleton] at hrng; subst hrng
      rw [BitVec.toNat_ofNat]; unfold S_BYTES at hb; omega)]
    change SigBit s b = false
    rw [← readBuffer_sig_getLsbD s hb, hsig0]; simp
  have hro1 : RoDataAt s1 := fun off hoff => by
    have ha := roData_addr_toNat off hoff
    rw [MemEqOutside.getByte hmem1_stack (fun rng hrng => by
      simp only [List.mem_singleton] at hrng; subst hrng
      simp only; omega) _ (fun rng hrng => by
      simp only [List.mem_singleton] at hrng; subst hrng; rw [ha]; omega)]
    exact hro off hoff
  have hctrs1 : CtrsAt s1 p.ctrsHt := fun l => by
    rw [hmem1_stack _ (fun rng hrng => by
      simp only [List.mem_singleton] at hrng; subst hrng
      rw [ADDR_CTRS, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have := l.isLt; unfold D_LAYERS at this; omega)]
    exact hctrs l
  have hnarr1 : NarrSigAt s1 p := by
    have hstack_narr : ∀ idx ≤ 177, ∀ x, NarrAt s idx x → NarrAt s1 idx x := fun idx hidx x ⟨hn0, hn1, hn2⟩ =>
      ⟨by rw [hmem1_stack _ (fun rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng
          rw [narrAddr_toNat (by omega)]; omega)]; exact hn0,
       by rw [hmem1_stack _ (fun rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng
          rw [narrAddr_off_toNat hidx (by decide)]; omega)]; exact hn1,
       by rw [hmem1_stack _ (fun rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng
          rw [narrAddr_off_toNat hidx (by decide)]; omega)]; exact hn2⟩
    exact ⟨fun k => hstack_narr k.val (by have := k.isLt; unfold STEP1_SLOTS at *; omega) _ (hnarr.1 k),
      fun k => hstack_narr (STEP1_SLOTS + k.val) (by have := k.isLt; unfold STEP1_SLOTS CHAIN_SLOTS at *; omega) _ (hnarr.2.1 k),
      fun k => hstack_narr (STEP1_SLOTS + CHAIN_SLOTS + k.val) (by have := k.isLt; unfold STEP1_SLOTS CHAIN_SLOTS MERKLE_SLOTS at *; omega) _ (hnarr.2.2.1 k),
      hstack_narr TOTAL_NODES (by unfold TOTAL_NODES; decide) _ hnarr.2.2.2⟩
  -- 1. Zero LIMBS
  obtain ⟨s2, hzst, hs2pc, hlimbs2, hregs2, hmem2⟩ :=
    ps_zlimbs_loop hcode 36 0 (by decide) s1 hs1pc hs1_5 hs1_6 (fun _ h => by omega)
  have hof2 : FracCodec.ofLimbs (List.replicate N_LIMBS 0) = 0 := by
    have : ∀ n, FracCodec.ofLimbs (List.replicate n 0) = 0 := fun n => by
      induction n with
      | zero => simp
      | succ n ih => simp [List.replicate_succ, FracCodec.ofLimbs_cons, ih]
    exact this N_LIMBS
  have hok2 : FracCodec.LimbsOK (List.replicate N_LIMBS 0) := fun x hx => by
    simp only [List.mem_replicate] at hx; rcases hx with ⟨_, rfl⟩; decide
  have hlen2 : (List.replicate N_LIMBS 0).length = N_LIMBS := List.length_replicate
  -- 2. ps_frem
  obtain ⟨s3, ls3, hfrst, hs3pc, hlen3, hok3, hlimbs3, hof3, hregs3, hmem3⟩ :=
    ps_frem hcode hma p hp (List.replicate N_LIMBS 0) s2 hs2pc
      (memEq_narrSigAt (memEq_of_limbs hmem2) hnarr1) hlen2 hok2 hlimbs2 hof2
  -- 3. psBlkFCInit + ps_fchunk_loop
  have hsubFCI : CodeAt image (base + BitVec.ofNat 64 (4 * 29)) psBlkFCInit := ps_sub hcode 29 1 (by decide)
  have hstFCI : Steps image _ 1 1 _ := Steps.of_eq (symRun_reloc psSymFCInit psIndepFCInit hsubFCI s3 hs3pc trivial) rfl rfl
  set s3b := psSymFCInit.res.st.toState s3 (psSymFCInit.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 29) - 0x1000#64)) with hs3b
  have hs3b_pc : s3b.pc = base + BitVec.ofNat 64 (4 * 30) := by
    simp only [hs3b, SymState.toState_pc, psSymFCInit.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 29)) (BitVec.ofNat 64 (4 * 1))
  have hs3b_8 : s3b.getReg .x8 = BitVec.ofNat 64 33 := by
    simp only [hs3b, SymState.toState_getReg, psSymFCInit.res, RegFile.get, E.eval]
  have hregsFCI : RegsPreserved psBodyClob s3 s3b := SymState.regsPreserved psPresFCInit s3 _
  have hmemFCI : ∀ a, s3b.getMem a = s3.getMem a := SymState.memEq_of_nil psMemFCInit s3 _
  have hs3b_limbs : LimbsAt s3b ls3 := fun i hi => by
    have := hlimbs3 i hi; unfold MachineState.getWord32; simp only [hmemFCI]; exact this
  have hmem13b_limbs : ∀ wa : Word, (wa.toNat < 0x1600 ∨ 0x1700 ≤ wa.toNat) → s3b.getMem wa = s1.getMem wa :=
    fun wa hwa => by rw [hmemFCI, hmem3 wa hwa, hmem2 wa hwa]
  obtain ⟨s4, kfc, cyfc, ls4, hkfc, hcyfc, hfcst, hs4pc, hlen4, hok4, hlimbs4, hof4, hregs4, hmem4⟩ :=
    ps_fchunk_loop hcode hma p hp 33 33 rfl (by decide) ls3 s3b hs3b_pc hs3b_8
      (memEq_narrSigAt (memEq_of_limbs hmem13b_limbs) hnarr1) hlen3 hok3 hs3b_limbs hof3
  have hmem14_limbs : ∀ wa : Word, (wa.toNat < 0x1600 ∨ 0x1700 ≤ wa.toNat) → s4.getMem wa = s1.getMem wa :=
    fun wa hwa => by rw [hmem4 wa hwa, hmem13b_limbs wa hwa]
  -- 4a. ps_s1rem
  obtain ⟨s5, ls5, hs1r, hs5pc, hlen5, hok5, hlimbs5, hof5, hregs5, hmem5⟩ :=
    ps_s1rem hcode hma p hp ls4 s4 hs4pc (memEq_narrSigAt (memEq_of_limbs hmem14_limbs) hnarr1) hlen4 hok4 hlimbs4 hof4
  have hmem15_limbs : ∀ wa : Word, (wa.toNat < 0x1600 ∨ 0x1700 ≤ wa.toNat) → s5.getMem wa = s1.getMem wa :=
    fun wa hwa => by rw [hmem5 wa hwa, hmem14_limbs wa hwa]
  -- 4b. ps_s1c
  obtain ⟨s6, ls6, hs1c, hs6pc, hlen6, hok6, hlimbs6, hof6, hregs6, hmem6⟩ :=
    ps_s1c hcode hma p hp ls5 s5 hs5pc (memEq_narrSigAt (memEq_of_limbs hmem15_limbs) hnarr1) hlen5 hok5 hlimbs5 hof5
  have hmem16_limbs : ∀ wa : Word, (wa.toNat < 0x1600 ∨ 0x1700 ≤ wa.toNat) → s6.getMem wa = s1.getMem wa :=
    fun wa hwa => by rw [hmem6 wa hwa, hmem15_limbs wa hwa]
  -- 5. ps_ctr
  obtain ⟨s7, ls7, hctrst, hs7pc, hlen7, hok7, hlimbs7, hof7, hregs7, hmem7⟩ :=
    ps_ctr hcode hma p hp ls6 s6 hs6pc
      (memEq_roData (memEq_of_limbs hmem16_limbs) hro1)
      (memEq_ctrsAt (memEq_of_limbs hmem16_limbs) hctrs1)
      hlen6 hok6 hlimbs6 hof6
  have hmem17_limbs : ∀ wa : Word, (wa.toNat < 0x1600 ∨ 0x1700 ≤ wa.toNat) → s7.getMem wa = s1.getMem wa :=
    fun wa hwa => by rw [hmem7 wa hwa, hmem16_limbs wa hwa]
  -- 6a. psBlkWLInit + ps_wlimbs_loop + ps_wtop
  have hsubWLI : CodeAt image (base + BitVec.ofNat 64 (4 * 118)) psBlkWLInit := ps_sub hcode 118 3 (by decide)
  have hstWLI : Steps image _ 3 3 _ := Steps.of_eq (symRun_reloc psSymWLInit psIndepWLInit hsubWLI s7 hs7pc trivial) rfl rfl
  set s7b := psSymWLInit.res.st.toState s7 (psSymWLInit.res.pc.eval s7 + (base + BitVec.ofNat 64 (4 * 118) - 0x1000#64)) with hs7b
  have hs7b_pc : s7b.pc = base + BitVec.ofNat 64 (4 * 121) := by
    simp only [hs7b, SymState.toState_pc, psSymWLInit.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 118)) (BitVec.ofNat 64 (4 * 3))
  have hs7b_8 : s7b.getReg .x8 = BitVec.ofNat 64 0 := by
    simp only [hs7b, SymState.toState_getReg, psSymWLInit.res, RegFile.get, E.eval]
  have hs7b_9 : s7b.getReg .x9 = BitVec.ofNat 64 0 := by
    simp only [hs7b, SymState.toState_getReg, psSymWLInit.res, RegFile.get, E.eval]
  have hs7b_18 : s7b.getReg .x18 = BitVec.ofNat 64 36 := by
    simp only [hs7b, SymState.toState_getReg, psSymWLInit.res, RegFile.get, E.eval]
  have hregsWLI : RegsPreserved psBodyClob s7 s7b := SymState.regsPreserved psPresWLInit s7 _
  have hmemWLI : ∀ a, s7b.getMem a = s7.getMem a := SymState.memEq_of_nil psMemWLInit s7 _
  have hs7b_limbs : LimbsAt s7b ls7 := fun i hi => by
    have := hlimbs7 i hi; unfold MachineState.getWord32; simp only [hmemWLI]; exact this
  have hmem17b_limbs : ∀ wa : Word, (wa.toNat < 0x1600 ∨ 0x1700 ≤ wa.toNat) → s7b.getMem wa = s1.getMem wa :=
    fun wa hwa => by rw [hmemWLI, hmem17_limbs wa hwa]
  have hsig_s7b : ∀ b, 0 ≤ b → b < 8 * S_BYTES → SigBit s7b b = false := fun b _ hb => by
    unfold SigBit sigW
    rw [hmem17b_limbs _ (by rw [BitVec.toNat_ofNat]; unfold S_BYTES at hb; omega)]
    exact hsig_s1 b hb
  obtain ⟨s8, kwl, hkwl, hwl, hs8pc, hs8_9, hlo8, hzero8, hregs8, hmem8⟩ :=
    ps_wlimbs_loop hcode hpb p hp ls7 hlen7 hok7 hof7 35 0 (by decide) s7b hs7b_pc hs7b_8 hs7b_9 hs7b_18
      hs7b_limbs (fun _ h => by omega) hsig_s7b
  have hlimbs8 : LimbsAt s8 ls7 := limbsAt_of_sigOnly_memEq hmem8 hs7b_limbs
  obtain ⟨s9, kwt, hkwt, hwt, hs9pc, hs9_9, hlo9, hzero9, hregs9, hmem9⟩ :=
    ps_wtop hcode hpb p hp ls7 hlen7 hok7 hof7 s8 hs8pc hs8_9 hlimbs8 hlo8 hzero8
  -- 7. ps_r97
  have hmem19 : MemEqOutside packBodyRanges s1 s9 :=
    (memEq_of_limbs hmem17b_limbs).trans (memEq_sigOnly_to_body (hmem8.trans hmem9))
  obtain ⟨s10, kr97, hkr97, hr97, hs10pc, hs10_9, hlo10, hzero10, hregs10, hmem10⟩ :=
    ps_r97 hcode hpb p s9 hs9pc hs9_9 (memEq_narrSigAt hmem19 hnarr1) hlo9 hzero9
  -- 8. psBlkWLoInit + ps_wlo_loop
  have hsubWLoI : CodeAt image (base + BitVec.ofNat 64 (4 * 152)) psBlkWLoInit := ps_sub hcode 152 3 (by decide)
  have hstWLoI : Steps image _ 3 3 _ := Steps.of_eq (symRun_reloc psSymWLoInit psIndepWLoInit hsubWLoI s10 hs10pc trivial) rfl rfl
  set s10b := psSymWLoInit.res.st.toState s10 (psSymWLoInit.res.pc.eval s10 + (base + BitVec.ofNat 64 (4 * 152) - 0x1000#64)) with hs10b
  have hs10b_pc : s10b.pc = base + BitVec.ofNat 64 (4 * 155) := by
    simp only [hs10b, SymState.toState_pc, psSymWLoInit.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 152)) (BitVec.ofNat 64 (4 * 3))
  have hs10b_8 : s10b.getReg .x8 = BitVec.ofNat 64 0 := by
    simp only [hs10b, SymState.toState_getReg, psSymWLoInit.res, RegFile.get, E.eval]
  have hs10b_9 : s10b.getReg .x9 = BitVec.ofNat 64 (wloBitPos 0) := by
    simp only [hs10b, SymState.toState_getReg, psSymWLoInit.res, RegFile.get, E.eval, BinOp.eval, hs10_9]
    rfl
  have hs10b_18 : s10b.getReg .x18 = BitVec.ofNat 64 177 := by
    simp only [hs10b, SymState.toState_getReg, psSymWLoInit.res, RegFile.get, E.eval]
  have hregsWLoI : RegsPreserved psBodyClob s10 s10b := SymState.regsPreserved psPresWLoInit s10 _
  have hmemWLoI : ∀ a, s10b.getMem a = s10.getMem a := SymState.memEq_of_nil psMemWLoInit s10 _
  have hmem1_10b : MemEqOutside packBodyRanges s1 s10b :=
    (hmem19.trans (memEq_sigOnly_to_body hmem10)).trans (fun a _ => hmemWLoI a)
  have hsig10b_lo : ∀ b < wloBitPos 0, SigBit s10b b = sigBit p b := fun b hb => by
    unfold SigBit; rw [hmemWLoI]; exact hlo10 b hb
  have hsig10b_zero : ∀ b, wloBitPos 0 ≤ b → b < 8 * S_BYTES → SigBit s10b b = false := fun b hb1 hb2 => by
    unfold SigBit; rw [hmemWLoI]; exact hzero10 b hb1 hb2
  obtain ⟨s11, kwlo, hkwlo, hwlo, hs11pc, hlo11, hzero11, hregs11, hmem11⟩ :=
    ps_wlo_loop hcode hpb p 176 0 (by decide) s10b hs10b_pc hs10b_8 hs10b_9 hs10b_18
      (memEq_narrSigAt hmem1_10b hnarr1) hsig10b_lo hsig10b_zero
  have hwlo_bd : wloRemBudget 0 = 11009 := by decide
  -- 9. Epilogue
  have hmem1_11 : MemEqOutside packBodyRanges s1 s11 :=
    hmem1_10b.trans (memEq_sigOnly_to_body hmem11)
  have hregs1_11 : RegsPreserved psBodyClob s1 s11 :=
    (((((((((((hregs2.trans hregs3 (fun _ h => h) (fun _ h => h)).trans
      hregsFCI (fun _ h => h) (fun _ h => h)).trans
      hregs4 (fun _ h => h) (fun _ h => h)).trans
      hregs5 (fun _ h => h) (fun _ h => h)).trans
      hregs6 (fun _ h => h) (fun _ h => h)).trans
      hregs7 (fun _ h => h) (fun _ h => h)).trans
      hregsWLI (fun _ h => h) (fun _ h => h)).trans
      hregs8 (fun _ h => h) (fun _ h => h)).trans
      hregs9 (fun _ h => h) (fun _ h => h)).trans
      hregs10 (fun _ h => h) (fun _ h => h)).trans
      hregsWLoI (fun _ h => h) (fun _ h => h)).trans
      hregs11 (fun _ h => h) (fun _ h => h)
  have hstk11 : StackSaved s sp s11 :=
    stackSaved_pres hsp_lo hstk1 (hregs1_11 .x2 (by decide)) hmem1_11
  have hregsFull : RegsPreserved (.x2 :: psBodyClob) s s11 :=
    hregsPro.trans hregs1_11 (fun _ h => h) (fun r hr => List.mem_cons_of_mem _ hr)
  obtain ⟨t, hepi, htpc, hregsAll, hmemEpi⟩ :=
    ps_epilogue hcode s s11 hs11pc (by rw [hsp]; exact hsp_lo) (by rw [hsp]; exact hsp_hi)
      (by rw [hsp]; exact hsp8) (by rw [hsp]; exact hstk11) hregsFull
  have hmemAll : MemEqOutside (packSigRanges sp) s t :=
    ((memEq_stack_to_sig sp hmem1_stack).trans (memEq_body_to_sig sp hmem1_11)).trans (fun a _ => hmemEpi a)
  have hro_t : RoDataAt t := by
    have hro11 := memEq_roData hmem1_11 hro1
    intro off hoff
    rw [MemEqOutside.getByte (ranges := []) (fun a _ => hmemEpi a) (fun _ h => by cases h) _ (fun _ h => by cases h)]
    exact hro11 off hoff
  have hstepsAll :=
    (((((((((((((hpro.trans hzst).trans hfrst).trans hstFCI).trans hfcst).trans hs1r).trans hs1c).trans
      hctrst).trans hstWLI).trans hwl).trans hwt).trans hr97).trans hstWLoI).trans hwlo).trans hepi
  refine ⟨t,
    12 + (3 * 37) + 554 + 1 + kfc + 283 + 322 + 1109 + 3 + kwl + kwt + kr97 + 3 + kwlo + 9,
    12 + (3 * 37) + 776 + 1 + cyfc + 397 + 445 + 1553 + 3 + kwl + kwt + kr97 + 3 + kwlo + 9,
    by omega, by omega, Steps.of_eq hstepsAll (by omega) (by omega), htpc, hregsAll, hmemAll, hro_t, ?_⟩
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  have hb' : b < 8 * S_BYTES := by unfold S_BYTES at *; omega
  rw [readBuffer_sig_getLsbD t hb', getLsbD_encodeSig p b hb']
  have hsb : SigBit t b = SigBit s11 b := by unfold SigBit; rw [hmemEpi]
  rw [hsb]
  by_cases hlt : b < 22807
  · exact hlo11 b hlt
  · rw [hzero11 b (by omega) hb']
    unfold sigBit
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem packSig_simRun {image : Image} {base : Word}
    (hcode : CodeAt image base packSigCode)
    (hma : CodeAt image (base - 0x84#64) mulAddLimbsCode)
    (hpb : CodeAt image (base - 0x54#64) putBitsCode)
    (s : MachineState) (hpc : s.pc = base)
    (hsp_lo : 0x10000 ≤ (s.getReg .x2).toNat)
    (hsp_hi : (s.getReg .x2).toNat ≤ RODATA_LO)
    (hsp8 : (s.getReg .x2).toNat % 8 = 0)
    (hro : RoDataAt s)
    (p : ParsedSig) (hp : Encodable p)
    (hctrs : CtrsAt s p.ctrsHt) (hnarr : NarrSigAt s p)
    (hsig0 : readBuffer s LAYOUT_SIG S_BYTES = 0) :
    SimRun image s (pure (encodeSig p)) 27299
      (fun t out c =>
        c.steps ≤ 27299 ∧ c.cycles ≤ 32996 ∧ c.blocks = 0 ∧ c.calls = 0 ∧
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        RegsPreserved packSigClob s t ∧
        MemEqOutside (packSigRanges (s.getReg .x2)) s t ∧
        RoDataAt t ∧
        readBuffer t LAYOUT_SIG S_BYTES = out) := by
  obtain ⟨t, k, cyc, hk, hcyc, hst, htpc, hregs, hmem, hro_t, hsig_t⟩ :=
    packSig_spec hcode hma hpb s hpc hsp_lo hsp_hi hsp8 hro p hp hctrs hnarr hsig0
  exact (SimRun.of_steps_val (encodeSig p) hst).conseq hk
    (fun u out c ⟨hu, ho, hc⟩ _ => by
      subst hu ho hc
      exact ⟨hk, hcyc, rfl, rfl, htpc, hregs, hmem, hro_t, hsig_t⟩)

theorem packSig_sign_spec
    (s : MachineState) (hpc : s.pc = SG_PC_pack_sig)
    (hsp_lo : 0x10000 ≤ (s.getReg .x2).toNat)
    (hsp_hi : (s.getReg .x2).toNat ≤ RODATA_LO)
    (hsp8 : (s.getReg .x2).toNat % 8 = 0)
    (hro : RoDataAt s)
    (p : ParsedSig) (hp : Encodable p)
    (hctrs : CtrsAt s p.ctrsHt) (hnarr : NarrSigAt s p)
    (hsig0 : readBuffer s LAYOUT_SIG S_BYTES = 0) :
    ∃ t : MachineState, ∃ k cyc : Nat,
      k ≤ 27299 ∧ cyc ≤ 32996 ∧ cyc ≤ 45000 ∧ Steps signImage s k cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved packSigClob s t ∧
      MemEqOutside (packSigRanges (s.getReg .x2)) s t ∧
      RoDataAt t ∧
      readBuffer t LAYOUT_SIG S_BYTES = encodeSig p := by
  have hma : CodeAt signImage (SG_PC_pack_sig - 0x84#64) mulAddLimbsCode := by
    rw [show SG_PC_pack_sig - 0x84#64 = SG_PC_muladd_limbs from rfl]
    exact codeAt_SG_muladd_limbs
  have hpb : CodeAt signImage (SG_PC_pack_sig - 0x54#64) putBitsCode := by
    rw [show SG_PC_pack_sig - 0x54#64 = SG_PC_put_bits from rfl]
    exact codeAt_SG_put_bits
  obtain ⟨t, k, cyc, hk, hcyc, hst, htpc, hregs, hmem, hro_t, hsig_t⟩ :=
    packSig_spec codeAt_SG_pack_sig hma hpb s hpc hsp_lo hsp_hi hsp8 hro p hp hctrs hnarr hsig0
  exact ⟨t, k, cyc, hk, hcyc, by omega, hst, htpc, hregs, hmem, hro_t, hsig_t⟩

end ShrincsGolfCandidate.Cubic3S.Machine.SigPack
