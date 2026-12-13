import ShrincsGolfCandidate.Match.Machine.SrChain
import ShrincsGolfCandidate.Match.Machine.SrBatchNeed

section E1SrLink

/-! # Tree search, part 2: `ms_link` and `ms_read` -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

variable {image : Image} {b : Word} {T : Tab}

/-! ### A bucket with one more entry, without the machine -/

/-- A field that was 0 gets the value `v`. -/
theorem or_fld {w : Word} {f v : Nat} (hf : f = 32 ∨ f = 48) (hv : v < 2 ^ 16) (h : w.toNat / 2 ^ f % 2 ^ 16 = 0) : (w ||| BitVec.ofNat 64 v <<< f).toNat = w.toNat + 2 ^ f * v := by
  have e : (BitVec.ofNat 64 v <<< f : Word).toNat = 2 ^ f * v := by
    rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt]
    rcases hf with rfl | rfl <;> omega
  have a0 : w &&& BitVec.ofNat 64 v <<< f = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, e]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, show (0#64 : Word).toNat = 0 from rfl, Nat.zero_testBit, Nat.testBit_two_pow_mul]
    by_cases c : f ≤ i
    · by_cases c' : i - f < 16
      · have := congrArg (fun n => n.testBit (i - f)) h
        simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.zero_testBit, c', decide_true, Bool.true_and] at this
        rw [show i = i - f + f by omega, this, Bool.false_and]
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega : 16 ≤ i - f))), Bool.and_false, Bool.and_false]
    · simp [c]
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ a0, BitVec.toNat_add, e, Nat.mod_eq_of_lt]
  have := w.isLt
  rcases hf with rfl | rfl <;> omega

theorem hd1_lt {l : List Nat} {n : Nat} (h : ∀ k ∈ l, k < n) : hd1 l ≤ n := by
  cases l with
  | nil => exact Nat.zero_le _
  | cons k l => exact h k List.mem_cons_self

theorem chain_snoc {f : Nat} {s t : MachineState} {eb j : Nat} : ∀ {l : List Nat}, l.Nodup → Chain f s eb l → fld f t eb j = 0 → (∀ k ∈ l, fld f t eb k = if l.getLast? = some k then j + 1 else fld f s eb k) →
    Chain f t eb (l ++ [j])
  | [], _, _, h0, _ => ⟨h0, trivial⟩
  | [k], _, _, h0, h => ⟨by rw [h k List.mem_cons_self]; simp [hd1], h0, trivial⟩
  | k :: k' :: l, hn, hc, h0, h => by
      have hn' := List.nodup_cons.mp hn
      have hl : (k :: k' :: l).getLast? = (k' :: l).getLast? := List.getLast?_cons_cons
      refine ⟨?_, chain_snoc hn'.2 hc.2 h0 fun z hz => by rw [h z (List.mem_cons_of_mem _ hz), hl]⟩
      rw [h k List.mem_cons_self, hl, if_neg (fun e => hn'.1 (List.mem_of_getLast? e))]
      exact hc.1

theorem inB_snoc {bt x j : Nat} {es : List PEnt} {L : List Nat} : inB bt es (L ++ [j]) x = if (es.getD j default).v.toNat % 2 ^ bt = x then inB bt es L x ++ [j] else inB bt es L x := by
  unfold inB
  rw [List.filter_append, List.filter_cons, List.filter_nil]
  by_cases c : (es.getD j default).v.toNat % 2 ^ bt = x
  · rw [if_pos c, if_pos (by simpa using c)]
  · rw [if_neg c, if_neg (by simpa using c), List.append_nil]

/-- What `ms_link` does to the memory: the bucket word `x`, and the field of the last entry of its list `l`. -/
structure Lnk (f B eb bt n j x : Nat) (l : List Nat) (s t : MachineState) : Prop where
  bw : t.getMem (BitVec.ofNat 64 (B + 8 * x)) = BitVec.ofNat 64 (hd1 (l ++ [j]) + 2 ^ 32 * (j + 1))
  bo : ∀ y < 2 ^ bt, y ≠ x → t.getMem (BitVec.ofNat 64 (B + 8 * y)) = s.getMem (BitVec.ofNat 64 (B + 8 * y))
  v0 : ∀ k < n, t.getMem (BitVec.ofNat 64 (eb + 24 * k)) = s.getMem (BitVec.ofNat 64 (eb + 24 * k))
  v1 : ∀ k < n, t.getMem (BitVec.ofNat 64 (eb + 24 * k + 8)) = s.getMem (BitVec.ofNat 64 (eb + 24 * k + 8))
  v2 : ∀ k < n, lw t eb k = lw s eb k + if l.getLast? = some k then 2 ^ f * (j + 1) else 0

theorem Lnk.spec {f B eb bt j : Nat} {es : List PEnt} {L : List Nat} {s t : MachineState} (h : Lnk f B eb bt es.length j ((es.getD j default).v.toNat % 2 ^ bt) (inB bt es L ((es.getD j default).v.toNat % 2 ^ bt)) s t)
    (hf : f = 32 ∨ f = 48) (hE : EntsAt s eb es) (h16 : es.length < 2 ^ 16) (hj : j < es.length) (hL : ∀ k ∈ L, k < es.length) (hn : L.Nodup) (hjL : j ∉ L) (h0 : fld f s eb j = 0)
    (hB : Bkts f s B eb bt es L) :
    EntsAt t eb es ∧ Bkts f t B eb bt es (L ++ [j]) ∧ (∀ g, g = 32 ∨ g = 48 → g ≠ f → SameF g s t eb es.length) ∧ ∀ k < es.length, k ∉ L → fld f t eb k = fld f s eb k := by
  generalize hx : (es.getD j default).v.toNat % 2 ^ bt = x at *
  have hx2 : x < 2 ^ bt := by rw [← hx]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have inL : ∀ {y k}, k ∈ inB bt es L y → k ∈ L := fun hk => (List.mem_filter.mp hk).1
  obtain ⟨-, hC⟩ := hB x hx2
  -- the last entry of the list had 0 in the field
  have last0 : ∀ {l : List Nat} {k}, Chain f s eb l → l.getLast? = some k → fld f s eb k = 0 := by
    intro l
    induction l with
    | nil => intro k _ h; simp at h
    | cons a l ih =>
      intro k hc hk
      cases l with
      | nil => simp at hk; rw [← hk]; exact hc.1
      | cons a' l => rw [List.getLast?_cons_cons] at hk; exact ih hc.2 hk
  have lt64 : ∀ k, lw s eb k < 2 ^ 64 := fun k => (s.getMem _).isLt
  have key : ∀ k < es.length, lw t eb k % 2 ^ 32 = lw s eb k % 2 ^ 32 ∧ (∀ g, g = 32 ∨ g = 48 → g ≠ f → fld g t eb k = fld g s eb k) ∧
      fld f t eb k = if (inB bt es L x).getLast? = some k then j + 1 else fld f s eb k := by
    intro k hk
    have e := h.v2 k hk
    by_cases c : (inB bt es L x).getLast? = some k
    · rw [if_pos c] at e ⊢
      have z := last0 hC c
      have l64 := lt64 k
      unfold fld at z ⊢
      rw [e]
      rcases hf with rfl | rfl
      · exact ⟨by omega, fun g hg hne => by obtain rfl : g = 48 := by omega
                                            omega, by omega⟩
      · exact ⟨by omega, fun g hg hne => by obtain rfl : g = 32 := by omega
                                            omega, by omega⟩
    · rw [if_neg c, Nat.add_zero] at e
      rw [if_neg c]; unfold fld; rw [e]; exact ⟨rfl, fun _ _ _ => rfl, rfl⟩
  have notlast : ∀ k, k ∉ inB bt es L x → (inB bt es L x).getLast? ≠ some k := fun k hk e => hk (List.mem_of_getLast? e)
  refine ⟨fun k hk => ?_, fun y hy => ?_, fun g hg hne k hk => (key k hk).2.1 g hg hne, fun k hk hkL => ?_⟩
  · obtain ⟨⟨a1, a2, a3⟩, a4, a5⟩ := hE k hk
    exact ⟨⟨(h.v0 k hk).trans a1, (h.v1 k hk).trans a2, a3⟩, (key k hk).1.trans a4, a5⟩
  · rw [inB_snoc, hx]
    by_cases c : x = y
    · subst c
      rw [if_pos rfl]
      refine ⟨by rw [h.bw, List.reverse_append]; rfl, chain_snoc (hn.filter _) hC ?_ fun k hk => (key k (hL k (inL hk))).2.2⟩
      rw [(key j hj).2.2, if_neg (notlast j (fun e => hjL (inL e)))]; exact h0
    · rw [if_neg c]
      refine ⟨(h.bo y hy (Ne.symm c)).trans (hB y hy).1, (hB y hy).2.congr fun k hk => ?_⟩
      rw [(key k (hL k (inL hk))).2.2, if_neg (notlast k (fun e => c ?_))]
      have e1 := (List.mem_filter.mp hk).2
      have e2 := (List.mem_filter.mp e).2
      simp only [beq_iff_eq] at e1 e2
      omega
  · rw [(key k hk).2.2, if_neg (notlast k (fun e => hkL (inL e)))]

/-! ### `ms_link` -/

shrincs_block lk1 := symRun {} (CODE_ms_link.take 15) 0x1000#64 15
shrincs_block lk2 := symRun {} ((CODE_ms_link.drop 15).take 2) 0x1000#64 2
shrincs_block lk3 := symRun { noAlias := true } ((CODE_ms_link.drop 18).take 14) 0x1000#64 14

theorem lo0_toNat (v : Node) : (nodeLo0 v).toNat = v.toNat % 2 ^ 64 := by unfold nodeLo0; rw [BitVec.extractLsb'_toNat]; simp

theorem bucket_no (v : Node) {β : Nat} (h : β ≤ 20) : (nodeLo0 v &&& BitVec.ofNat 64 (2 ^ β - 1)) <<< 3 = BitVec.ofNat 64 (8 * (v.toNat % 2 ^ β)) := by
  have l : 2 ^ β ≤ 2 ^ 20 := Nat.pow_le_pow_right (by omega) h
  have m := Nat.mod_lt v.toNat (Nat.two_pow_pos β)
  rw [bv_and_mask_eq _ _ (by omega), lo0_toNat, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega)), bv_shl_ofNat_eq _ 3 (by omega) (by omega), Nat.mul_comm]; rfl

/-- First and last in one word. -/
theorem two_halves {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) : BitVec.ofNat 64 x ||| BitVec.ofNat 64 y <<< 32 = BitVec.ofNat 64 (x + 2 ^ 32 * y) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega),
    Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hx]; omega
theorem lowHalf {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) : (BitVec.ofNat 64 (x + 2 ^ 32 * y) <<< 32) >>> 32 = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
theorem highHalf {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) : BitVec.ofNat 64 (x + 2 ^ 32 * y) >>> 32 = BitVec.ofNat 64 y := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), Nat.shiftRight_eq_div_pow]; omega

namespace Compact

theorem m24 (x : Nat) : BitVec.ofNat 64 x * 24#64 = BitVec.ofNat 64 (24 * x) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega

shrincs_block lk1 := symRun {} (linkCode.take 14) 0x1000#64 14
shrincs_block lk2 := symRun {} ((linkCode.drop 14).take 1) 0x1000#64 1
shrincs_block lk3 := symRun { noAlias := true } ((linkCode.drop 16).take 8) 0x1000#64 8

private theorem ok_sw4 {a : Word} (h : Ok a) : a.toNat % 8 = 0 ∧ safeAccessValid (a + 4#64) 4 = true := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hav := safeAccessValid_accessValid h
  have hsw := safeAccessValid_safeWord h
  simp only [accessValid, rangeValid, Bool.and_eq_true, decide_eq_true_eq] at hav
  unfold SafeWord VM_LO VM_HI at hsw
  have ha : (a + 4#64).toNat = a.toNat + 4 := by rw [BitVec.toNat_add]; simp; omega
  refine ⟨by omega, safeAccessValid_of_nat _ 4 (by rw [ha]; omega) (by rw [ha]; omega) ?_⟩
  unfold SafeWord VM_LO VM_HI; rw [ha]
  rcases hsw with hsw | hsw
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

private theorem replaceWord32_hi {x y z : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) (hz : z < 2 ^ 32) :
    replaceWord32 (BitVec.ofNat 64 (x + 2 ^ 32 * y)) 1 ((BitVec.ofNat 64 z).truncate 32) = BitVec.ofNat 64 (x + 2 ^ 32 * z) := by
  unfold replaceWord32
  apply BitVec.eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_shiftLeft, BitVec.zeroExtend, BitVec.truncate,
    BitVec.toNat_setWidth, Nat.testBit_or, Nat.testBit_and]
  have hm : (~~~((0xFFFFFFFF#64 : Word) <<< (1 * 32))).toNat = 2 ^ 32 - 1 := by decide
  rw [hm, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega : z < 2 ^ 32), Nat.mod_eq_of_lt (by omega : z < 2 ^ 64), Nat.one_mul,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : z * 2 ^ 32 < 2 ^ 64),
      Nat.mul_comm z (2 ^ 32), Nat.add_comm x (2 ^ 32 * y), Nat.add_comm x (2 ^ 32 * z),
      Nat.two_pow_add_eq_or_of_lt hx, Nat.two_pow_add_eq_or_of_lt hx,
      Nat.testBit_or, Nat.testBit_or, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]
  by_cases h32 : i < 32
  · simp [h32, show ¬ i ≥ 32 by omega]
  · have hx0 : x.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [h32, show i ≥ 32 by omega, hx0]

private theorem replaceWord32_lo {x y z : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) (hz : z < 2 ^ 32) :
    replaceWord32 (BitVec.ofNat 64 (x + 2 ^ 32 * y)) 0 ((BitVec.ofNat 64 z).truncate 32) = BitVec.ofNat 64 (z + 2 ^ 32 * y) := by
  unfold replaceWord32
  apply BitVec.eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [BitVec.toNat_or, BitVec.toNat_and, BitVec.toNat_shiftLeft, BitVec.zeroExtend, BitVec.truncate,
    BitVec.toNat_setWidth, Nat.testBit_or, Nat.testBit_and]
  have hm : (~~~((0xFFFFFFFF#64 : Word) <<< (0 * 32))).toNat = (2 ^ 32 - 1) * 2 ^ 32 := by decide
  rw [hm, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega : z < 2 ^ 32), Nat.mod_eq_of_lt (by omega : z < 2 ^ 64), Nat.zero_mul,
      Nat.shiftLeft_eq, pow_zero, Nat.mul_one, Nat.mod_eq_of_lt (by omega : z < 2 ^ 64),
      Nat.mul_comm (2 ^ 32 - 1) (2 ^ 32), Nat.add_comm x (2 ^ 32 * y), Nat.add_comm z (2 ^ 32 * y),
      Nat.two_pow_add_eq_or_of_lt hx, Nat.two_pow_add_eq_or_of_lt hz,
      Nat.testBit_or, Nat.testBit_or, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]
  by_cases h32 : i < 32
  · simp [show ¬ i ≥ 32 by omega]
  · have hx0 : x.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))
    have hz0 : z.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hz (Nat.pow_le_pow_right (by omega) (by omega)))
    by_cases h64 : i < 64
    · simp [show i ≥ 32 by omega, show i - 32 < 32 by omega, hx0, hz0]
    · have hy0 : y.testBit (i - 32) = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [show i ≥ 32 by omega, show ¬ i - 32 < 32 by omega, hx0, hz0, hy0]

theorem link_core (hc : CodeAt image b linkCode) (h : TabOK T) {s : MachineState} {i j f B β : Nat} {es : List PEnt} {L : List Nat} (hpc : s.pc = b) (hi : T.Nd i) (hA : AtN T s i) (hβ : β ≤ 20)
    (w5 : s.getMem (BitVec.ofNat 64 (T.row i + 8 * 5)) = T.w i.log2 5) (hB : BitVec.ofNat 64 i <<< (T.w i.log2 5).toNat + s.getReg .x15 = BitVec.ofNat 64 B) (B8 : B % 8 = 0)
    (B0 : srTabLo ≤ B) (B1 : B + 8 * 2 ^ β ≤ srTabHi) (hf : f = 32 ∨ f = 48) (r14 : s.getReg .x14 = BitVec.ofNat 64 f)
    (r13 : s.getReg .x13 = BitVec.ofNat 64 (T.eb i)) (r31 : s.getReg .x31 = BitVec.ofNat 64 (2 ^ β - 1)) (r10 : s.getReg .x10 = BitVec.ofNat 64 j)
    (hE : EntsAt s (T.eb i) es) (hR : es.length ≤ T.room i) (hj : j < es.length) (hL : ∀ k ∈ L, k < es.length) (hn : L.Nodup) (hjL : j ∉ L) (h0 : fld f s (T.eb i) j = 0)
    (hBk : Bkts f s B (T.eb i) β es L) :
    ∃ t, Run image s t 30 ∧ t.getReg .x30 = BitVec.ofNat 64 (8 * ((es.getD j default).v.toNat % 2 ^ β)) ∧ EntsAt t (T.eb i) es ∧ Bkts f t B (T.eb i) β es (L ++ [j]) ∧
      (∀ g, g = 32 ∨ g = 48 → g ≠ f → SameF g s t (T.eb i) es.length) ∧ (∀ k < es.length, k ∉ L → fld f t (T.eb i) k = fld f s (T.eb i) k) ∧
      Ret s t [.x5, .x6, .x7, .x10, .x28, .x29, .x30] [(B, B + 8 * 2 ^ β), (T.eb i, T.eb i + 24 * es.length)] := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨-, e8, e0, eB⟩ := h.eb i hi
  have h16 := (h.cap i hi).2.2
  have sh := h.sh i hi
  obtain ⟨⟨E0, -, -⟩, -⟩ := hE j hj
  have LS := fun t H => Lnk.spec (t := t) H hf hE (by omega) hj hL hn hjL h0 hBk
  generalize hx : (es.getD j default).v.toNat % 2 ^ β = x at *
  have hx2 : x < 2 ^ β := by rw [← hx]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  obtain ⟨W, hC⟩ := hBk x hx2
  generalize hl : inB β es L x = l at *
  have ll : ∀ k ∈ l, k < es.length := fun k hk => hL k (by rw [← hl] at hk; exact (List.mem_filter.mp hk).1)
  have d1 : hd1 l < 2 ^ 32 := by have := hd1_lt ll; omega
  have d2 : hd1 l.reverse < 2 ^ 32 := by have := hd1_lt (l := l.reverse) (n := es.length) (fun k hk => ll k (List.mem_reverse.mp hk)); omega
  have v5 := rowOk h hi (k := 5) (by omega)
  rw [← ad8 _ (8 * 5), ← hA.2] at v5 w5
  have a1 : s.getReg .x13 + s.getReg .x10 * 24#64 = BitVec.ofNat 64 (T.eb i + 24 * j) := by rw [r13, r10, m24, ad8]
  have a2 : (s.getMem (s.getReg .x13 + s.getReg .x10 * 24#64) &&& s.getReg .x31) <<< 3 = BitVec.ofNat 64 (8 * x) := by rw [a1, E0, r31, bucket_no _ hβ, hx]
  have a3 : s.getReg .x8 <<< ((s.getMem (s.getReg .x9 + 40#64)).toNat % 64) + s.getReg .x15 + (s.getMem (s.getReg .x13 + s.getReg .x10 * 24#64) &&& s.getReg .x31) <<< 3 =
      BitVec.ofNat 64 (B + 8 * x) := by
    rw [a2, show s.getMem (s.getReg .x9 + 40#64) = _ from w5, Nat.mod_eq_of_lt sh, hA.1, hB, ad8]
  obtain ⟨u, hu_st, hu_pc, hu_rg, u10, u30, u6, u29, u7, mu⟩ : ∃ u, SafeSteps image s 14 17 u ∧ u.pc = ad (b) (if hd1 l + 2 ^ 32 * hd1 l.reverse = 0 then 14 else 16) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x29, .x30] s u ∧
      u.getReg .x10 = BitVec.ofNat 64 (j + 1) ∧ u.getReg .x30 = BitVec.ofNat 64 (8 * x) ∧ u.getReg .x6 = BitVec.ofNat 64 (B + 8 * x) ∧ u.getReg .x29 = 24#64 ∧
      u.getReg .x7 = BitVec.ofNat 64 (hd1 l + 2 ^ 32 * hd1 l.reverse) ∧
      ∀ a, u.getMem a = if a = BitVec.ofNat 64 (B + 8 * x) then BitVec.ofNat 64 (hd1 l + 2 ^ 32 * (j + 1)) else s.getMem a := by
    have o1 : Ok (s.getReg .x13 + s.getReg .x10 * 24#64) := by rw [a1]; exact ok (by omega) (by omega)
    have o3 : Ok (s.getReg .x8 <<< ((s.getMem (s.getReg .x9 + 40#64)).toNat % 64) + s.getReg .x15 + (s.getMem (s.getReg .x13 + s.getReg .x10 * 24#64) &&& s.getReg .x31) <<< 3) :=
      (congrArg (fun a => safeAccessValid a 8) a3).trans (ok (x := B + 8 * x) (by omega) (by omega))
    obtain ⟨o3_al, o3_sw⟩ := ok_sw4 o3
    refine ⟨_, symRun_safe_reloc lk1 rfl (CodeAt.sub hc 0 14 (by decide)) s (codeA hpc hc)
      (by simp only [Result.obligsSafe, lk1.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨o3_al, o3_sw, o3, v5, o1⟩),
      ?_, SymState.regsPreserved rfl s _, ?_, a2, a3, rfl, ?_, fun a => ?_⟩
    · rw [SymState.toState_pc]; dsimp only [lk1.res, E.eval]
      refine pcF (c := CmpOp.ne.eval _ _) ?_ rfl rfl
      have e7 := (congrArg s.getMem a3).trans W
      refine (cN _ _).trans (not_congr ?_)
      refine (Eq.congr_left e7).trans ⟨fun e => ?_, fun e => by rw [e]⟩
      have := congrArg BitVec.toNat e
      rwa [bv_ofNat_toNat_of_lt (by omega)] at this
    · rw [← ad8 j 1, ← r10]; rfl
    · exact (congrArg s.getMem a3).trans W
    · simp only [SymState.toState_getMem, lk1.res, memEval, Addr.eval, E.eval, BinOp.eval, StoreKind.merge, BitVec.add_zero]
      have h3 : (3#64 : Word).toNat % 64 = 3 := rfl
      change (if a = _ then replaceWord32 (s.getMem _) 1 ((s.getReg .x10 + 1#64).truncate 32) else s.getMem a) = _
      rw [h3, a3, W, r10, ad8, replaceWord32_hi d1 d2 (by omega)]
  have vB : Ok (u.getReg .x6) := by rw [u6]; exact ok (by omega) (by omega)
  -- both ways end in a state with the memory of `Lnk`
  have fin : ∀ w n k p, SafeSteps image s n k w → n ≤ k → k ≤ 29 → w.pc = ad (b) p → RegsPreserved [.x5, .x6, .x7, .x10, .x28, .x29, .x30] s w →
      linkCode[p]? = some 0x00008067#32 → w.getReg .x30 = BitVec.ofNat 64 (8 * x) →
      Lnk f B (T.eb i) β es.length j x l s w → MemEqOutside [(B, B + 8 * 2 ^ β), (T.eb i, T.eb i + 24 * es.length)] s w → _ := fun w n k p hst hnk hk hpcw hrg hp w30 hk' hO =>
    have S := LS w hk'
    (⟨w.setPC (w.getReg .x1 &&& ~~~1#64), ⟨_, _, by omega, by omega, hst.trans (SafeSteps.of_ret hc p hp w hpcw)⟩, w30, S.1.congr (fun _ _ _ => rfl),
      Bkts.congr (s := w) (n := es.length) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun k hk => by
        rcases List.mem_append.mp hk with hk | hk
        · exact hL k hk
        · rw [List.mem_singleton.mp hk]; exact hj) S.2.1, S.2.2.1, S.2.2.2, congrArg (· &&& ~~~1#64) (hrg .x1 (by decide)), hrg, hO⟩ :
      ∃ t, Run image s t 30 ∧ t.getReg .x30 = BitVec.ofNat 64 (8 * x) ∧ EntsAt t (T.eb i) es ∧ Bkts f t B (T.eb i) β es (L ++ [j]) ∧
        (∀ g, g = 32 ∨ g = 48 → g ≠ f → SameF g s t (T.eb i) es.length) ∧ (∀ k < es.length, k ∉ L → fld f t (T.eb i) k = fld f s (T.eb i) k) ∧
        Ret s t [.x5, .x6, .x7, .x10, .x28, .x29, .x30] [(B, B + 8 * 2 ^ β), (T.eb i, T.eb i + 24 * es.length)])
  rcases List.eq_nil_or_concat l with rfl | ⟨l', z, rfl⟩
  · -- an empty bucket
    rw [if_pos (by rfl)] at hu_pc
    obtain ⟨w, hw, mw⟩ : ∃ w, Stp image (b) 1 15 [] u w ∧ ∀ a, w.getMem a = if a = BitVec.ofNat 64 (B + 8 * x) then BitVec.ofNat 64 (j + 1 + 2 ^ 32 * (j + 1)) else s.getMem a := by
      refine ⟨_, ⟨symRun_safe_reloc lk2 rfl (CodeAt.sub hc 14 1 (by decide)) u hu_pc (by
          simp only [Result.obligsSafe, lk2.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]
          exact lookup_ok vB),
        by rw [SymState.toState_pc]; dsimp only [lk2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl, SymState.regsPreserved rfl u _⟩, fun a => ?_⟩
      simp only [SymState.toState_getMem, lk2.res, memEval, Addr.eval, E.eval, BinOp.eval, StoreKind.merge, BitVec.add_zero]
      rw [u6, u10]
      by_cases ha : a = BitVec.ofNat 64 (B + 8 * x)
      · subst ha; simp only [if_pos rfl, mu]
        exact replaceWord32_lo (x := 0) (by decide) (by omega) (by omega)
      · simp only [if_neg ha, mu]
    have keep : ∀ a, a ≤ MEMORY_BYTES → a ≠ B + 8 * x → w.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha hne => by rw [mw, if_neg (ne' ha (by omega) hne)]
    refine fin w 15 18 15 (hu_st.trans hw.run) (by omega) (by omega) hw.pc (hu_rg.trans hw.regs (by decide) (by decide)) rfl ((hw.keep .x30).trans u30)
      ⟨by rw [mw, if_pos rfl]; rfl, fun y hy hne => keep _ (by omega) (by omega), fun k hk => keep _ (by omega) (by omega),
       fun k hk => keep _ (by omega) (by omega), fun k hk => ?_⟩ fun a ha => ?_
    · unfold lw; rw [keep _ (by omega) (by omega)]; simp
    · have a1 := ha _ List.mem_cons_self
      dsimp only at a1
      rw [mw, if_neg]
      rintro rfl; rw [tn (by omega)] at a1; omega
  · -- after the last entry `z`
    rw [List.concat_eq_append] at *
    have hz : z < es.length := ll z (by simp)
    have rz : hd1 (l' ++ [z]).reverse = z + 1 := by rw [List.reverse_append]; rfl
    rw [rz] at hu_pc u7 d2
    rw [if_neg (by omega)] at hu_pc
    have u14 := (hu_rg .x14 (by decide)).trans r14
    have u13 := (hu_rg .x13 (by decide)).trans r13
    have z1 : u.getReg .x7 >>> 32 + 18446744073709551615#64 = BitVec.ofNat 64 z := by rw [u7, highHalf d1 d2, dec1]
    have z2 : u.getReg .x13 + (u.getReg .x7 >>> 32 + 18446744073709551615#64) * u.getReg .x29 = BitVec.ofNat 64 (T.eb i + 24 * z) := by
      rw [z1, u29, m24, u13, ad8]
    have fz : fld f s (T.eb i) z = 0 := by
      have : ∀ m : List Nat, Chain f s (T.eb i) (m ++ [z]) → fld f s (T.eb i) z = 0 := fun m => by
        induction m with
        | nil => exact fun q => q.1
        | cons a m ih => exact fun q => ih q.2
      exact this l' hC
    have wz : u.getMem (BitVec.ofNat 64 (T.eb i + 24 * z) + 16#64) = s.getMem (BitVec.ofNat 64 (T.eb i + 24 * z + 16)) := by
      rw [ad8, mu, if_neg (ne' (by omega) (by omega) (by omega))]
    have f64 : (BitVec.ofNat 64 f : Word).toNat % 64 = f := by rw [bv_ofNat_toNat_of_lt (by omega)]; omega
    obtain ⟨w, hw_st, hw_pc, hw_rg, mw⟩ : ∃ w, SafeSteps image u 8 11 w ∧ w.pc = ad (b) 24 ∧ RegsPreserved [.x5, .x10, .x28] u w ∧
        ∀ a, w.getMem a = if a = BitVec.ofNat 64 (T.eb i + 24 * z + 16) then s.getMem (BitVec.ofNat 64 (T.eb i + 24 * z + 16)) ||| BitVec.ofNat 64 (j + 1) <<< f
                          else if a = BitVec.ofNat 64 (B + 8 * x) then BitVec.ofNat 64 (hd1 (l' ++ [z]) + 2 ^ 32 * (j + 1)) else s.getMem a := by
      have vZ := (congrArg (fun a => safeAccessValid (a + 16#64) 8) z2).trans ((congrArg (fun a => safeAccessValid a 8) (ad8 _ 16)).trans (ok (x := T.eb i + 24 * z + 16) (by omega) (by omega)))
      refine ⟨_, symRun_safe_reloc lk3 rfl (CodeAt.sub hc 16 8 (by decide)) u hu_pc (by simp only [Result.obligsSafe, lk3.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval]; exact vZ),
        by rw [SymState.toState_pc]; dsimp only [lk3.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl, SymState.regsPreserved rfl u _, fun a => ?_⟩
      simp only [SymState.toState_getMem, lk3.res, memEval, Addr.eval, E.eval, BinOp.eval]
      have h32 : (32#64 : Word).toNat % 64 = 32 := rfl
      change (if a = _ + 16#64 then u.getMem (_ + 16#64) ||| u.getReg .x10 <<< ((u.getReg .x14).toNat % 64) else u.getMem a) = _
      rw [h32, z2, wz, ad8, u10, u14, f64, mu]
    have keep : ∀ a, a ≤ MEMORY_BYTES → a ≠ B + 8 * x → a ≠ T.eb i + 24 * z + 16 → w.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha hne hne' => by
      rw [mw, if_neg (ne' ha (by omega) hne'), if_neg (ne' ha (by omega) hne)]
    have hh : hd1 (l' ++ [z] ++ [j]) = hd1 (l' ++ [z]) := by cases l' <;> rfl
    refine fin w 22 28 24 (hu_st.trans hw_st) (by omega) (by omega) hw_pc (hu_rg.trans hw_rg (by decide) (by decide)) rfl ((hw_rg .x30 (by decide)).trans u30)
      ⟨by rw [mw, if_neg (ne' (by omega) (by omega) (by omega)), if_pos rfl, hh], fun y hy hne => keep _ (by omega) (by omega) (by omega),
       fun k hk => keep _ (by omega) (by omega) (by omega), fun k hk => keep _ (by omega) (by omega) (by omega), fun k hk => ?_⟩ fun a ha => ?_
    · rw [List.getLast?_append, List.getLast?_singleton, Option.some_or]
      by_cases c : z = k
      · subst c
        rw [if_pos rfl]; unfold lw
        rw [mw, if_pos rfl]
        exact or_fld hf (by omega) fz
      · rw [if_neg (fun e => c (Option.some.inj e))]; unfold lw; rw [keep _ (by omega) (by omega) (by omega)]; rfl
    · have a1 := ha _ List.mem_cons_self
      have a2 := ha (T.eb i, T.eb i + 24 * es.length) (by simp)
      dsimp only at a1 a2
      rw [mw, if_neg, if_neg]
      · rintro rfl; rw [tn (by omega)] at a1; omega
      · rintro rfl; rw [tn (by omega)] at a2; omega



end Compact

/-- `ms_link`, from the one table word that it reads. `B`: buckets, with `β` bits. -/
theorem link_core (hc : SrAt image b) (h : TabOK T) {s : MachineState} {i j f B β : Nat} {es : List PEnt} {L : List Nat} (hpc : s.pc = ad b 434) (hi : T.Nd i) (hA : AtN T s i) (hβ : β ≤ 20)
    (w5 : s.getMem (BitVec.ofNat 64 (T.row i + 8 * 5)) = T.w i.log2 5) (hB : BitVec.ofNat 64 i <<< (T.w i.log2 5).toNat + s.getReg .x15 = BitVec.ofNat 64 B) (B8 : B % 8 = 0)
    (B0 : srTabLo ≤ B) (B1 : B + 8 * 2 ^ β ≤ srTabHi) (hf : f = 32 ∨ f = 48) (r14 : s.getReg .x14 = BitVec.ofNat 64 f)
    (r13 : s.getReg .x13 = BitVec.ofNat 64 (T.eb i)) (r31 : s.getReg .x31 = BitVec.ofNat 64 (2 ^ β - 1)) (r10 : s.getReg .x10 = BitVec.ofNat 64 j)
    (hE : EntsAt s (T.eb i) es) (hR : es.length ≤ T.room i) (hj : j < es.length) (hL : ∀ k ∈ L, k < es.length) (hn : L.Nodup) (hjL : j ∉ L) (h0 : fld f s (T.eb i) j = 0)
    (hBk : Bkts f s B (T.eb i) β es L) :
    ∃ t, Run image s t 30 ∧ t.getReg .x30 = BitVec.ofNat 64 (8 * ((es.getD j default).v.toNat % 2 ^ β)) ∧ EntsAt t (T.eb i) es ∧ Bkts f t B (T.eb i) β es (L ++ [j]) ∧
      (∀ g, g = 32 ∨ g = 48 → g ≠ f → SameF g s t (T.eb i) es.length) ∧ (∀ k < es.length, k ∉ L → fld f t (T.eb i) k = fld f s (T.eb i) k) ∧
      Ret s t [.x5, .x6, .x7, .x10, .x28, .x29, .x30] [(B, B + 8 * 2 ^ β), (T.eb i, T.eb i + 24 * es.length)] := by
  rcases hc.link with lc | lc
  case inr =>
    exact Compact.link_core lc h hpc hi hA hβ w5 hB B8 B0 B1 hf r14 r13 r31 r10 hE hR hj hL hn hjL h0 hBk
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨-, e8, e0, eB⟩ := h.eb i hi
  have h16 := (h.cap i hi).2.2
  have sh := h.sh i hi
  obtain ⟨⟨E0, -, -⟩, -⟩ := hE j hj
  have LS := fun t H => Lnk.spec (t := t) H hf hE (by omega) hj hL hn hjL h0 hBk
  generalize hx : (es.getD j default).v.toNat % 2 ^ β = x at *
  have hx2 : x < 2 ^ β := by rw [← hx]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  obtain ⟨W, hC⟩ := hBk x hx2
  generalize hl : inB β es L x = l at *
  have ll : ∀ k ∈ l, k < es.length := fun k hk => hL k (by rw [← hl] at hk; exact (List.mem_filter.mp hk).1)
  have d1 : hd1 l < 2 ^ 32 := by have := hd1_lt ll; omega
  have d2 : hd1 l.reverse < 2 ^ 32 := by have := hd1_lt (l := l.reverse) (n := es.length) (fun k hk => ll k (List.mem_reverse.mp hk)); omega
  have v5 := rowOk h hi (k := 5) (by omega)
  rw [← ad8 _ (8 * 5), ← hA.2] at v5 w5
  have a1 : s.getReg .x13 + (s.getReg .x10 <<< 1 + s.getReg .x10) <<< 3 = BitVec.ofNat 64 (T.eb i + 24 * j) := by rw [r13, r10, t24, ad8]
  have a2 : (s.getMem (s.getReg .x13 + (s.getReg .x10 <<< 1 + s.getReg .x10) <<< 3) &&& s.getReg .x31) <<< 3 = BitVec.ofNat 64 (8 * x) := by rw [a1, E0, r31, bucket_no _ hβ, hx]
  have a3 : s.getReg .x8 <<< ((s.getMem (s.getReg .x9 + 40#64)).toNat % 64) + s.getReg .x15 + (s.getMem (s.getReg .x13 + (s.getReg .x10 <<< 1 + s.getReg .x10) <<< 3) &&& s.getReg .x31) <<< 3 =
      BitVec.ofNat 64 (B + 8 * x) := by
    rw [a2, show s.getMem (s.getReg .x9 + 40#64) = _ from w5, Nat.mod_eq_of_lt sh, hA.1, hB, ad8]
  obtain ⟨u, hu, u10, u30, u6, u29, u7, mu⟩ : ∃ u, Stp image (ad b 434) 15 (if hd1 l + 2 ^ 32 * hd1 l.reverse = 0 then 15 else 18) [.x5, .x6, .x7, .x10, .x29, .x30] s u ∧
      u.getReg .x10 = BitVec.ofNat 64 (j + 1) ∧ u.getReg .x30 = BitVec.ofNat 64 (8 * x) ∧ u.getReg .x6 = BitVec.ofNat 64 (B + 8 * x) ∧ u.getReg .x29 = BitVec.ofNat 64 (j + 1) <<< 32 ∧
      u.getReg .x7 = BitVec.ofNat 64 (hd1 l + 2 ^ 32 * hd1 l.reverse) ∧ ∀ a, u.getMem a = s.getMem a := by
    have o1 : Ok (s.getReg .x13 + (s.getReg .x10 <<< 1 + s.getReg .x10) <<< 3) := by rw [a1]; exact ok (by omega) (by omega)
    have o3 := (congrArg (fun a => safeAccessValid a 8) a3).trans (ok (x := B + 8 * x) (by omega) (by omega))
    refine ⟨_, ⟨symRun_safe_reloc lk1 rfl (CodeAt.sub lc 0 15 (by decide)) s (codeA hpc lc)
      (by simp only [Result.obligsSafe, lk1.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨o3, v5, o1⟩), ?_, SymState.regsPreserved rfl s _⟩, ?_, a2, a3, ?_, ?_, fun a => rfl⟩
    · rw [SymState.toState_pc]; dsimp only [lk1.res, E.eval]
      refine pcF (c := CmpOp.ne.eval _ _) ?_ rfl rfl
      have e7 := (congrArg s.getMem a3).trans W
      refine (cN _ _).trans (not_congr ?_)
      refine (Eq.congr_left e7).trans ⟨fun e => ?_, fun e => by rw [e]⟩
      have := congrArg BitVec.toNat e
      rwa [bv_ofNat_toNat_of_lt (by omega)] at this
    · rw [← ad8 j 1, ← r10]; rfl
    · rw [← ad8 j 1, ← r10]; rfl
    · exact (congrArg s.getMem a3).trans W
  have vB : Ok (u.getReg .x6) := by rw [u6]; exact ok (by omega) (by omega)
  -- both ways end in a state with the memory of `Lnk`
  have fin : ∀ w k p, Stp image (ad b 434) k p [.x5, .x6, .x7, .x10, .x28, .x29, .x30] s w → k ≤ 29 → CODE_ms_link[p]? = some 0x00008067#32 → w.getReg .x30 = BitVec.ofNat 64 (8 * x) →
      Lnk f B (T.eb i) β es.length j x l s w → MemEqOutside [(B, B + 8 * 2 ^ β), (T.eb i, T.eb i + 24 * es.length)] s w → _ := fun w k p hw hk hp w30 hk' hO =>
    have S := LS w hk'
    (⟨w.setPC (w.getReg .x1 &&& ~~~1#64), ⟨_, _, le_rfl, by omega, hw.run.trans (SafeSteps.of_ret lc p hp w hw.pc)⟩, w30, S.1.congr (fun _ _ _ => rfl),
      Bkts.congr (s := w) (n := es.length) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun k hk => by
        rcases List.mem_append.mp hk with hk | hk
        · exact hL k hk
        · rw [List.mem_singleton.mp hk]; exact hj) S.2.1, S.2.2.1, S.2.2.2, congrArg (· &&& ~~~1#64) (hw.keep .x1), hw.regs, hO⟩ :
      ∃ t, Run image s t 30 ∧ t.getReg .x30 = BitVec.ofNat 64 (8 * x) ∧ EntsAt t (T.eb i) es ∧ Bkts f t B (T.eb i) β es (L ++ [j]) ∧
        (∀ g, g = 32 ∨ g = 48 → g ≠ f → SameF g s t (T.eb i) es.length) ∧ (∀ k < es.length, k ∉ L → fld f t (T.eb i) k = fld f s (T.eb i) k) ∧
        Ret s t [.x5, .x6, .x7, .x10, .x28, .x29, .x30] [(B, B + 8 * 2 ^ β), (T.eb i, T.eb i + 24 * es.length)])
  rcases List.eq_nil_or_concat l with rfl | ⟨l', z, rfl⟩
  · -- an empty bucket
    rw [if_pos (by rfl)] at hu
    obtain ⟨w, hw, mw⟩ : ∃ w, Stp image (ad b 434) 2 17 [.x7] u w ∧ ∀ a, w.getMem a = if a = BitVec.ofNat 64 (B + 8 * x) then BitVec.ofNat 64 (j + 1 + 2 ^ 32 * (j + 1)) else s.getMem a := by
      refine ⟨_, ⟨symRun_safe_reloc lk2 rfl (CodeAt.sub lc 15 2 (by decide)) u hu.pc (by simp only [Result.obligsSafe, lk2.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact vB),
        by rw [SymState.toState_pc]; dsimp only [lk2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl, SymState.regsPreserved rfl u _⟩, fun a => ?_⟩
      rw [← two_halves (by omega) (by omega), BitVec.or_comm, ← u29, ← u10, ← u6, ← mu a]
      simp only [SymState.toState_getMem, lk2.res, memEval, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero]
    have keep : ∀ a, a ≤ MEMORY_BYTES → a ≠ B + 8 * x → w.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha hne => by rw [mw, if_neg (ne' ha (by omega) hne)]
    refine fin w 17 17 (hu.trans hw _) (by omega) rfl ((hw.keep .x30).trans u30) ⟨by rw [mw, if_pos rfl]; rfl, fun y hy hne => keep _ (by omega) (by omega), fun k hk => keep _ (by omega) (by omega),
      fun k hk => keep _ (by omega) (by omega), fun k hk => ?_⟩ fun a ha => ?_
    · unfold lw; rw [keep _ (by omega) (by omega)]; simp
    · have a1 := ha _ List.mem_cons_self
      dsimp only at a1
      rw [mw, if_neg]
      rintro rfl; rw [tn (by omega)] at a1; omega
  · -- after the last entry `z`
    rw [List.concat_eq_append] at *
    have hz : z < es.length := ll z (by simp)
    have rz : hd1 (l' ++ [z]).reverse = z + 1 := by rw [List.reverse_append]; rfl
    rw [rz] at hu u7 d2
    rw [if_neg (by omega)] at hu
    have u14 := (hu.keep .x14).trans r14
    have u13 := (hu.keep .x13).trans r13
    have z1 : u.getReg .x7 >>> 32 + 18446744073709551615#64 = BitVec.ofNat 64 z := by rw [u7, highHalf d1 d2, dec1]
    have z2 : u.getReg .x13 + ((u.getReg .x7 >>> 32 + 18446744073709551615#64) <<< 1 + u.getReg .x7 >>> 32 + 18446744073709551615#64) <<< 3 = BitVec.ofNat 64 (T.eb i + 24 * z) := by
      rw [BitVec.add_assoc ((u.getReg .x7 >>> 32 + 18446744073709551615#64) <<< 1), z1, t24, u13, ad8]
    have fz : fld f s (T.eb i) z = 0 := by
      have : ∀ m : List Nat, Chain f s (T.eb i) (m ++ [z]) → fld f s (T.eb i) z = 0 := fun m => by
        induction m with
        | nil => exact fun q => q.1
        | cons a m ih => exact fun q => ih q.2
      exact this l' hC
    have wz : u.getMem (BitVec.ofNat 64 (T.eb i + 24 * z) + 16#64) = s.getMem (BitVec.ofNat 64 (T.eb i + 24 * z + 16)) := by rw [ad8, mu]
    have f64 : (BitVec.ofNat 64 f : Word).toNat % 64 = f := by rw [bv_ofNat_toNat_of_lt (by omega)]; omega
    obtain ⟨w, hw, mw⟩ : ∃ w, Stp image (ad b 434) 14 32 [.x5, .x7, .x10, .x28] u w ∧ ∀ a, w.getMem a = if a = BitVec.ofNat 64 (B + 8 * x) then BitVec.ofNat 64 (hd1 (l' ++ [z]) + 2 ^ 32 * (j + 1)) else
        if a = BitVec.ofNat 64 (T.eb i + 24 * z + 16) then s.getMem (BitVec.ofNat 64 (T.eb i + 24 * z + 16)) ||| BitVec.ofNat 64 (j + 1) <<< f else s.getMem a := by
      have vZ := (congrArg (fun a => safeAccessValid (a + 16#64) 8) z2).trans ((congrArg (fun a => safeAccessValid a 8) (ad8 _ 16)).trans (ok (x := T.eb i + 24 * z + 16) (by omega) (by omega)))
      refine ⟨_, ⟨symRun_safe_reloc lk3 rfl (CodeAt.sub lc 18 14 (by decide)) u hu.pc (by simp only [Result.obligsSafe, lk3.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨vB, vZ⟩),
        by rw [SymState.toState_pc]; dsimp only [lk3.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl, SymState.regsPreserved rfl u _⟩, fun a => ?_⟩
      rw [← two_halves d1 (by omega), ← lowHalf d1 d2, ← u29, ← u7, ← wz, ← ad8 (T.eb i + 24 * z) 16, ← z2, ← u10, ← u6, ← mu a]
      conv_rhs => rw [← f64, ← u14]
      simp only [SymState.toState_getMem, lk3.res, memEval, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero, show (1#64 : Word).toNat % 64 = 1 from rfl, show (3#64 : Word).toNat % 64 = 3 from rfl,
        show (32#64 : Word).toNat % 64 = 32 from rfl]
    have keep : ∀ a, a ≤ MEMORY_BYTES → a ≠ B + 8 * x → a ≠ T.eb i + 24 * z + 16 → w.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha hne hne' => by
      rw [mw, if_neg (ne' ha (by omega) hne), if_neg (ne' ha (by omega) hne')]
    have hh : hd1 (l' ++ [z] ++ [j]) = hd1 (l' ++ [z]) := by cases l' <;> rfl
    refine fin w 29 32 (hu.trans hw _) (by omega) rfl ((hw.keep .x30).trans u30) ⟨by rw [mw, if_pos rfl, hh], fun y hy hne => keep _ (by omega) (by omega) (by omega),
      fun k hk => keep _ (by omega) (by omega) (by omega), fun k hk => keep _ (by omega) (by omega) (by omega), fun k hk => ?_⟩ fun a ha => ?_
    · rw [List.getLast?_append, List.getLast?_singleton, Option.some_or]
      by_cases c : z = k
      · subst c
        rw [if_pos rfl]; unfold lw
        rw [mw, if_neg (ne' (by omega) (by omega) (by omega)), if_pos rfl]
        exact or_fld hf (by omega) fz
      · rw [if_neg (fun e => c (Option.some.inj e))]; unfold lw; rw [keep _ (by omega) (by omega) (by omega)]; rfl
    · have a1 := ha _ List.mem_cons_self
      have a2 := ha (T.eb i, T.eb i + 24 * es.length) (by simp)
      dsimp only at a1 a2
      rw [mw, if_neg, if_neg]
      · rintro rfl; rw [tn (by omega)] at a2; omega
      · rintro rfl; rw [tn (by omega)] at a1; omega

/-- **`ms_link`** with `β` bits. -/
theorem link_specB (hc : SrAt image b) (h : TabOK T) : LinkSpecB image b T := by
  intro s i j f B β es L hpc hE hi hA hβ hf r14 r13 r31 r10 h1 h2 h3 h4 h5 h6 h7 h8
  have hb := (h.bt i hi).1
  have l := Nat.pow_le_pow_right (n := 2) (by omega) hβ
  obtain ⟨l1, l2, l3, l4⟩ := h.lb i hi
  obtain ⟨u1, u2, u3, u4⟩ := h.ub i hi
  rcases hf with ⟨rfl, rfl, r15⟩ | ⟨rfl, rfl, r15⟩
  · exact link_core hc h hpc hi hA (by omega) (rowW h hE hi (by omega)) (by rw [r15, l1]) l2 l3 (by omega) (Or.inl rfl) r14 r13 r31 r10 h1 h2 h3 h4 h5 h6 h7 h8
  · exact link_core hc h hpc hi hA (by omega) (rowW h hE hi (by omega)) (by rw [r15, u1]) u2 u3 (by omega) (Or.inr rfl) r14 r13 r31 r10 h1 h2 h3 h4 h5 h6 h7 h8

/-- **`ms_link`.** -/
theorem link_spec (hc : SrAt image b) (h : TabOK T) : LinkSpec image b T := fun s i j f B es L h1 h2 h3 h4 => link_specB hc h s i j f B (T.bt i) es L h1 h2 h3 h4 le_rfl

end ShrincsGolfCandidate.S2769.Machine.Sr

end E1SrLink

section E1SrRead

/-! # Tree search, part 2: `ms_read` -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

variable {image : Image} {b : Word} {T : Tab}

shrincs_block rd1 := symRun { noAlias := true } (CODE_ms_read.take 2) 0x1000#64 2
shrincs_block rd2 := symRun {} ((CODE_ms_read.drop 3).take 2) 0x1000#64 2
shrincs_block rd3 := symRun {} ((CODE_ms_read.drop 5).take 1) 0x1000#64 1
shrincs_block rd4 := symRun {} ((CODE_ms_read.drop 6).take 2) 0x1000#64 2
shrincs_block rd5 := symRun { noAlias := true } ((CODE_ms_read.drop 9).take 20) 0x1000#64 20

theorem NodeK.congr {s t : MachineState} {i rd : Nat} {es : List PEnt} (h : NodeK T s i rd es) (h0 : t.getMem (BitVec.ofNat 64 (Tab.sa i)) = s.getMem (BitVec.ofNat 64 (Tab.sa i)))
    (h1 : Eqr s t (T.eb i) (T.eb i + 24 * es.length)) (h2 : Eqr s t (T.lb i) (T.lb i + 8 * 2 ^ T.bt i)) : NodeK T t i rd es :=
  ⟨h0.trans h.cnt, h.room, h.le, h.ents.congr h1, fun j hj hr => (fld_congr h1 hj).trans (h.nx j hj hr), h.bk.congr h1 h2 fun k hk => lt_of_lt_of_le (List.mem_range.mp hk) h.le⟩

/-- Two disjoint stretches of two nodes. -/
theorem apart {x y x' y' : Nat} (h : ∀ a, x ≤ a → a < y → x' ≤ a → a < y' → False) (h1 : x < y) (h2 : x' < y') : y ≤ x' ∨ y' ≤ x := by
  by_contra c
  rcases Nat.le_total x x' with k | k
  · exact h x' k (by omega) le_rfl h2
  · exact h x le_rfl h1 k (by omega)

/-- The sibling: same row, same bits, entries and lazy buckets apart. -/
theorem sib (h : TabOK T) {i : Nat} (h1 : 1 ≤ i) (h2 : i < T.tip0) (st : Nat) : 
    T.Nd (2 * i + st % 2) ∧ T.Nd (2 * i + (st + 1) % 2) ∧ (2 * i + (st + 1) % 2).log2 = (2 * i + st % 2).log2 ∧ T.bt (2 * i + (st + 1) % 2) = T.bt (2 * i + st % 2) ∧
      BitVec.ofNat 64 (2 * i + st % 2) ^^^ 1#64 = BitVec.ofNat 64 (2 * i + (st + 1) % 2) ∧
      (T.eb (2 * i + st % 2) + 24 * T.room (2 * i + st % 2) ≤ T.eb (2 * i + (st + 1) % 2) ∨ T.eb (2 * i + (st + 1) % 2) + 24 * T.room (2 * i + (st + 1) % 2) ≤ T.eb (2 * i + st % 2)) ∧
      (T.lb (2 * i + st % 2) + 8 * 2 ^ T.bt (2 * i + st % 2) ≤ T.lb (2 * i + (st + 1) % 2) ∨ T.lb (2 * i + (st + 1) % 2) + 8 * 2 ^ T.bt (2 * i + (st + 1) % 2) ≤ T.lb (2 * i + st % 2)) := by
  have m1 := Nat.mod_lt st (by omega : 0 < 2)
  have m2 := Nat.mod_lt (st + 1) (by omega : 0 < 2)
  have n1 := kidNd h1 h2 _ m1
  have n2 := kidNd h1 h2 _ m2
  have x1 : (2 * i + st % 2) ^^^ 1 = 2 * i + (st + 1) % 2 := by
    have a1 : ((2 * i + st % 2) ^^^ 1) / 2 = (2 * i + st % 2) / 2 := by rw [Nat.xor_div_two]; simp
    have a2 : ((2 * i + st % 2) ^^^ 1) % 2 = ((2 * i + st % 2) + 1) % 2 := Nat.xor_mod_two_eq
    omega
  have p1 := Nat.two_pow_pos (T.bt (2 * i + st % 2))
  have p2 := Nat.two_pow_pos (T.bt (2 * i + (st + 1) % 2))
  have q1 := (h.cap _ n1).2.1
  have q2 := (h.cap _ n2).2.1
  have S : ∀ a, Own T (2 * i + st % 2) a → Own T (2 * i + (st + 1) % 2) a → False := fun a k1 k2 => by
    have := h.sep _ _ a (by omega) n1.2 (by omega) n2.2 k1 k2
    omega
  refine ⟨n1, n2, ?_, by rw [← x1]; exact (h.bt _ n1).2.1, ?_, apart (fun a a1 a2 a3 a4 => S a (Or.inr ⟨n1, Or.inl ⟨a1, a2⟩⟩) (Or.inr ⟨n2, Or.inl ⟨a3, a4⟩⟩)) (by omega) (by omega),
    apart (fun a a1 a2 a3 a4 => S a (Or.inr ⟨n1, Or.inr (Or.inl ⟨a1, a2⟩)⟩) (Or.inr ⟨n2, Or.inr (Or.inl ⟨a3, a4⟩)⟩)) (by omega) (by omega)⟩
  · rw [log2_half n1.1, log2_half n2.1]; congr 2; omega
  · rw [← x1, BitVec.ofNat_xor]

/-- The last block of `ms_read`, on words. -/
theorem read5 (hc : SrAt image b) {s : MachineState} {F S B : Word} (hpc : s.pc = ad (ad b 601) 9) (hF : s.getReg .x2 = F) (hS : s.getReg .x22 + (s.getReg .x8 >>> 1) <<< 5 = S)
    (hB : (s.getReg .x8 ^^^ 1#64) <<< ((s.getMem (s.getReg .x9 + 40#64)).toNat % 64) + s.getReg .x15 + s.getReg .x30 = B) (v1 : Ok (s.getReg .x9 + 40#64)) (v2 : Ok B) (v3 : Ok (F + 112#64))
    (v4 : Ok (F + 136#64)) (v5 : Ok S) (v6 : Ok (S + 8#64)) (v7 : Ok (S + 16#64)) (v8 : Ok (S + 24#64)) (n1 : F + 136#64 ≠ S + 8#64) (n2 : F + 136#64 ≠ S + 16#64) (n3 : F + 136#64 ≠ S + 24#64) :
    ∃ t, Stp image (ad b 601) 20 29 [.x1, .x5, .x6, .x7, .x8, .x9, .x24, .x25] s t ∧ t.getReg .x1 = s.getMem (F + 136#64) ∧ t.getReg .x8 = s.getReg .x8 >>> 1 ∧
      t.getReg .x9 = s.getReg .x9 + 18446744073709551552#64 ∧ t.getReg .x24 = S ∧ t.getReg .x25 = s.getMem S ∧
      ∀ a, t.getMem a = if a = S + 24#64 then (s.getMem B <<< 32) >>> 32 else if a = S + 16#64 then s.getMem (F + 112#64) else if a = S + 8#64 then s.getMem (S + 8#64) + 1#64 else s.getMem a := by
  subst hF hS hB
  refine ⟨_, ⟨symRun_safe_reloc rd5 rfl (CodeAt.sub hc.read 9 20 (by decide)) s hpc (by
      simp only [Result.obligsSafe, rd5.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨n1, n2, n3, v4, v5, v8, v7, v6, v3, v2, v1⟩),
    by rw [SymState.toState_pc]; dsimp only [rd5.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl, SymState.regsPreserved rfl s _⟩, rfl, rfl, rfl, rfl, rfl, fun a => ?_⟩
  simp only [SymState.toState_getMem, rd5.res, memEval, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero, show (1#64 : Word).toNat % 64 = 1 from rfl, show (5#64 : Word).toNat % 64 = 5 from rfl,
    show (32#64 : Word).toNat % 64 = 32 from rfl]

/-- **`ms_read`** for children in any phase. -/
theorem read_specB (hc : SrAt image b) (h : TabOK T) : ReadSpecB image b T := by
  intro s i c d st j rd n es es' hpc hE h1 h2 hcd hdd hA r10 w0 w8 hC hj hD
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have t2 := h.tip0.2
  have hs : ∀ i, Tab.sa i = 0x110000 + 32 * i := fun _ => rfl
  obtain ⟨F8, F0, F1⟩ := h.F
  obtain ⟨n1, n2, lg, bt, xr, apE, apL⟩ := sib h h1 h2 st
  rw [← hcd, ← hdd] at lg bt xr apE apL
  rw [← hcd] at n1
  rw [← hdd] at n2
  have m1' := Nat.mod_lt st (by omega : 0 < 2)
  have ci : c / 2 = i := by omega
  have cne : c ≠ i ∧ d ≠ i := by omega
  have eC := h.eb c n1
  have eD := h.eb d n2
  have lC := h.lb c n1
  have lD := h.lb d n2
  have bC := (h.bt c n1).1
  have sh := h.sh c n1
  have rC := hC.room
  have rD := hD.room
  have rc16 := (h.cap c n1).2.2
  have rd16 := (h.cap d n2).2.2
  have c2 := n1.2
  have d2 := n2.2
  -- save the return address and the index
  obtain ⟨s1, t1, m1⟩ : ∃ u, Stp image (ad b 601) 2 2 [] s u ∧ ∀ a, u.getMem a = if a = BitVec.ofNat 64 (T.F + 112) then BitVec.ofNat 64 j else if a = BitVec.ofNat 64 (T.F + 136) then s.getReg .x1 else s.getMem a := by
    have v1 : Ok (s.getReg .x2 + 112#64) := by rw [hE.sp, ad8]; exact ok (by omega) (by omega)
    have v2 : Ok (s.getReg .x2 + 136#64) := by rw [hE.sp, ad8]; exact ok (by omega) (by omega)
    refine ⟨_, ⟨symRun_safe_reloc rd1 rfl (CodeAt.sub hc.read 0 2 (by decide)) s (codeA hpc hc.read)
      (by simp only [Result.obligsSafe, rd1.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval]; exact ⟨v1, v2⟩), by rw [SymState.toState_pc]; dsimp only [rd1.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl,
      SymState.regsPreserved rfl s _⟩, fun a => ?_⟩
    rw [← r10, ← ad8 T.F 112, ← ad8 T.F 136, ← hE.sp]
    simp only [SymState.toState_getMem, rd1.res, memEval, Addr.eval, E.eval]; rfl
  have k1 : ∀ r, s1.getReg r = s.getReg r := fun r => t1.regs r (by simp)
  -- the words that the search keeps
  have low1 : ∀ a, a < T.F + 112 → s1.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha => by
    rw [m1, if_neg (ne' (by omega) (by omega) (by omega)), if_neg (ne' (by omega) (by omega) (by omega))]
  have tab1 : ∀ k < 8, s1.getMem (BitVec.ofNat 64 (T.row c + 8 * k)) = T.w c.log2 k := fun k hk => by
    have h0 := log2_lt h n1
    have h2 := h.tb
    have h3 := (h.tbo (T.row c + 8 * k) (by unfold Tab.row; omega) (by unfold Tab.row; omega)).1
    unfold Scr at h3
    have hr : T.row c + 8 * k ≤ MEMORY_BYTES := by unfold Tab.row; omega
    have hr8 : (T.row c + 8 * k) % 8 = 0 := by unfold Tab.row; omega
    rw [m1, if_neg (ne' hr (by omega) (by omega)), if_neg (ne' hr (by omega) (by omega))]
    exact rowW h hE n1 hk
  -- ms_base
  obtain ⟨s2, t2', q2, ra2, g2, m2⟩ := callS (i := 2) hc.read rfl rfl s1 t1.pc
  have q2' : s2.pc = ad b 361 := by rw [q2]; unfold ad; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  have k2 : ∀ r, r ≠ .x1 → s2.getReg r = s.getReg r := fun r hr => (g2 r (by simpa using hr)).trans (k1 r)
  obtain ⟨s3, t3, x13, q3, g3, m3⟩ := base_core hc h n1 ((m2 _).trans (tab1 0 (by omega))) ((m2 _).trans (tab1 1 (by omega))) ⟨(k2 _ (by decide)).trans hA.1, (k2 _ (by decide)).trans hA.2⟩ q2'
  rw [ra2, adEven hc.read] at q3
  have k3 : ∀ r ∉ [Reg.x1, .x5, .x6, .x13], s3.getReg r = s.getReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact (g3 r (by simp [hr])).trans (k2 r hr.1)
  have M3 : ∀ a, s3.getMem a = s1.getMem a := fun a => (m3 a).trans (m2 a)
  -- mask, field, bucket base
  obtain ⟨s4, n4, hn4, t4, x31, M4⟩ : ∃ u n, n ≤ 3 ∧ Stp image (ad b 601) n 6 [.x31] s3 u ∧ u.getReg .x31 = BitVec.ofNat 64 (2 ^ T.bt c - 1) ∧ ∀ a, u.getMem a = s1.getMem a := by
    obtain ⟨u, hu, u31, mu⟩ : ∃ u, Stp image (ad b 601) 2 (if (s3.getReg .x8).toNat < (s3.getReg .x20).toNat then 5 else 6) [.x31] s3 u ∧ u.getReg .x31 = s3.getReg .x23 ∧ ∀ a, u.getMem a = s3.getMem a :=
      ⟨_, ⟨symRun_safe_reloc rd2 rfl (CodeAt.sub hc.read 3 2 (by decide)) s3 q3 (by trivial), by rw [SymState.toState_pc]; dsimp only [rd2.res, E.eval]; exact pcF (by sr_c) rfl rfl,
        SymState.regsPreserved rfl s3 _⟩, rfl, fun a => rfl⟩
    rw [k3 _ (by decide), k3 _ (by decide), hA.1, hE.s4, tn (by omega), tn (by omega)] at hu
    have hb := (h.bt c n1).2.2
    by_cases q : c < T.tip0
    · rw [if_pos q] at hu hb
      have v3 := rowOk h n1 (k := 3) (by omega)
      have y9 : u.getReg .x9 = BitVec.ofNat 64 (T.row c) := (hu.keep .x9).trans ((k3 _ (by decide)).trans hA.2)
      have w3 := tab1 3 (by omega)
      rw [← ad8 _ (8 * 3), ← y9] at v3 w3
      obtain ⟨w, hw, w31, mw⟩ : ∃ w, Stp image (ad b 601) 1 6 [.x31] u w ∧ w.getReg .x31 = u.getMem (u.getReg .x9 + 24#64) ∧ ∀ a, w.getMem a = u.getMem a :=
        ⟨_, ⟨symRun_safe_reloc rd3 rfl (CodeAt.sub hc.read 5 1 (by decide)) u hu.pc (by simp only [Result.obligsSafe, rd3.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval]; exact v3),
          by rw [SymState.toState_pc]; dsimp only [rd3.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl, SymState.regsPreserved rfl u _⟩, rfl, fun a => rfl⟩
      exact ⟨w, 3, le_rfl, hu.trans hw [.x31], by rw [w31, mu, M3, ← hb]; exact w3, fun a => (mw a).trans ((mu a).trans (M3 a))⟩
    · rw [if_neg q] at hu hb
      exact ⟨u, 2, by omega, hu, by rw [u31, k3 _ (by decide), hE.s7, hb]; cases T.few <;> rfl, fun a => (mu a).trans (M3 a)⟩
  have y9 : s4.getReg .x9 = BitVec.ofNat 64 (T.row c) := (t4.keep .x9).trans ((k3 _ (by decide)).trans hA.2)
  obtain ⟨s5, t5, x14, x15, M5⟩ : ∃ u, Stp image (ad b 601) 2 8 [.x14, .x15] s4 u ∧ u.getReg .x14 = BitVec.ofNat 64 32 ∧ u.getReg .x15 = T.w c.log2 4 ∧ ∀ a, u.getMem a = s1.getMem a := by
    have v4 := rowOk h n1 (k := 4) (by omega)
    have w4 := tab1 4 (by omega)
    rw [← ad8 _ (8 * 4), ← y9] at v4 w4
    exact ⟨_, ⟨symRun_safe_reloc rd4 rfl (CodeAt.sub hc.read 6 2 (by decide)) s4 t4.pc (by simp only [Result.obligsSafe, rd4.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval]; exact v4),
      by rw [SymState.toState_pc]; dsimp only [rd4.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl, SymState.regsPreserved rfl s4 _⟩, rfl, (M4 _).trans w4, M4⟩
  -- ms_link
  obtain ⟨s6, t6, q6, ra6, g6, m6⟩ := callS (i := 8) hc.read rfl rfl s5 t5.pc
  have q6' : s6.pc = ad b 434 := by rw [q6]; unfold ad; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  have M6 : ∀ a, s6.getMem a = s1.getMem a := fun a => (m6 a).trans (M5 a)
  have k6 : ∀ r ∉ [Reg.x1, .x14, .x15, .x31], s6.getReg r = s3.getReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact (g6 r (by simp [hr])).trans ((t5.regs r (by simp [hr])).trans (t4.regs r (by simp [hr])))
  have qC : Eqr s s6 (T.eb c) (T.eb c + 24 * es.length) := fun a a1 a2 => (M6 _).trans (low1 a (by omega))
  have qL : Eqr s s6 (T.lb c) (T.lb c + 8 * 2 ^ T.bt c) := fun a a1 a2 => (M6 _).trans (low1 a (by omega))
  have y15 : s6.getReg .x15 = T.w c.log2 4 := (g6 _ (by decide)).trans x15
  obtain ⟨s7, ⟨n7, k7, hn7, hk7, t7⟩, x30, E7, B7, S7, N7, q7, g7, o7⟩ := link_core hc h (s := s6) (i := c) (j := j) (f := 32) (B := T.lb c) (β := T.bt c) (es := es) (L := List.range j) q6' n1
    ⟨(k6 _ (by decide)).trans ((k3 _ (by decide)).trans hA.1), (k6 _ (by decide)).trans ((k3 _ (by decide)).trans hA.2)⟩ bC ((M6 _).trans (tab1 5 (by omega))) (by rw [y15]; exact lC.1) lC.2.1 lC.2.2.1
    lC.2.2.2 (Or.inl rfl) ((g6 _ (by decide)).trans x14) ((k6 _ (by decide)).trans x13) ((g6 _ (by decide)).trans ((t5.keep .x31).trans x31))
    ((k6 _ (by decide)).trans ((k3 _ (by decide)).trans r10)) (hC.ents.congr qC) rC hj (fun k hk => (List.mem_range.mp hk).trans hj) List.nodup_range (by simp)
    ((fld_congr qC hj).trans (hC.nx j hj le_rfl)) (hC.bk.congr qC qL fun k hk => (List.mem_range.mp hk).trans hj)
  rw [ra6, adEven hc.read] at q7
  have k7' : ∀ r ∉ [Reg.x1, .x5, .x6, .x7, .x10, .x13, .x14, .x15, .x28, .x29, .x30, .x31], s7.getReg r = s.getReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact (g7 r (by simp [hr])).trans ((k6 r (by simp [hr])).trans (k3 r (by simp [hr])))
  -- everything but the entries and buckets of `c`
  have far7 : ∀ a ≤ MEMORY_BYTES, (a < T.lb c ∨ T.lb c + 8 * 2 ^ T.bt c ≤ a) → (a < T.eb c ∨ T.eb c + 24 * es.length ≤ a) → s7.getMem (BitVec.ofNat 64 a) = s1.getMem (BitVec.ofNat 64 a) :=
    fun a ha a1 a2 => (o7 _ (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rw [tn ha]; rcases hr with rfl | rfl
      · exact a1
      · exact a2)).trans (M6 _)
  have far7' : ∀ a < T.F + 112, (a < T.lb c ∨ T.lb c + 8 * 2 ^ T.bt c ≤ a) → (a < T.eb c ∨ T.eb c + 24 * es.length ≤ a) → s7.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) :=
    fun a ha a1 a2 => (far7 a (by omega) a1 a2).trans (low1 a ha)
  -- the first partner
  generalize hx : (es.getD j default).v.toNat % 2 ^ T.bt c = x at *
  have hx2 : x < 2 ^ T.bt c := by rw [← hx]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  obtain ⟨W, hCh⟩ := hD.bk x (by rw [bt]; exact hx2)
  rw [bt] at W hCh apL lD
  generalize hl : inB (T.bt c) es' (List.range rd) x = l at *
  have ll : ∀ k ∈ l, k < es'.length := fun k hk => by
    rw [← hl] at hk
    exact lt_of_lt_of_le (List.mem_range.mp (List.mem_filter.mp hk).1) hD.le
  have d1 : hd1 l < 2 ^ 32 := by have := hd1_lt ll; omega
  have d3 : hd1 l.reverse < 2 ^ 32 := by have := hd1_lt (l := l.reverse) (n := es'.length) (fun k hk => ll k (List.mem_reverse.mp hk)); omega
  have z2 := (k7' .x2 (by decide)).trans hE.sp
  have z8 := (k7' .x8 (by decide)).trans hA.1
  have z9 := (k7' .x9 (by decide)).trans hA.2
  have z22 := (k7' .x22 (by decide)).trans hE.s6
  have z15 : s7.getReg .x15 = T.w c.log2 4 := (g7 _ (by decide)).trans y15
  have i8 : s7.getReg .x8 >>> 1 = BitVec.ofNat 64 i := by
    rw [z8]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), Nat.shiftRight_eq_div_pow]; omega
  have hrow : T.row c + 64 ≤ MEMORY_BYTES := by
    have h0 := log2_lt h n1
    have h2 := h.tb
    unfold Tab.row; omega
  have w5 : s7.getMem (s7.getReg .x9 + 40#64) = T.w c.log2 5 := by
    have h0 := log2_lt h n1
    have h2 := h.tb
    have h3 := (h.tbo (T.row c + 40) (by unfold Tab.row; omega) (by unfold Tab.row; omega)).2
    rw [z9, ad8, far7 _ (by omega) (by omega) (by omega)]; exact tab1 5 (by omega)
  have si0 := hs i
  obtain ⟨s8, t8, y1, y8, y9', y24, y25, M8⟩ := read5 hc (F := BitVec.ofNat 64 T.F) (S := BitVec.ofNat 64 (Tab.sa i)) (B := BitVec.ofNat 64 (T.lb d + 8 * x)) q7 z2
    (by rw [i8, z22, bv_shl_ofNat_eq _ 5 (by omega) (by omega), ad8, hs]; congr 1; omega)
    (by rw [w5, Nat.mod_eq_of_lt sh, z8, xr, z15, x30, ← lg, lD.1, ad8])
    (by rw [z9, ad8]; exact rowOk h n1 (k := 5) (by omega)) (ok (by omega) (by omega)) (by rw [ad8]; exact ok (by omega) (by omega)) (by rw [ad8]; exact ok (by omega) (by omega))
    (ok (by rw [hs]; omega) (by rw [hs]; omega)) (by rw [ad8]; exact ok (by rw [hs]; omega) (by rw [hs]; omega)) (by rw [ad8]; exact ok (by rw [hs]; omega) (by rw [hs]; omega))
    (by rw [ad8]; exact ok (by rw [hs]; omega) (by rw [hs]; omega)) (by rw [ad8, ad8]; exact ne' (by omega) (by rw [hs]; omega) (by rw [hs]; omega))
    (by rw [ad8, ad8]; exact ne' (by omega) (by rw [hs]; omega) (by rw [hs]; omega)) (by rw [ad8, ad8]; exact ne' (by omega) (by rw [hs]; omega) (by rw [hs]; omega))
  have si := hs i
  have r136 : s7.getMem (BitVec.ofNat 64 T.F + 136#64) = s.getReg .x1 := by
    rw [ad8, far7 _ (by omega) (by omega) (by omega), m1, if_neg (ne' (by omega) (by omega) (by omega)), if_pos rfl]
  have r112 : s7.getMem (BitVec.ofNat 64 T.F + 112#64) = BitVec.ofNat 64 j := by rw [ad8, far7 _ (by omega) (by omega) (by omega), m1, if_pos rfl]
  have rB : (s7.getMem (BitVec.ofNat 64 (T.lb d + 8 * x)) <<< 32) >>> 32 = BitVec.ofNat 64 (hd1 l) := by rw [far7' _ (by omega) (by omega) (by omega), W, lowHalf d1 d3]
  have r8' : s7.getMem (BitVec.ofNat 64 (Tab.sa i) + 8#64) + 1#64 = BitVec.ofNat 64 (st + 1) := by rw [ad8, far7' _ (by omega) (by omega) (by omega), w8]; exact ad8 st 1
  rw [r112, rB, r8', ad8, ad8, ad8] at M8
  have a24 : s8.getMem (BitVec.ofNat 64 (Tab.sa i + 24)) = BitVec.ofNat 64 (hd1 l) := by rw [M8, if_pos rfl]
  have a16 : s8.getMem (BitVec.ofNat 64 (Tab.sa i + 16)) = BitVec.ofNat 64 j := by rw [M8, if_neg (ne' (by omega) (by omega) (by omega)), if_pos rfl]
  have a8 : s8.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 (st + 1) := by
    rw [M8, if_neg (ne' (by omega) (by omega) (by omega)), if_neg (ne' (by omega) (by omega) (by omega)), if_pos rfl]
  have far8 : ∀ a ≤ MEMORY_BYTES, (a < Tab.sa i + 8 ∨ Tab.sa i + 32 ≤ a) → s8.getMem (BitVec.ofNat 64 a) = s7.getMem (BitVec.ofNat 64 a) := fun a ha h => by
    rw [M8, if_neg (ne' ha (by omega) (by omega)), if_neg (ne' ha (by omega) (by omega)), if_neg (ne' ha (by omega) (by omega))]
  have all8 : ∀ a < T.F + 112, (a < Tab.sa i + 8 ∨ Tab.sa i + 32 ≤ a) → (a < T.lb c ∨ T.lb c + 8 * 2 ^ T.bt c ≤ a) → (a < T.eb c ∨ T.eb c + 24 * es.length ≤ a) →
      s8.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha a0 a1 a2 => (far8 a (by omega) a0).trans (far7' a ha a1 a2)
  have uC : Eqr s7 s8 (T.eb c) (T.eb c + 24 * es.length) := fun a a1 a2 => far8 a (by omega) (by omega)
  have uL : Eqr s7 s8 (T.lb c) (T.lb c + 8 * 2 ^ T.bt c) := fun a a1 a2 => far8 a (by omega) (by omega)
  have uD : Eqr s s8 (T.eb d) (T.eb d + 24 * es'.length) := fun a a1 a2 => all8 a (by omega) (by omega) (by omega) (by omega)
  have uM : Eqr s s8 (T.lb d) (T.lb d + 8 * 2 ^ T.bt d) := fun a a1 a2 => by rw [bt] at a2; exact all8 a (by omega) (by omega) (by omega) (by omega)
  have sc := hs c
  have sd := hs d
  have hw0 : s8.getMem (BitVec.ofNat 64 (Tab.sa i)) = BitVec.ofNat 64 n := (all8 _ (by omega) (by omega) (by omega) (by omega)).trans w0
  have f7 : ∀ k < es.length, ∀ g, fld g s6 (T.eb c) k = fld g s (T.eb c) k := fun k hk g => fld_congr qC hk
  have hrg : List.range (j + 1) = List.range j ++ [j] := List.range_succ
  refine ⟨s8.setPC (s8.getReg .x1 &&& ~~~1#64), ⟨_, _, ?_, ?_, (((((((t1.run.trans t2').trans t3).trans t4.run).trans t5.run).trans t6).trans t7).trans t8.run).trans (SafeSteps.of_ret hc.read 29 rfl s8 t8.pc)⟩,
    ⟨⟨y8.trans i8, ?_⟩, y24, ?_⟩, ?_, fun k hk => ?_, hD.congr (all8 _ (by omega) (by omega) (by omega) (by omega)) uD uM, hw0, a8, ?_, congrArg (· &&& ~~~1#64) (y1.trans r136), fun r hr => ?_, fun a ha => ?_⟩
  · omega
  · omega
  · refine y9'.trans ?_
    rw [z9, show T.row c = T.row i + 64 by rw [hcd]; exact row_kid h1 m1', ← ad8 (T.row i) 64, BitVec.add_assoc, show (BitVec.ofNat 64 64 + 18446744073709551552#64 : Word) = 0#64 by decide, BitVec.add_zero]
  · refine y25.trans ?_
    rw [far7' _ (by omega) (by omega) (by omega)]; exact w0
  · refine ⟨(all8 _ (by omega) (by omega) (by omega) (by omega)).trans hC.cnt, rC, hj, E7.congr uC, fun k hk hr => ?_, ?_⟩
    · refine (fld_congr uC hk).trans ((N7 k hk (by simp; omega)).trans ((f7 k hk 32).trans (hC.nx k hk (by omega))))
    · rw [hrg]
      exact B7.congr (n := es.length) uC uL fun k hk => by
        rcases List.mem_append.mp hk with hk | hk
        · exact (List.mem_range.mp hk).trans hj
        · rw [List.mem_singleton.mp hk]; exact hj
  · exact (fld_congr uC hk).trans ((S7 48 (Or.inr rfl) (by omega) k hk).trans (f7 k hk 48))
  · have p1 : (st + 1) % 2 = 1 ↔ st % 2 = 0 := by omega
    refine ⟨j, l, by simp only [p1], a16, a24, ?_⟩
    rw [← hdd]
    exact hCh.congr fun k hk => fld_congr uD (ll k hk)
  · by_cases c1 : r = .x1
    · rw [c1]; exact y1.trans r136
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      exact (t8.regs r (by simp [hr, c1])).trans (k7' r (by simp [hr, c1]))
  · have b1 := ha (T.F + 112, T.F + 120) (by simp)
    have b2 := ha (T.F + 136, T.F + 144) (by simp)
    have b3 := ha (T.eb c, T.eb c + 24 * es.length) (by simp)
    have b4 := ha (T.lb c, T.lb c + 8 * 2 ^ T.bt c) (by simp)
    have b5 := ha (Tab.sa i + 8, Tab.sa i + 32) (by simp)
    dsimp only at b1 b2 b3 b4 b5
    have e8 : s8.getMem a = s7.getMem a := by
      rw [M8, if_neg, if_neg, if_neg] <;> rintro rfl <;> rw [tn (by omega)] at b5 <;> omega
    have e7 : s7.getMem a = s1.getMem a := (o7 a (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact b4
      · exact b3)).trans (M6 a)
    refine (e8.trans e7).trans ?_
    rw [m1, if_neg, if_neg]
    · rintro rfl; rw [tn (by omega)] at b2; omega
    · rintro rfl; rw [tn (by omega)] at b1; omega

/-- **`ms_read`.** -/
theorem read_spec (hc : SrAt image b) (h : TabOK T) : ReadSpec image b T := by
  intro s i c d st j rd n es es' hpc hE h1 h2 hcd hdd hA r10 w0 w8 hC hj hD
  obtain ⟨t, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := read_specB hc h s i c d st j rd n es es' hpc hE h1 h2 hcd hdd hA r10 w0 w8 hC.k hj hD.k
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨n1, n2, -, -, -, apE, -⟩ := sib h h1 h2 st
  rw [← hcd, ← hdd] at apE
  rw [← hcd] at n1
  rw [← hdd] at n2
  have eD := h.eb d n2
  have lC := h.lb c n1
  have rC := hC.room
  have rD := hD.room
  have F0 := h.F.2.1
  have t2 := h.tip0.2
  have si : Tab.sa i = 0x110000 + 32 * i := rfl
  have uD : Eqr s t (T.eb d) (T.eb d + 24 * es'.length) := Eqr.of_out a9.2.2 (by omega) (by simp; omega)
  exact ⟨t, a1, a2, ⟨a3.cnt, a3.room, a3.le, a3.ents, a3.nx, fun k hk => by rw [a4 k hk]; exact hC.us k hk, a3.bk⟩,
    ⟨a5.cnt, a5.room, a5.le, a5.ents, a5.nx, fun k hk => by rw [fld_congr uD hk]; exact hD.us k hk, a5.bk⟩, a6, a7, a8, a9⟩

end ShrincsGolfCandidate.S2769.Machine.Sr

end E1SrRead
