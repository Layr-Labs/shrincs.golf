import ShrincsGolfCandidate.Match.Machine.FoldGen
import ShrincsGolfCandidate.Match.Machine.Img
namespace ShrincsGolfCandidate.S2769.Machine.FoldGenVf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Survive FoldGen
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private theorem mem24 : MEMORY_BYTES = 2 ^ 24 := rfl
private theorem bv_reloc_off (pc a b c : Word) (h : (a - 0x1000#64) + b = c) :
    a + (pc + b - 0x1000#64) = pc + c := by bv_omega
private theorem bv_add_neg_one {n : Nat} (hn : n + 1 < 2 ^ 64) :
    W (n + 1) + 0xffffffffffffffff#64 = W n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
      show (0xffffffffffffffff#64 : Word).toNat = 2 ^ 64 - 1 by decide,
      bv_ofNat_toNat_of_lt (by omega)]
  have : n + 1 + (2 ^ 64 - 1) = n + 2 ^ 64 := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
private theorem and15 (x : Word) : (x &&& 15#64).toNat = x.toNat % 16 := by
  rw [BitVec.toNat_and, show (15#64 : Word).toNat = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
private theorem qNext_lt (m q e : Nat) : qNext m q e < 16 := Nat.mod_lt _ (by decide)
private theorem mNext_lt {M q : Nat} (hM : M < 2 ^ 31) (hq : q < 16) : mNext M q < 2 ^ 31 := by
  unfold mNext
  have hpow : 32768 * 2 ^ q < 2 ^ 31 := by
    have : 2 ^ q ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  exact Nat.or_lt_two_pow hM hpow
private theorem rowCells_length (m w e : Nat) (hw : 1 ≤ w) : (rowCells m w e).length = w := by
  simp [rowCells, cellsFrom_length]; omega
abbrev spCode : List (BitVec 32) := (Survive.tabWordsV.drop 2).take 1
abbrev rowACode : List (BitVec 32) := (Survive.tabWordsV.drop 4).take 5
shrincs_block proBlock := symRun {} proCode 0x1000#64 1
shrincs_block spBlock := symRun {} spCode 0x1000#64 1
shrincs_block rowABlock := symRun {} rowACode 0x1000#64 5


def cellOK (m : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n + 1, e, q => decide (q < 2 * m) && cellOK m n (e / 16) (qNext m q e)

def subHits (m : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, e, q => (if q < m then 0 else 1) + subHits m n (e / 16) (qNext m q e)

def rowsOK (m w : Nat) (ds : List Nat) : Bool :=
  ds.all fun e => cellOK m (w - 1) e 0

def rowHits (m w : Nat) (ds : List Nat) : Nat :=
  (ds.map fun e => subHits m (w - 1) e 0).sum

private theorem mod_once {q m : Nat} (h : q < 2 * m) :
    q % m = if q < m then q else q - m := by
  by_cases hq : q < m
  · rw [if_pos hq, Nat.mod_eq_of_lt hq]
  · rw [if_neg hq, Nat.mod_eq_sub_mod (by omega : m ≤ q)]
    exact Nat.mod_eq_of_lt (by omega)

theorem odd_ok : rowsOK 7 43 descOdd = true := by decide +kernel
theorem even_ok : rowsOK 6 54 descEven = true := by decide +kernel
theorem odd_hits : rowHits 7 43 descOdd = 63 := by decide +kernel
theorem even_hits : rowHits 6 54 descEven = 89 := by decide +kernel

namespace Late
structure RowRegs (s : MachineState) (m w dp ptr k : Nat) : Prop where
  x2 : s.getReg .x2 + 48#64 = W dp
  x10 : s.getReg .x10 = W ptr
  x12 : s.getReg .x12 = W (w - 1)
  x13 : s.getReg .x13 = W m
  x14 : s.getReg .x14 = W k
  x30 : s.getReg .x30 = W 32768
  x31 : s.getReg .x31 = W 72

def tabBody : List (BitVec 32) := Survive.tabWordsV.take 25
abbrev cellBrCode := (tabBody.drop 9).take 1
abbrev cellSubCode := (tabBody.drop 10).take 1
abbrev cellACode := (tabBody.drop 11).take 8
abbrev cellBCode := (tabBody.drop 20).take 3
abbrev tailCode := (tabBody.drop 23).take 2
shrincs_block cellBrBlock := symRun {} cellBrCode 0x1000#64 1
shrincs_block cellSubBlock := symRun {} cellSubCode 0x1000#64 1
shrincs_block cellABlock := symRun {} cellACode 0x1000#64 8
shrincs_block cellBBlock := symRun {} cellBCode 0x1000#64 3
shrincs_block tailBlock := symRun {} tailCode 0x1000#64 2

theorem cell_loop {im : Image} {pc : Word} (hc : CodeAt im pc tabBody) {m : Nat} (hm1 : 1 ≤ m) (hm : m < 16) :
    ∀ n e q M ptr (s : MachineState), 1 ≤ n → s.pc = pc + W 36 → CellRegs s m e q M n ptr →
      e < 2 ^ 16 → q < 16 → M < 2 ^ 31 → ptr % 4 = 0 → ptr + 4 * n ≤ MEMORY_BYTES →
      cellOK m n e q = true →
      ∃ t, Steps im s (13 * n + subHits m n e q) (16 * n + subHits m n e q) t ∧ t.pc = pc + W 92 ∧
        Wrote s t ptr (cellsFrom m n e q M) ∧
        t.getReg .x10 = W (ptr + 4 * n) ∧ RegsPreserved [.x5, .x6, .x7, .x10, .x28, .x29] s t := by
  have hmem := mem24
  intro n
  induction n with
  | zero => intro _ _ _ _ _ h; omega
  | succ n ih =>
    intro e q M ptr s _ hpc r he hq hM hp hz hok
    simp only [cellOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨hq2m, hok_next⟩ := hok
    have hqmod_step : ∃ u0, Steps im s (1 + if q < m then 0 else 1) (1 + if q < m then 0 else 1) u0 ∧
        u0.pc = pc + W 44 ∧ u0.getReg .x28 = W (q % m) ∧ RegsPreserved [.x28] s u0 ∧
        ∀ a, u0.getMem a = s.getMem a := by
      have hcBr : CodeAt im (pc + W 36) cellBrCode := CodeAt.sub hc 9 1 (by decide)
      obtain ⟨ub, hub⟩ : ∃ u, u = cellBrBlock.res.st.toState s (cellBrBlock.res.pc.eval s + ((pc + W 36) - 0x1000#64)) := ⟨_, rfl⟩
      have hrBr : Steps im s 1 1 ub := hub ▸ symRun_reloc cellBrBlock (by decide) hcBr s hpc trivial
      have hub_pres : RegsPreserved [] s ub := hub ▸ SymState.regsPreserved rfl s _
      have hub_mem : ∀ a, ub.getMem a = s.getMem a := fun a => by rw [hub]; exact SymState.memEq_of_nil rfl s _ a
      have hub_pc : ub.pc = if q < m then pc + W 44 else pc + W 40 := by
        rw [hub]; simp only [SymState.toState_pc, cellBrBlock.res, E.eval, CmpOp.eval, r.x28, r.x13]
        have hlt : (W q).ult (W m) = decide (q < m) := by
          simp only [BitVec.ult, bv_ofNat_toNat_of_lt (show q < 2 ^ 64 by omega),
            bv_ofNat_toNat_of_lt (show m < 2 ^ 64 by omega)]
        rw [hlt]
        by_cases hqm : q < m
        · rw [if_pos hqm, if_pos (decide_eq_true hqm)]
          exact bv_reloc_off pc _ _ _ rfl
        · rw [if_neg hqm, if_neg (by simpa using hqm)]
          exact bv_reloc_off pc _ _ _ rfl
      by_cases hqm : q < m
      · rw [if_pos hqm] at hub_pc ⊢
        refine ⟨ub, Steps.of_eq hrBr (by omega) (by omega), hub_pc, ?_,
          fun x _ => hub_pres x (by simp), hub_mem⟩
        rw [hub_pres .x28 (by simp), r.x28, Nat.mod_eq_of_lt hqm]
      · rw [if_neg hqm] at hub_pc ⊢
        have hcSub : CodeAt im (pc + W 40) cellSubCode := CodeAt.sub hc 10 1 (by decide)
        obtain ⟨us, hus⟩ : ∃ u, u = cellSubBlock.res.st.toState ub (cellSubBlock.res.pc.eval ub + ((pc + W 40) - 0x1000#64)) := ⟨_, rfl⟩
        have hrSub : Steps im ub 1 1 us := hus ▸ symRun_reloc cellSubBlock (by decide) hcSub ub hub_pc trivial
        have hus_pres : RegsPreserved [.x28] ub us := hus ▸ SymState.regsPreserved rfl ub _
        have hus_mem0 : ∀ a, us.getMem a = ub.getMem a := fun a => by
          rw [hus]; exact SymState.memEq_of_nil rfl ub _ a
        have hus_mem : ∀ a, us.getMem a = s.getMem a := fun a => (hus_mem0 a).trans (hub_mem a)
        have hus_pc : us.pc = pc + W 44 := by
          rw [hus]; simp only [SymState.toState_pc, cellSubBlock.res, E.eval]
          exact bv_reloc_off pc _ _ _ rfl
        have hus_x28 : us.getReg .x28 = W (q % m) := by
          rw [hus]; simp only [SymState.toState_getReg, cellSubBlock.res, RegFile.get, E.eval, BinOp.eval,
            hub_pres .x28 (by simp), hub_pres .x13 (by simp), r.x28, r.x13]
          rw [mod_once hq2m, if_neg hqm]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (show q < 2 ^ 64 by omega),
            bv_ofNat_toNat_of_lt (show m < 2 ^ 64 by omega),
            bv_ofNat_toNat_of_lt (show q - m < 2 ^ 64 by omega)]
          have : 2 ^ 64 - m + q = (q - m) + 2 ^ 64 := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        exact ⟨us, Steps.of_eq (hrBr.trans hrSub) (by omega) (by omega), hus_pc, hus_x28,
          fun x hx => (hus_pres x hx).trans (hub_pres x (by simp)), hus_mem⟩
    obtain ⟨u0, hr0, hu0_pc, hu0_x28, hu0_pres, hu0_mem⟩ := hqmod_step
    have hcA : CodeAt im (pc + W 44) cellACode := CodeAt.sub hc 11 8 (by decide)
    obtain ⟨u1, hu1_def⟩ : ∃ u, u = cellABlock.res.st.toState u0 (cellABlock.res.pc.eval u0 + ((pc + W 44) - 0x1000#64)) := ⟨_, rfl⟩
    have hrA : Steps im u0 8 11 u1 := hu1_def ▸ symRun_reloc cellABlock (by decide) hcA u0 hu0_pc trivial
    have hu1_pc : u1.pc = pc + W 76 := by
      rw [hu1_def]; simp only [SymState.toState_pc, cellABlock.res, E.eval]
      exact bv_reloc_off pc _ _ _ rfl
    have hu1_pres0 : RegsPreserved [.x5, .x6, .x28, .x29] u0 u1 := hu1_def ▸ SymState.regsPreserved rfl u0 _
    have hu1_pres : RegsPreserved [.x5, .x6, .x28, .x29] s u1 :=
      fun x hx => (hu1_pres0 x hx).trans (hu0_pres x (by intro h; apply hx; simp at h; simp [h]))
    have hu1_mem0 : ∀ a, u1.getMem a = u0.getMem a := fun a => by
      rw [hu1_def]; exact SymState.memEq_of_nil rfl u0 _ a
    have hu1_mem : ∀ a, u1.getMem a = s.getMem a := fun a => (hu1_mem0 a).trans (hu0_mem a)
    have hu0_x5 : u0.getReg .x5 = W e := (hu0_pres .x5 (by decide)).trans r.x5
    have hu0_x6 : u0.getReg .x6 = W M := (hu0_pres .x6 (by decide)).trans r.x6
    have hu0_x30 : u0.getReg .x30 = W 32768 := (hu0_pres .x30 (by decide)).trans r.x30
    have hu0_x31 : u0.getReg .x31 = W 72 := (hu0_pres .x31 (by decide)).trans r.x31
    have hqv : (W (q % m) + 1#64 + W e) &&& 15#64 = W (qNext m q e) := by
      apply BitVec.eq_of_toNat_eq
      have h1 : q % m < m := Nat.mod_lt _ (by omega)
      have h2 : e % 16 < 16 := Nat.mod_lt _ (by decide)
      rw [and15, BitVec.toNat_add, BitVec.toNat_add]
      simp only [bv_ofNat_toNat_of_lt (show q % m < 2 ^ 64 by omega),
        bv_ofNat_toNat_of_lt (show e < 2 ^ 64 by omega),
        bv_ofNat_toNat_of_lt (show qNext m q e < 2 ^ 64 from (qNext_lt m q e).trans (by decide)),
        show (1#64 : Word).toNat = 1 from rfl]
      rw [Nat.mod_eq_of_lt (by omega : q % m + 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : q % m + 1 + e < 2 ^ 64)]
      unfold qNext
      omega
    have hq' := qNext_lt m q e
    have hshl : (W 32768 <<< ((W (qNext m q e)).toNat % 64)) = W (32768 * 2 ^ qNext m q e) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (show qNext m q e < 2 ^ 64 by omega),
        bv_ofNat_toNat_of_lt (show 32768 < 2 ^ 64 by decide),
        Nat.mod_eq_of_lt (by omega : qNext m q e < 64), Nat.shiftLeft_eq]
      have : 2 ^ qNext m q e ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
      rw [bv_ofNat_toNat_of_lt (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    have hMn := mNext_lt hM hq'
    have hor : W M ||| W (32768 * 2 ^ qNext m q e) = W (mNext M (qNext m q e)) := by
      apply BitVec.eq_of_toNat_eq
      have : 2 ^ qNext m q e ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
      rw [BitVec.toNat_or, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
        bv_ofNat_toNat_of_lt (by omega)]
      rfl
    have hu1_x28 : u1.getReg .x28 = W (qNext m q e) := by
      rw [hu1_def]; simp only [SymState.toState_getReg, cellABlock.res, RegFile.get, E.eval, BinOp.eval,
        hu0_x28, hu0_x5]
      exact hqv
    have hu1_x6 : u1.getReg .x6 = W (mNext M (qNext m q e)) := by
      rw [hu1_def]; simp only [SymState.toState_getReg, cellABlock.res, RegFile.get, E.eval, BinOp.eval,
        hu0_x28, hu0_x5, hu0_x6, hu0_x30]
      rw [hqv, hshl, hor]
    have hu1_x5 : u1.getReg .x5 = W (e / 16) := by
      rw [hu1_def]; simp only [SymState.toState_getReg, cellABlock.res, RegFile.get, E.eval, BinOp.eval, hu0_x5]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt (show e < 2 ^ 64 by omega),
        bv_ofNat_toNat_of_lt (show e / 16 < 2 ^ 64 by omega), Nat.shiftRight_eq_div_pow]
      rfl
    have hu1_x29 : u1.getReg .x29 = W (qNext m q e * 72 + mNext M (qNext m q e)) := by
      rw [hu1_def]; simp only [SymState.toState_getReg, cellABlock.res, RegFile.get, E.eval, BinOp.eval,
        hu0_x28, hu0_x5, hu0_x6, hu0_x30, hu0_x31]
      rw [hqv, hshl, hor, ← BitVec.ofNat_mul, bv_ofNat_add]
    have hu1_x10 : u1.getReg .x10 = W ptr := (hu1_pres .x10 (by decide)).trans r.x10
    have hfS : fetch im u1 = some (.base (.SW .x10 .x29 0#12)) := by
      rw [CodeAt.fetch_at hc 19 0x01d52023#32 rfl u1 (by rw [hu1_pc])]; rfl
    let v := qNext m q e * 72 + mNext M (qNext m q e)
    have hrS := step_sw hfS (p := ptr) (v := v) (by rw [hu1_x10]; exact BitVec.add_zero _) hu1_x29 hp (by omega)
    let u2 := (u1.setWord32 (BitVec.ofNat 64 ptr) (BitVec.ofNat 32 v)).setPC (u1.pc + 4)
    have hu2_pc : u2.pc = pc + W 80 := by
      show u1.pc + 4 = _; rw [hu1_pc, BitVec.add_assoc]; rfl
    have hw1 : Wrote s u2 ptr [cellVal (qNext m q e) (mNext M (qNext m q e))] := by
      have h := Wrote.one u1 hp (by omega) (show v % 2 ^ 32 < 2 ^ 32 from Nat.mod_lt _ (by decide))
      have e2 : BitVec.ofNat 32 (v % 2 ^ 32) = BitVec.ofNat 32 v := by
        apply BitVec.eq_of_toNat_eq; simp
      rw [e2] at h
      have h' : Wrote s (u1.setWord32 (BitVec.ofNat 64 ptr) (BitVec.ofNat 32 v)) ptr [v % 2 ^ 32] :=
        ⟨h.cells, fun a ha hz ho => (h.out a ha hz ho).trans (w32_congr hu1_mem a),
          fun k hk => (h.keys k hk).trans (hu1_mem k)⟩
      exact h'.congr (fun _ => MachineState.getMem_setPC)
    have hcB : CodeAt im (pc + W 80) cellBCode := CodeAt.sub hc 20 3 (by decide)
    let u3 := cellBBlock.res.st.toState u2 (cellBBlock.res.pc.eval u2 + ((pc + W 80) - 0x1000#64))
    have hrB : Steps im u2 3 3 u3 := symRun_reloc cellBBlock (by decide) hcB u2 hu2_pc trivial
    have hu3_pres : RegsPreserved [.x7, .x10] u2 u3 := SymState.regsPreserved rfl u2 _
    have hu3_mem : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil rfl u2 _
    have hu2_reg : ∀ r, u2.getReg r = u1.getReg r := fun _ => rfl
    have hu3_x7 : u3.getReg .x7 = W n := by
      simp only [u3, SymState.toState_getReg, cellBBlock.res, RegFile.get, E.eval, BinOp.eval, hu2_reg,
        (hu1_pres .x7 (by decide)).trans r.x7]
      exact bv_add_neg_one (by omega)
    have hu3_x10 : u3.getReg .x10 = W (ptr + 4) := by
      simp only [u3, SymState.toState_getReg, cellBBlock.res, RegFile.get, E.eval, BinOp.eval, hu2_reg, hu1_x10]
      exact bv_ofNat_add _ _
    have hu3_pc : u3.pc = if n = 0 then pc + W 92 else pc + W 36 := by
      simp only [u3, SymState.toState_pc, cellBBlock.res, E.eval, CmpOp.eval, BinOp.eval, hu2_reg,
        (hu1_pres .x7 (by decide)).trans r.x7]
      rw [bv_add_neg_one (show n + 1 < 2 ^ 64 by omega)]
      by_cases hn : n = 0
      · subst hn; rw [if_pos rfl]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off pc _ _ _ rfl
      · rw [if_neg hn]
        have : (W n != 0#64) = true := by
          simp only [bne_iff_ne, ne_eq]; intro h
          have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
        simp only [this, ↓reduceIte]
        exact bv_reloc_off pc _ _ _ rfl
    have hpres3 : RegsPreserved [.x5, .x6, .x7, .x10, .x28, .x29] s u3 := fun r hr =>
      (hu3_pres r (fun h => hr (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with h | h <;> simp [h]))).trans
        ((hu2_reg r).trans (hu1_pres r (fun h => hr (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with h | h | h | h <;> simp [h]))))
    have hw3 : Wrote s u3 ptr [cellVal (qNext m q e) (mNext M (qNext m q e))] :=
      hw1.congr hu3_mem
    by_cases hn : n = 0
    · subst hn
      rw [if_pos rfl] at hu3_pc
      refine ⟨u3, ?_, hu3_pc, ?_, hu3_x10, hpres3⟩
      · exact Steps.of_eq (((hr0.trans hrA).trans hrS).trans hrB) (by simp only [subHits]; split_ifs <;> omega) (by simp only [subHits]; split_ifs <;> omega)
      · simpa [cellsFrom] using hw3
    · rw [if_neg hn] at hu3_pc
      have r3 : CellRegs u3 m (e / 16) (qNext m q e) (mNext M (qNext m q e)) n (ptr + 4) :=
        ⟨(hu3_pres .x5 (by decide)).trans hu1_x5, (hu3_pres .x28 (by decide)).trans hu1_x28,
         (hu3_pres .x6 (by decide)).trans hu1_x6, hu3_x7, hu3_x10,
         (hu3_pres .x13 (by decide)).trans ((hu1_pres .x13 (by decide)).trans r.x13),
         (hu3_pres .x30 (by decide)).trans ((hu1_pres .x30 (by decide)).trans r.x30),
         (hu3_pres .x31 (by decide)).trans ((hu1_pres .x31 (by decide)).trans r.x31)⟩
      obtain ⟨t, hrt, htpc, hwt, ht10, htpres⟩ :=
        ih (e / 16) _ _ (ptr + 4) u3 (by omega) hu3_pc r3 (by omega) hq' hMn (by omega) (by omega) hok_next
      refine ⟨t, Steps.of_eq ((((hr0.trans hrA).trans hrS).trans hrB).trans hrt)
        (by simp only [subHits]; split_ifs <;> omega) (by simp only [subHits]; split_ifs <;> omega), htpc, ?_,
        by rw [ht10]; congr 1; omega, ?_⟩
      · have := hw3.append (by simpa using hwt) hp (by simp [cellsFrom_length]; omega)
        simpa [cellsFrom] using this
      · exact hpres3.trans htpres (fun _ h => h) (fun _ h => h)

theorem row_run {im : Image} {pc : Word} (hc : CodeAt im pc tabBody) {m w : Nat} (hm1 : 1 ≤ m) (hm : m < 16)
    (hw : 2 ≤ w) {dp ptr k e : Nat} (s : MachineState) (hpc : s.pc = pc + W 4) (r : RowRegs s m w dp ptr k)
    (hk : 1 ≤ k) (hk9 : k ≤ 9) (hd2 : dp % 2 = 0) (hdz : dp + 2 ≤ MEMORY_BYTES)
    (he : (s.getHalfword (W dp)).toNat = e) (hp : ptr % 4 = 0) (hz : ptr + 4 * w ≤ MEMORY_BYTES)
    (hok : cellOK m (w - 1) e 0 = true) :
    ∃ t, Steps im s (10 + 13 * (w - 1) + subHits m (w - 1) e 0) (10 + 16 * (w - 1) + subHits m (w - 1) e 0) t ∧
      t.pc = (if k = 1 then pc + W 100 else pc + W 4) ∧ Wrote s t ptr (rowCells m w e) ∧
      RowRegs t m w (dp + 2) (ptr + 4 * w) (k - 1) ∧
      RegsPreserved [.x2, .x5, .x6, .x7, .x10, .x14, .x28, .x29] s t := by
  have hmem := mem24
  have hfL : fetch im s = some (.base (.LHU .x5 .x2 48#12)) := by
    rw [CodeAt.fetch_at hc 1 0x03015283#32 rfl s (by rw [hpc])]; rfl
  have hrL := step_lhu hfL (a := dp) r.x2 hd2 hdz
  let u1 := (s.setReg .x5 ((s.getHalfword (BitVec.ofNat 64 dp)).zeroExtend 64)).setPC (s.pc + 4)
  have hu1_pc : u1.pc = pc + W 8 := by show s.pc + 4 = _; rw [hpc, BitVec.add_assoc]; rfl
  have hu1_x5 : u1.getReg .x5 = W e := by
    simp only [u1, MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_eq (by decide)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, he, bv_ofNat_toNat_of_lt (by have := (s.getHalfword (W dp)).isLt; omega)]
    have := (s.getHalfword (W dp)).isLt
    omega
  have hu1_reg : ∀ x, x ≠ .x5 → u1.getReg x = s.getReg x := fun x hx => by
    simp only [u1, MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_ne s _ _ _ (Ne.symm hx)
  have hu1_mem : ∀ a, u1.getMem a = s.getMem a := fun _ => rfl
  have hcS : CodeAt im (pc + W 8) spCode := CodeAt.sub hc 2 1 (by decide)
  let u2 := spBlock.res.st.toState u1 (spBlock.res.pc.eval u1 + ((pc + W 8) - 0x1000#64))
  have hrS : Steps im u1 1 1 u2 := symRun_reloc spBlock (by decide) hcS u1 hu1_pc trivial
  have hu2_pc : u2.pc = pc + W 12 := by
    simp only [u2, SymState.toState_pc, spBlock.res, E.eval]; exact bv_reloc_off pc _ _ _ rfl
  have hu2_pres : RegsPreserved [.x2] u1 u2 := SymState.regsPreserved rfl u1 _
  have hu2_mem : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil rfl u1 _
  have hu2_x2 : u2.getReg .x2 + 48#64 = W (dp + 2) := by
    simp only [u2, SymState.toState_getReg, spBlock.res, RegFile.get, E.eval, BinOp.eval,
      hu1_reg .x2 (by decide)]
    rw [BitVec.add_assoc, BitVec.add_comm _ 48#64, ← BitVec.add_assoc, r.x2]
    exact bv_ofNat_add _ _
  have hu2_x10 : u2.getReg .x10 = W ptr :=
    (hu2_pres .x10 (by decide)).trans ((hu1_reg .x10 (by decide)).trans r.x10)
  have hfZ : fetch im u2 = some (.base (.SW .x10 .x0 0#12)) := by
    rw [CodeAt.fetch_at hc 3 0x00052023#32 rfl u2 (by rw [hu2_pc])]; rfl
  have hrZ := step_sw hfZ (p := ptr) (v := 0) (by rw [hu2_x10]; exact BitVec.add_zero _) rfl hp (by omega)
  let u3 := (u2.setWord32 (BitVec.ofNat 64 ptr) (BitVec.ofNat 32 0)).setPC (u2.pc + 4)
  have hu3_pc : u3.pc = pc + W 16 := by show u2.pc + 4 = _; rw [hu2_pc, BitVec.add_assoc]; rfl
  have hw3 : Wrote s u3 ptr [0] := by
    have h := Wrote.one u2 hp (by omega) (show 0 < 2 ^ 32 by decide)
    have hm2 : ∀ k, u2.getMem k = s.getMem k := fun k => (hu2_mem k).trans (hu1_mem k)
    have h' : Wrote s (u2.setWord32 (BitVec.ofNat 64 ptr) (BitVec.ofNat 32 0)) ptr [0] :=
      ⟨h.cells, fun a ha hz ho => (h.out a ha hz ho).trans (w32_congr hm2 a), fun k hk => (h.keys k hk).trans (hm2 k)⟩
    exact h'.congr (fun _ => MachineState.getMem_setPC)
  have hu3_reg : ∀ x, u3.getReg x = u2.getReg x := fun _ => rfl
  have hcA : CodeAt im (pc + W 16) rowACode := CodeAt.sub hc 4 5 (by decide)
  let u4 := rowABlock.res.st.toState u3 (rowABlock.res.pc.eval u3 + ((pc + W 16) - 0x1000#64))
  have hrA : Steps im u3 5 5 u4 := symRun_reloc rowABlock (by decide) hcA u3 hu3_pc trivial
  have hu4_pc : u4.pc = pc + W 36 := by
    simp only [u4, SymState.toState_pc, rowABlock.res, E.eval]; exact bv_reloc_off pc _ _ _ rfl
  have hu4_pres : RegsPreserved [.x6, .x7, .x10, .x28] u3 u4 := SymState.regsPreserved rfl u3 _
  have hu4_mem : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil rfl u3 _
  have hs_u3 : ∀ x, x ≠ .x2 → x ≠ .x5 → u3.getReg x = s.getReg x := fun x h2 h5 =>
    (hu3_reg x).trans ((hu2_pres x (by simp [h2])).trans (hu1_reg x h5))
  have hu4_x10 : u4.getReg .x10 = W (ptr + 4) := by
    simp only [u4, SymState.toState_getReg, rowABlock.res, RegFile.get, E.eval, BinOp.eval, hu3_reg, hu2_x10]
    exact bv_ofNat_add _ _
  have hu4_x7 : u4.getReg .x7 = W (w - 1) := by
    simp only [u4, SymState.toState_getReg, rowABlock.res, RegFile.get, E.eval]
    rw [hs_u3 .x12 (by decide) (by decide), r.x12]
  have hu4_x6 : u4.getReg .x6 = W 13760 := by
    simp only [u4, SymState.toState_getReg, rowABlock.res, RegFile.get, E.eval]
  have hu4_x28 : u4.getReg .x28 = W 0 := by
    simp only [u4, SymState.toState_getReg, rowABlock.res, RegFile.get, E.eval]
  have hu4_keep : ∀ x, x ≠ .x2 → x ≠ .x5 → x ≠ .x6 → x ≠ .x7 → x ≠ .x10 → x ≠ .x28 → u4.getReg x = s.getReg x :=
    fun x h2 h5 h6 h7 h10 h28 => (hu4_pres x (by simp [h6, h7, h10, h28])).trans (hs_u3 x h2 h5)
  have hu4_x5 : u4.getReg .x5 = W e :=
    (hu4_pres .x5 (by decide)).trans ((hu3_reg .x5).trans ((hu2_pres .x5 (by decide)).trans hu1_x5))
  have hcr : CellRegs u4 m e 0 13760 (w - 1) (ptr + 4) :=
    ⟨hu4_x5, hu4_x28, hu4_x6, hu4_x7, hu4_x10,
     (hu4_keep .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans r.x13,
     (hu4_keep .x30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans r.x30,
     (hu4_keep .x31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans r.x31⟩
  have he16 : e < 2 ^ 16 := by rw [← he]; exact (s.getHalfword (W dp)).isLt
  obtain ⟨u5, hrC, hu5_pc, hw5, hu5_x10, hu5_pres⟩ :=
    cell_loop hc hm1 hm (w - 1) e 0 13760 (ptr + 4) u4 (by omega) hu4_pc hcr he16 (by decide) (by decide)
      (by omega) (by omega) hok
  have hcT : CodeAt im (pc + W 92) tailCode := CodeAt.sub hc 23 2 (by decide)
  let u6 := tailBlock.res.st.toState u5 (tailBlock.res.pc.eval u5 + ((pc + W 92) - 0x1000#64))
  have hrT : Steps im u5 2 2 u6 := symRun_reloc tailBlock (by decide) hcT u5 hu5_pc trivial
  have hu6_pres : RegsPreserved [.x14] u5 u6 := SymState.regsPreserved rfl u5 _
  have hu6_mem : ∀ a, u6.getMem a = u5.getMem a := SymState.memEq_of_nil rfl u5 _
  have hu5_keep : ∀ x, x ≠ .x2 → x ≠ .x5 → x ≠ .x6 → x ≠ .x7 → x ≠ .x10 → x ≠ .x28 → x ≠ .x29 →
      u5.getReg x = s.getReg x := fun x h2 h5 h6 h7 h10 h28 h29 =>
    (hu5_pres x (by simp [h5, h6, h7, h10, h28, h29])).trans (hu4_keep x h2 h5 h6 h7 h10 h28)
  have hu5_x14 : u5.getReg .x14 = W k :=
    (hu5_keep .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans r.x14
  have hu6_x14 : u6.getReg .x14 = W (k - 1) := by
    simp only [u6, SymState.toState_getReg, tailBlock.res, RegFile.get, E.eval, BinOp.eval, hu5_x14]
    rw [show k = (k - 1) + 1 by omega, Nat.add_sub_cancel]
    exact bv_add_neg_one (by omega)
  have hu6_pc : u6.pc = if k = 1 then pc + W 100 else pc + W 4 := by
    simp only [u6, SymState.toState_pc, tailBlock.res, E.eval, CmpOp.eval, BinOp.eval, hu5_x14]
    rw [show W k = W ((k - 1) + 1) by congr 1; omega, bv_add_neg_one (by omega), bne_W _ (by omega)]
    by_cases hk1 : k - 1 = 0
    · rw [if_pos (show k = 1 by omega), if_neg (show ¬ (decide (k - 1 ≠ 0) = true) by simp [hk1])]
      exact bv_reloc_off pc _ _ _ rfl
    · rw [if_neg (show ¬ k = 1 by omega), if_pos (show decide (k - 1 ≠ 0) = true by simp [hk1])]
      exact bv_reloc_off pc _ _ _ rfl
  have hu6_keep : ∀ x, x ≠ .x2 → x ≠ .x5 → x ≠ .x6 → x ≠ .x7 → x ≠ .x10 → x ≠ .x14 → x ≠ .x28 → x ≠ .x29 →
      u6.getReg x = s.getReg x := fun x h2 h5 h6 h7 h10 h14 h28 h29 =>
    (hu6_pres x (by simp [h14])).trans (hu5_keep x h2 h5 h6 h7 h10 h28 h29)
  refine ⟨u6, Steps.of_eq (((((hrL.trans hrS).trans hrZ).trans hrA).trans hrC).trans hrT) (by omega) (by omega),
    hu6_pc, ?_, ⟨?_, ?_, ?_, ?_, hu6_x14, ?_, ?_⟩, ?_⟩
  · have hw4 : Wrote s u4 ptr [0] := hw3.congr hu4_mem
    have h := hw4.append (by simpa using hw5) hp (by simp [cellsFrom_length]; omega)
    have h' := h.congr hu6_mem
    simpa [rowCells] using h'
  · rw [hu6_pres .x2 (by decide), hu5_pres .x2 (by decide), hu4_pres .x2 (by decide), hu3_reg, hu2_x2]
  · rw [hu6_pres .x10 (by decide), hu5_x10]; congr 1; omega
  · exact (hu6_keep .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans r.x12
  · exact (hu6_keep .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans r.x13
  · exact (hu6_keep .x30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans r.x30
  · exact (hu6_keep .x31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans r.x31
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    obtain ⟨h2, h5, h6, h7, h10, h14, h28, h29⟩ := hx
    exact hu6_keep x h2 h5 h6 h7 h10 h14 h28 h29

theorem rows_run {im : Image} {pc : Word} (hc : CodeAt im pc tabBody) {m w : Nat} (hm1 : 1 ≤ m) (hm : m < 16)
    (hw : 2 ≤ w) : ∀ (ds : List Nat) (s : MachineState) (dp ptr : Nat),
      1 ≤ ds.length → ds.length ≤ 9 → s.pc = pc + W 4 → RowRegs s m w dp ptr ds.length →
      dp % 2 = 0 → dp + 2 * ds.length ≤ MEMORY_BYTES →
      (∀ i < ds.length, (s.getHalfword (W (dp + 2 * i))).toNat = ds.getD i 0) →
      ptr % 4 = 0 → ptr + 4 * w * ds.length ≤ MEMORY_BYTES → ptr + 4 * w * (ds.length - 1) ≤ dp - dp % 4 →
      rowsOK m w ds = true →
      ∃ t, Steps im s (ds.length * (10 + 13 * (w - 1)) + rowHits m w ds)
        (ds.length * (10 + 16 * (w - 1)) + rowHits m w ds) t ∧
        t.pc = pc + W 100 ∧ Wrote s t ptr (ds.flatMap (rowCells m w)) ∧
        RowRegs t m w (dp + 2 * ds.length) (ptr + 4 * w * ds.length) 0 ∧
        RegsPreserved [.x2, .x5, .x6, .x7, .x10, .x14, .x28, .x29] s t := by
  have hmem := mem24
  intro ds
  induction ds with
  | nil => intro _ _ _ h; simp at h
  | cons e rest ih =>
    intro s dp ptr _ hlen hpc r hd2 hdz hdesc hp hz hsep hok
    simp only [rowsOK, List.all_cons, Bool.and_eq_true] at hok
    obtain ⟨hok_e, hok_rest⟩ := hok
    simp only [List.length_cons] at hlen hdz hz hsep r hdesc ⊢
    obtain ⟨u, hru, hupc, hwu, ru, hupres⟩ :=
      row_run hc hm1 hm hw s hpc r (by omega) hlen hd2 (by omega)
        (by simpa using hdesc 0 (by omega)) hp (by nlinarith) hok_e
    by_cases hrest : rest = []
    · subst hrest
      simp only [List.length_nil, Nat.zero_add, if_pos] at hupc ru ⊢
      refine ⟨u, Steps.of_eq hru (by simp only [rowHits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) (by simp only [rowHits, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega), by simpa using hupc, by simpa using hwu,
        by simpa using ru, hupres⟩
    · have hl : 1 ≤ rest.length := by
        cases rest with
        | nil => exact absurd rfl hrest
        | cons _ _ => simp
      rw [if_neg (by omega)] at hupc
      have hdesc' : ∀ i < rest.length, (u.getHalfword (W (dp + 2 + 2 * i))).toNat = rest.getD i 0 := by
        intro i hi
        have h := hdesc (i + 1) (by omega)
        rw [show dp + 2 * (i + 1) = dp + 2 + 2 * i by omega, List.getD_cons_succ] at h
        rw [← h, half_w32 u (by omega) (by omega), half_w32 s (by omega) (by omega)]
        have hw4 : 4 * w ≤ 4 * w * rest.length := Nat.le_mul_of_pos_right _ (by omega)
        have hl1 : 4 * w * (rest.length + 1 - 1) = 4 * w * rest.length := by rw [Nat.add_sub_cancel]
        rw [hwu.out _ (by omega) (by omega) (Or.inr (by
          rw [rowCells_length m w e (by omega)]
          have : dp - dp % 4 ≤ dp + 2 + 2 * i - (dp + 2 + 2 * i) % 4 := by omega
          omega))]
      have ru' : RowRegs u m w (dp + 2) (ptr + 4 * w) rest.length := by
        simpa using ru
      have hsep' : ptr + 4 * w + 4 * w * (rest.length - 1) ≤ dp + 2 - (dp + 2) % 4 := by
        have e1 : 4 * w * (rest.length + 1 - 1) = 4 * w + 4 * w * (rest.length - 1) := by
          rw [show rest.length + 1 - 1 = (rest.length - 1) + 1 by omega, Nat.mul_add, Nat.mul_one]; ring
        have : dp - dp % 4 ≤ dp + 2 - (dp + 2) % 4 := by omega
        omega
      obtain ⟨t, hrt, htpc, hwt, rt, htpres⟩ :=
        ih u (dp + 2) (ptr + 4 * w) hl (by omega) hupc ru' (by omega) (by omega) hdesc' (by omega)
          (by nlinarith) hsep' hok_rest
      refine ⟨t, Steps.of_eq (hru.trans hrt)
        (by simp only [rowHits, List.map_cons, List.sum_cons]; ring)
        (by simp only [rowHits, List.map_cons, List.sum_cons]; ring), htpc, ?_, ?_, ?_⟩
      · have h := hwu.append (by rw [rowCells_length m w e (by omega)]; exact hwt) hp
          (by rw [rowCells_length m w e (by omega), List.length_flatMap]
              simp only [rowCells_length m w _ (by omega), List.map_const', List.sum_replicate, smul_eq_mul]
              nlinarith)
        simpa using h
      · have e1 : dp + 2 + 2 * rest.length = dp + 2 * (rest.length + 1) := by ring
        have e2 : ptr + 4 * w + 4 * w * rest.length = ptr + 4 * w * (rest.length + 1) := by ring
        rw [← e1, ← e2]; exact rt
      · exact hupres.trans htpres (fun _ h => h) (fun _ h => h)

end Late

/-- Yukon EV (idea: ty-perbole, submission e4c66d28): the verifier's copy of the generator ends at the row loop; the
final zero store and pointer step go (the caller steps `x10` past the pad cell, which keeps its initial zero). -/
def tabCodeV : List (BitVec 32) := Survive.tabWordsV

theorem tabCodeV_length : tabCodeV.length = 26 := rfl

theorem tabCodeV_body {im : Image} {pc : Word} (hc : CodeAt im pc tabCodeV) : CodeAt im pc Late.tabBody := by
  have h := CodeAt.sub hc 0 25 (by decide)
  rwa [show (tabCodeV.drop 0).take 25 = Late.tabBody by decide,
    show pc + BitVec.ofNat 64 (4 * 0) = pc from BitVec.add_zero pc] at h

theorem rows_length (m w : Nat) (ds : List Nat) (hw : 1 ≤ w) :
    (ds.flatMap (rowCells m w)).length = ds.length * w := by
  rw [List.length_flatMap]
  simp only [rowCells_length m w _ hw, List.map_const', List.sum_replicate, smul_eq_mul]

def tabStepsV (w h : Nat) : Nat := 1 + 9 * (10 + 13 * (w - 1)) + h + 1
def tabCyclesV (w h : Nat) : Nat := 1 + 9 * (10 + 16 * (w - 1)) + h + 1

theorem tab_runV {im : Image} {pc : Word} (hc : CodeAt im pc tabCodeV) {m w base dp : Nat} {ds : List Nat}
    (hm1 : 1 ≤ m) (hm : m < 16) (hw : 2 ≤ w) (hds : ds.length = 9) (hok : rowsOK m w ds = true)
    (hb : base % 4 = 0) (hz : base + 4 * (9 * w) ≤ MEMORY_BYTES) (hdp : dp % 2 = 0)
    (hdz : dp + 18 ≤ MEMORY_BYTES) (hsep : base + 32 * w ≤ dp - dp % 4)
    (s : MachineState) (hpc : s.pc = pc)
    (hx2 : s.getReg .x2 + 48#64 = W dp) (hx10 : s.getReg .x10 = W base) (hx12 : s.getReg .x12 = W (w - 1))
    (hx13 : s.getReg .x13 = W m) (hx30 : s.getReg .x30 = W 32768) (hx31 : s.getReg .x31 = W 72)
    (hdesc : ∀ i < 9, (s.getHalfword (W (dp + 2 * i))).toNat = ds.getD i 0) :
    ∃ t, Steps im s (tabStepsV w (rowHits m w ds)) (tabCyclesV w (rowHits m w ds)) t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      Wrote s t base (ds.flatMap (rowCells m w)) ∧ t.getReg .x10 = W (base + 4 * (9 * w)) ∧
      t.getReg .x2 + 48#64 = W (dp + 18) ∧ RegsPreserved [.x2, .x5, .x6, .x7, .x10, .x14, .x28, .x29] s t := by
  have hmem := mem24
  have hcB := tabCodeV_body hc
  have hcP : CodeAt im (pc + W 0) proCode := CodeAt.sub hcB 0 1 (by decide)
  let u1 := proBlock.res.st.toState s (proBlock.res.pc.eval s + ((pc + W 0) - 0x1000#64))
  have hrP : Steps im s 1 1 u1 := symRun_reloc proBlock (by decide) hcP s (by rw [hpc]; exact (BitVec.add_zero pc).symm) trivial
  have hu1_pc : u1.pc = pc + W 4 := by
    simp only [u1, SymState.toState_pc, proBlock.res, E.eval]; exact bv_reloc_off pc _ _ _ rfl
  have hu1_pres : RegsPreserved [.x14] s u1 := SymState.regsPreserved rfl s _
  have hu1_mem : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hu1_x14 : u1.getReg .x14 = W 9 := by
    simp only [u1, SymState.toState_getReg, proBlock.res, RegFile.get, E.eval]
  have r1 : Late.RowRegs u1 m w dp base ds.length := by
    rw [hds]
    exact ⟨by rw [hu1_pres .x2 (by decide),hx2], (hu1_pres .x10 (by decide)).trans hx10,
      (hu1_pres .x12 (by decide)).trans hx12, (hu1_pres .x13 (by decide)).trans hx13, hu1_x14,
      (hu1_pres .x30 (by decide)).trans hx30, (hu1_pres .x31 (by decide)).trans hx31⟩
  have hdesc1 : ∀ i < ds.length, (u1.getHalfword (W (dp + 2 * i))).toNat = ds.getD i 0 := by
    intro i hi
    rw [hds] at hi
    unfold MachineState.getHalfword
    rw [hu1_mem]
    exact hdesc i hi
  obtain ⟨u2, hrR, hu2_pc, hw2, r2, hu2_pres⟩ :=
    Late.rows_run hcB hm1 hm hw ds u1 dp base (by omega) (by omega) hu1_pc r1 (by omega) (by omega) hdesc1 hb
      (by rw [hds]; nlinarith) (by rw [hds]; omega) hok
  rw [hds] at r2
  have hfJ : fetch im u2 = some (.base (.JALR .x0 .x1 0#12)) := by
    rw [CodeAt.fetch_at hc 25 0x00008067#32 rfl u2 (by rw [hu2_pc])]; rfl
  have hrJ := BootNtt.Steps.of_jalr_reg hfJ
  have hu2_x1 : u2.getReg .x1 = s.getReg .x1 :=
    (hu2_pres .x1 (by decide)).trans (hu1_pres .x1 (by decide))
  refine ⟨u2.setPC (u2.getReg .x1 &&& ~~~1#64), Steps.of_eq ((hrP.trans hrR).trans hrJ)
    (by unfold tabStepsV; rw [hds] <;> ring) (by unfold tabCyclesV; rw [hds] <;> ring), by rw [hu2_x1]; rfl, ?_, ?_, ?_, ?_⟩
  · have hw12 : Wrote s u2 base (ds.flatMap (rowCells m w)) :=
      ⟨hw2.cells, fun a ha hz ho => (hw2.out a ha hz ho).trans (w32_congr hu1_mem a),
        fun k hk => (hw2.keys k hk).trans (hu1_mem k)⟩
    exact hw12.congr (fun _ => MachineState.getMem_setPC)
  · rw [MachineState.getReg_setPC, r2.x10, show base + 4 * w * 9 = base + 4 * (9 * w) by ring]
  · rw [MachineState.getReg_setPC, r2.x2]
  · intro x hx
    rw [MachineState.getReg_setPC, hu2_pres x hx, hu1_pres x (not_mem_of hx (by simp))]

end ShrincsGolfCandidate.S2769.Machine.FoldGenVf
