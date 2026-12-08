import ShrincsGolfCandidate.S2795.Machine.HtSignSearch
import ShrincsGolfCandidate.S2795.Machine.HtSignOpen

/-! # Lane S3: what `ht_sign` keeps, and what one layer writes -/

namespace ShrincsGolfCandidate.S2795.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.LeafMathSpecs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-- Simplify a statement about all ranges of a list. -/
macro "rng" : tactic => `(tactic| simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true])
macro "rngat" h:ident : tactic => `(tactic| simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at $h:ident ⊢)

theorem getF {s : MachineState} {a k : Nat} {v : Word} (h : s.getMem (BitVec.ofNat 64 a + BitVec.ofNat 64 k) = v) : s.getMem (BitVec.ofNat 64 (a + k)) = v := by
  rwa [BitVec.ofNat_add]

/-- A word outside the written ranges. -/
theorem fr {rs : List (Nat × Nat)} {s t : MachineState} (hm : MemEqOutside rs s t) {a : Nat} (ha : a < 2 ^ 64) (hr : ∀ rng ∈ rs, a < rng.1 ∨ rng.2 ≤ a) :
    t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := hm _ fun r h => by rw [bv_ofNat_toNat_of_lt ha]; exact hr r h

/-- A range that leaves the inputs of `ht_sign` alone. -/
def Free (r : Nat × Nat) : Prop := 0x20 ≤ r.1 ∧ r.2 ≤ RODATA_LO ∧ (r.2 ≤ 0x10e0 ∨ 0x1120 ≤ r.1) ∧ (r.2 ≤ 0x13c0 ∨ 0x1578 ≤ r.1) ∧ (r.2 ≤ 0x10000 ∨ 0x58000 ≤ r.1)

/-- The inputs of `ht_sign`. -/
structure Env (s : MachineState) (seed : BitVec 128) (lv3 : List (List Node)) (gd : GoodDigest) : Prop where
  ro : RodataAt s
  gd : DigestInMem s gd
  seed : SkSeedInMem s seed
  lv : HeapAt s ADDR_L3_HEAP 3 lv3
  dp : ∀ l < 4, DpInMem s (dpA l) (htW l) (htV l)

theorem heap_idx {l k i : Nat} {lv : List (List Node)} (hd : (lv.getD 0 []).length = htDeep l) (hlen : ∀ k, 1 ≤ k → k < htHeight l → (lv.getD k []).length = 2 ^ (htHeight l - k))
    (hk : k < htHeight l) (hi : i < (lv.getD k []).length) : i < 2 ^ (htHeight l - k) := by
  rcases Nat.eq_zero_or_pos k with rfl | h
  · rw [hd] at hi; refine lt_of_lt_of_le hi ?_
    rcases l with _ | _ | _ | l <;> simp only [htDeep, htHeight] <;> decide
  · rwa [hlen k h hk] at hi

theorem heap_frame {rs : List (Nat × Nat)} {s t : MachineState} {l H : Nat} {lv : List (List Node)} (hH : H < 2 ^ 63) (h : HeapAt s (BitVec.ofNat 64 H) l lv) (hm : MemEqOutside rs s t)
    (hr : ∀ rng ∈ rs, rng.2 ≤ H ∨ H + 64 * 2 ^ htHeight l ≤ rng.1) : HeapAt t (BitVec.ofNat 64 H) l lv := by
  refine ⟨h.deep, h.len, h.lt, fun k hk i hi => ?_⟩
  have hi' := heap_idx h.deep h.len hk hi
  have hp : 2 ^ (htHeight l - k) ≤ 2 ^ htHeight l := Nat.pow_le_pow_right (by decide) (by omega)
  have hp2 : 2 ^ htHeight l ≤ 1024 := by rcases l with _ | _ | l <;> simp only [htHeight] <;> decide
  have hn := h.mem k hk i hi
  rw [← BitVec.ofNat_add] at hn ⊢
  exact node_frame hm hn (by omega) fun r hrm => by have := hr r hrm; omega

theorem Env.frame {s t : MachineState} {seed : BitVec 128} {lv3 : List (List Node)} {gd : GoodDigest} {rs : List (Nat × Nat)} (h : Env s seed lv3 gd)
    (hm : MemEqOutside rs s t) (hr : ∀ rng ∈ rs, Free rng) : Env t seed lv3 gd := by
  have hR : RODATA_LO = 0xfffb20 := rfl
  have k1 : ∀ n : Nat, 0x10e0 ≤ n → n < 0x1120 → t.getMem (BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 n) := fun n h1 h2 =>
    fr hm (by omega) fun r hrm => by have := (hr r hrm).2.2.1; omega
  have k2 : ∀ n : Nat, 0x13c0 ≤ n → n < 0x1578 → t.getMem (BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 n) := fun n h1 h2 =>
    fr hm (by omega) fun r hrm => by have := (hr r hrm).2.2.2.1; omega
  refine ⟨fun i hi => (fr hm (by omega) fun r hrm => ?_).trans (h.ro i hi), ?_, ⟨?_, ?_⟩, ?_, fun l hl => dp_frame hl (h.dp l hl) hm fun r hrm => ?_⟩
  · have := (hr r hrm).2.1; omega
  · have e : ∀ (b a : Nat), (BitVec.ofNat 64 b : Word) + BitVec.ofNat 64 a = BitVec.ofNat 64 (b + a) := fun _ _ => (BitVec.ofNat_add ..).symm
    refine ⟨(k1 0x10e0 (by decide) (by decide)).trans h.gd.pos, fun l hl => ?_, (k1 0x1110 (by decide) (by decide)).trans h.gd.own0, (k1 0x1118 (by decide) (by decide)).trans h.gd.uLog,
      (k2 0x13c8 (by decide) (by decide)).trans h.gd.sing1, (k2 0x13d8 (by decide) (by decide)).trans h.gd.sing3, fun r hr => ?_, fun r hr => ?_, fun r => ?_⟩
    · rw [← h.gd.leaf l hl, ADDR_POS, e]; exact k1 _ (by omega) (by omega)
    · rw [← h.gd.leaves r hr, ADDR_LEAVES, e]; exact k2 _ (by omega) (by omega)
    · rw [← h.gd.owners r hr, ADDR_OWNERS, e]; exact k2 _ (by omega) (by omega)
    · have := r.isLt; rw [← h.gd.words r, ADDR_BGS_RK, e]; exact k2 _ (by omega) (by omega)
  · exact (fr (a := 0x10) hm (by decide) fun r hrm => by have := (hr r hrm).1; omega).trans h.seed.1
  · exact (fr (a := 0x18) hm (by decide) fun r hrm => by have := (hr r hrm).1; omega).trans h.seed.2
  · exact heap_frame (H := 0x50000) (by decide) h.lv hm fun r hrm => by have := (hr r hrm).2.2.2.2; change _ ∨ 0x50000 + 64 * 512 ≤ _; omega
  · have := (hr r hrm).2.2.2.2; omega

theorem meta_of_ro {s : MachineState} (h : RodataAt s) {l : Nat} (hl : l < 4) : MetaAt s (BitVec.ofNat 64 (RODATA_LO + 128 * l)) l := fun i hi => by
  rw [← BitVec.ofNat_add, ← h (16 * l + i) (by omega)]; congr 2; ring

/-! ### What layer `l` writes -/

/-- Ranges of layer `l`, with the frame of `ht_sign` at `F`. -/
def wl (p : HTPos) (l F : Nat) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1070 + 8 * l, 0x1070 + 8 * l + 8), (0x10a0 + 16 * l, 0x10a0 + 16 * l + 16), (0x1260, 0x1310), (0x1360, 0x1378), (0x1600, 0x1780),
    (slotA (1 + htChainOff l), slotA (1 + htChainOff (l + 1))), (mnodeA (singleOff p l), mnodeA (singleOff p (l + 1))), (mnodeA (dblOff l), mnodeA (dblOff (l + 1))),
    (0x4000, 0x40a0), (0x4100, 0x4428), (0x100000, 0x110000), (F - 272, F), (F + 104, F + 160)]

theorem pos_nums (p : HTPos) {l : Nat} (hl : l < 4) : p.leafAt l < htN l ∧ shallow l (p.leafAt l) ≤ 1 ∧ 4 ≤ p.uLog ∧ p.uLog ≤ singleOff p l ∧
    singleOff p (l + 1) = singleOff p l + singleLen p l ∧ singleOff p (l + 1) ≤ 6 ∧ singleLen p l = (if l % 2 = 1 ∧ shallow l (p.leafAt l) = 0 then 1 else 0) ∧
    1 + singleLen p l + htDbl l = htHeight l - shallow l (p.leafAt l) ∧ (l = 1 → singleOff p l = p.uLog) ∧ (l = 3 → shallow l (p.leafAt l) = 0 → singleOff p l = 5) := by
  obtain ⟨a0, a1, a2, a3⟩ := p.lt
  have h0 : ¬ 512 ≤ p.lf0.val := by omega
  have h2 : ¬ 512 ≤ p.lf2.val := by omega
  by_cases h1 : 896 ≤ p.lf1.val <;> by_cases h3 : 334 ≤ p.lf3.val <;> interval_cases l <;>
    simp [singleOff, singleLen, HTPos.uLog, HTPos.sh, HTPos.leafAt, shallow, htHeight, htDeep, htDbl, htN, h0, h1, h2, h3, a0, a1, a2, a3]

theorem off_nums {l : Nat} (hl : l < 4) : 0x25e0 ≤ slotA (1 + htChainOff l) ∧ slotA (1 + htChainOff (l + 1)) = slotA (1 + htChainOff l) + 32 * htL l ∧
    slotA (1 + htChainOff (l + 1)) ≤ 0x30a0 ∧ 0x3160 ≤ mnodeA (dblOff l) ∧ mnodeA (dblOff (l + 1)) = mnodeA (dblOff l) + 32 * htDbl l ∧ mnodeA (dblOff (l + 1)) ≤ 0x3540 := by
  interval_cases l <;> decide

theorem wl_free (p : HTPos) {l F : Nat} (hl : l < 4) (hF : 0x200110 ≤ F) (hF2 : F + 192 ≤ RODATA_LO) : ∀ rng ∈ wl p l F, Free rng := by
  obtain ⟨_, _, h3, h4, h5, h6, _⟩ := pos_nums p hl
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := off_nums hl
  have hR : RODATA_LO = 0xfffb20 := rfl
  have m1 : 0x3120 ≤ mnodeA (singleOff p l) := by unfold mnodeA; omega
  have m2 : mnodeA (singleOff p (l + 1)) ≤ 0x3160 := by unfold mnodeA; omega
  rw [wl]; rng; unfold Free; simp only; omega

end ShrincsGolfCandidate.S2795.Machine.HtS
