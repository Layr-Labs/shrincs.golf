import ShrincsGolfCandidate.Match.Machine.HtSignTools
import ShrincsGolfCandidate.Match.Machine.SgCache
import ShrincsGolfCandidate.Match.Machine.IfaceSign
import ShrincsGolfCandidate.Match.Machine.HtSignSearch

set_option Elab.async false

section E1HtSignOpen

/-! # `ht_open3` -/

namespace ShrincsGolfCandidate.S2769.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-- The layer 3 routine resumes from the checkpoint for each digit. -/
def SparseOpenSpec : Prop :=
  ∀ (s : MachineState) (t3 : Scheme.Top) (lf : Nat) (ds : List Nat), s.pc = SG_PC_ht_open3 →
    lf < htN 3 → SparseCacheAt s t3 → (∀ c, ds.getD c 0 < htW 3) → WDigs s ds (htL 3) →
    StackOK s 160 → 0xfcfb00 + 160 ≤ (s.getReg .x2).toNat →
    s.getReg .x10 = BitVec.ofNat 64 lf → s.getReg .x11 = BitVec.ofNat 64 (slotA (1 + htChainOff 3)) →
    SimRun signImage s (Sparse.openM lf (t3.cache.getD lf []) ds) 39009 (fun t r c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (slotA (1 + htChainOff 3), slotA 133), stk s 160] ∧
      (∀ c < htL 3, NodeAt t (BitVec.ofNat 64 (slotA (1 + htChainOff 3 + c))) (r.getD c 0)) ∧ Cost c 45509 154)

end ShrincsGolfCandidate.S2769.Machine.HtS

end E1HtSignOpen

section E1HtSignPre

/-! # The leaf that `ht_tree` takes as known is in its result -/

namespace ShrincsGolfCandidate.S2769.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

theorem inv_seqM {α : Type} {f : Nat → OracleComp HashSpec α} {P : Nat → α → Prop} (d : α) : ∀ n i, (∀ k, i ≤ k → k < i + n → PathInv (P k) (f k)) →
    PathInv (fun xs : List α => xs.length = n ∧ ∀ j < n, P (i + j) (xs.getD j d)) (seqM f n i)
  | 0, _, _ => ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | n + 1, i, h => by
    rw [seqM]
    refine (h i le_rfl (by omega)).bind fun a ha => (inv_seqM d n (i + 1) fun k h1 h2 => h k (by omega) (by omega)).bind fun xs hx => ?_
    refine ⟨by rw [List.length_cons, hx.1], fun j hj => ?_⟩
    rcases j with _ | j
    · exact ha
    · rw [List.getD_cons_succ, show i + (j + 1) = i + 1 + j by omega]; exact hx.2 j (by omega)

theorem flatten_getD {α : Type} (d : α) : ∀ (xss : List (List α)) (g j : Nat),
    (∀ i < g, (xss.getD i []).length = 12) → j < (xss.getD g []).length →
    xss.flatten.getD (12 * g + j) d = (xss.getD g []).getD j d
  | [], g, j, _, hj => by simp at hj
  | ys :: xss, 0, j, _, hj => by
    rw [List.getD_cons_zero] at hj
    rw [List.flatten_cons, Nat.mul_zero, Nat.zero_add, List.getD_append _ _ _ _ hj, List.getD_cons_zero]
  | ys :: xss, g + 1, j, h, hj => by
    have h12 := h 0 (by omega)
    rw [List.getD_cons_zero] at h12
    rw [List.getD_cons_succ] at hj
    rw [List.flatten_cons, List.getD_append_right _ _ _ _ (by omega), h12,
      show 12 * (g + 1) + j - 12 = 12 * g + j by omega, List.getD_cons_succ]
    exact flatten_getD d xss g j (fun i hi => by simpa only [List.getD_cons_succ] using h (i+1) (by omega)) hj

theorem leaves_pre (seed : BitVec 128) {l : Nat} (hl : l < 4) (tree : Nat) (p : Pre) (ds : List Nat) (hp : p.lf < htN l) :
    PathInv (fun lv => (lv.map Prod.fst).getD p.lf 0 = p.nd) (htLeavesM seed l tree (some p) ds) := by
  unfold htLeavesM
  refine (inv_seqM (P := fun g ys => ys.length = grpLeaves l g ∧ ∀ j < grpLeaves l g, p.lf = 12 * g + j → ys.getD j (0, []) = (p.nd, [])) [] (nGrps l) 0 fun g _ hg => ?_).bind fun xss hx => ?_
  · have hco : ∀ co : List Nat, PathInv (fun ys : List (Node × List Node) => ys.length = grpLeaves l g ∧ ∀ j < grpLeaves l g, p.lf = 12 * g + j → ys.getD j (0, []) = (p.nd, []))
        (seqM (fun j => if p.lf = 12 * g + j then pure (p.nd, []) else htLeafM l tree (12 * g + j) co ds) (grpLeaves l g) 0) := fun co => by
      refine (inv_seqM (P := fun j y => p.lf = 12 * g + j → y = (p.nd, [])) (0, []) (grpLeaves l g) 0 fun j _ _ => ?_).mono fun ys hy => ⟨hy.1, fun j hj h => hy.2 j hj (by omega)⟩
      by_cases h : p.lf = 12 * g + j
      · rw [if_pos h]; exact fun _ => rfl
      · exact (Out.all _).mono fun _ _ h' => absurd h' h
    by_cases h : p.lf / 12 = g
    · simp only [if_pos h, pure_bind]; exact hco _
    · simp only [if_neg h]; exact (Out.all _).bind fun co _ => hco co
  · have hg : p.lf / 12 < nGrps l := by unfold nGrps; omega
    have hall : ∀ i < p.lf / 12, (xss.getD i []).length = 12 := fun i hi => by
      rw [(hx.2 i (by omega)).1, Nat.zero_add, grpLeaves]
      omega
    have hj : p.lf % 12 < grpLeaves l (p.lf / 12) := by unfold grpLeaves; omega
    have h1 := flatten_getD (0, []) xss (p.lf / 12) (p.lf % 12) hall
      (by rw [(hx.2 _ hg).1, Nat.zero_add]; exact hj)
    have h2 := (hx.2 _ hg).2
    rw [Nat.zero_add] at h2
    rw [h2 _ hj (by omega), Nat.div_add_mod] at h1
    change (xss.flatten.map Prod.fst).getD p.lf 0 = p.nd
    rw [List.getD_eq_getElem?_getD] at h1 ⊢
    rw [List.getElem?_map]
    cases hc : xss.flatten[p.lf]? with
    | none => rw [hc] at h1; exact congrArg Prod.fst h1
    | some y => rw [hc] at h1; exact congrArg Prod.fst h1

theorem tree_pre (S : SearchFn) (seed : BitVec 128) {l : Nat} (hl : l < 4) (tree : Nat) (p : Pre) (ds : List Nat) (hp : p.lf < htN l) :
    PathInv (fun r => r.nds.getD p.lf 0 = p.nd) (htTreeS S seed l tree (some p) ds) :=
  (leaves_pre seed hl tree p ds hp).bind fun _ h => (Out.all _).bind fun _ _ => h

end ShrincsGolfCandidate.S2769.Machine.HtS

end E1HtSignPre

section E1HtSignEnv

/-! # `ht_sign`: what is kept, what a layer writes, and the way down a chosen tree -/

namespace ShrincsGolfCandidate.S2769.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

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
def Free (r : Nat × Nat) : Prop := 0x20 ≤ r.1 ∧ r.2 ≤ RO_MS ∧ (r.2 ≤ 0x10e0 ∨ 0x1120 ≤ r.1) ∧ (r.2 ≤ 0x1400 ∨ 0x1578 ≤ r.1) ∧ (r.2 ≤ 0x10000 ∨ 0x58000 ≤ r.1)

/-- The inputs of `ht_sign`. -/
structure Env (s : MachineState) (seed : BitVec 128) (t3 : Scheme.Top) (gd : GoodDigest) : Prop where
  ro : RodataAt s
  ms : MsTabs s
  gd : DigestInMem s gd
  seed : SkSeedInMem s seed
  top : TopTreeAt s t3
  dp : ∀ l < 4, DpInMem s (dpA l) (htW l) (htV l)

/-! ### Chosen trees -/

def dep : Tr → Nat
  | .tip _ => 0
  | .join _ _ a b => max (dep a) (dep b) + 1

/-- A tree of depth `m` at node `i` stays inside the heap of `2 ^ h` pairs. -/
theorem vt_frame {rs : List (Nat × Nat)} {s t : MachineState} {H N : Nat} (hH : H + 64 * N < 2 ^ 63) (hm : MemEqOutside rs s t)
    (hr : ∀ rng ∈ rs, rng.2 ≤ H ∨ H + 64 * N ≤ rng.1) : ∀ (x : VT) (tr : Tr) (i m : Nat), dep tr ≤ m → Fit tr x → (i + 1) * 2 ^ m ≤ 2 * N →
      VTAt s (BitVec.ofNat 64 H) x i → VTAt t (BitVec.ofNat 64 H) x i := by
  have nf : ∀ (i : Nat) (v : Node), i + 1 ≤ 2 * N → NodeAt s (BitVec.ofNat 64 H + BitVec.ofNat 64 (32 * i)) v → NodeAt t (BitVec.ofNat 64 H + BitVec.ofNat 64 (32 * i)) v := fun i v hi h => by
    rw [← BitVec.ofNat_add] at h ⊢
    exact node_frame hm h (by omega) fun r hrm => by have := hr r hrm; omega
  have le : ∀ i m : Nat, (i + 1) * 2 ^ m ≤ 2 * N → i + 1 ≤ 2 * N := fun i m h => (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos m)).trans h
  intro x
  induction x with
  | low v n =>
    intro tr i m _ _ hi h
    have h1 := le i m hi
    refine ⟨nf i v h1 h.1, ?_⟩
    rw [← BitVec.ofNat_add]
    exact (fr hm (by omega) fun r hrm => by have := hr r hrm; omega).trans ((congrArg s.getMem (BitVec.ofNat_add ..)).trans h.2)
  | up v x y ihx ihy =>
    intro tr i m hd hf hi h
    cases tr with
    | tip r => exact hf.elim
    | join b n a c =>
      simp only [dep] at hd
      obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [Nat.pow_succ] at hi
      have h2 : (2 * i + 1 + 1) * 2 ^ m ≤ 2 * N := by rw [show (2 * i + 1 + 1) * 2 ^ m = (i + 1) * (2 ^ m * 2) by ring]; exact hi
      exact ⟨nf i v (le i (m + 1) (by rw [Nat.pow_succ]; exact hi)) h.1, ihx a _ m (by omega) hf.2.1 ((Nat.mul_le_mul_right _ (by omega)).trans h2) h.2.1, ihy c _ m (by omega) hf.2.2 h2 h.2.2⟩

private theorem dep_shape (l nd n d i : Nat) (hnd : 0 < nd) :
    dep (shape l nd n d i) ≤ n ∧ (i = 0 → dep (shape l nd n d i) = n) := by
  induction n generalizing d i with
  | zero => simp [shape, dep]
  | succ n ih =>
    rw [shape]
    split
    · simp only [dep]; omega
    · rw [dep]
      obtain ⟨hl, he⟩ := ih (d+1) (2*i)
      have hr := (ih (d+1) (2*i+1)).1
      exact ⟨by omega, fun hi => by have := he (by omega); omega⟩

theorem dep_ht : ∀ l < 4, dep (htShape l) = htHeight l - 1 := by
  intro l hl
  exact (dep_shape l (htDeep l / 2) (htHeight l - 1) 0 0 (by interval_cases l <;> decide)).2 rfl

theorem pair_frame {rs : List (Nat × Nat)} {s t : MachineState} {l H : Nat} {p : VT × VT} (hl : l < 4) (hH : H + 64 * 2 ^ htHeight l < 2 ^ 63) (h : PairAt s (BitVec.ofNat 64 H) (htShape l) p)
    (hm : MemEqOutside rs s t) (hr : ∀ rng ∈ rs, rng.2 ≤ H ∨ H + 64 * 2 ^ htHeight l ≤ rng.1) : PairAt t (BitVec.ofNat 64 H) (htShape l) p := by
  obtain ⟨hf, h1, h2⟩ := h
  have hd := dep_ht l hl
  have hh : 9 ≤ htHeight l := by interval_cases l <;> decide
  refine ⟨hf, ?_, ?_⟩
  all_goals
    revert hf hd
    cases htShape l with
    | tip r => exact fun hf => hf.elim
    | join b n x y =>
      intro hf hd
      simp only [dep] at hd
      have e : 2 * 2 ^ htHeight l = 8 * 2 ^ (htHeight l - 2) := by
        obtain ⟨k, hk⟩ : ∃ k, htHeight l = k + 2 := ⟨_, (Nat.sub_add_cancel (by omega)).symm⟩
        rw [hk, Nat.add_sub_cancel, Nat.pow_add]; ring
      first
        | exact vt_frame hH hm hr p.1 x 2 (htHeight l - 2) (by omega) hf.1 (by omega) h1
        | exact vt_frame hH hm hr p.2 y 3 (htHeight l - 2) (by omega) hf.2 (by omega) h2

/-! ### Leaves -/

/-- Heap index of leaf `lf`. -/
abbrev lfN (l lf : Nat) : Nat := 2 ^ (htHeight l - shallow l lf) + leafIdx l lf
theorem lfN_lt : ∀ l < 4, ∀ lf < htN l, lfN l lf < 2 * 2 ^ htHeight l ∧ 4 ≤ lfN l lf := by
  intro l hl lf h
  unfold lfN shallow leafIdx
  interval_cases l <;> simp only [htHeight, htN, htDeep] at * <;>
    split_ifs <;> norm_num <;> omega


theorem leaves_frame {rs : List (Nat × Nat)} {s t : MachineState} {l H : Nat} {nds : List Node} (hl : l < 4) (hH : H + 64 * 2 ^ htHeight l < 2 ^ 63) (h : LeavesAt s (BitVec.ofNat 64 H) l nds)
    (hm : MemEqOutside rs s t) (hr : ∀ rng ∈ rs, rng.2 ≤ H ∨ H + 64 * 2 ^ htHeight l ≤ rng.1) : LeavesAt t (BitVec.ofNat 64 H) l nds :=
  ⟨h.len, h.lt, fun lf hlf => by
    have h1 : 2 ^ (htHeight l - shallow l lf) + leafIdx l lf < _ := (lfN_lt l hl lf hlf).1
    have h2 := h.mem lf hlf
    rw [← BitVec.ofNat_add] at h2 ⊢
    exact node_frame hm h2 (by omega) fun r hrm => by have := hr r hrm; omega⟩

theorem Env.frame {s t : MachineState} {seed : BitVec 128} {t3 : Scheme.Top} {gd : GoodDigest} {rs : List (Nat × Nat)} (h : Env s seed t3 gd)
    (hm : MemEqOutside rs s t) (hr : ∀ rng ∈ rs, Free rng) : Env t seed t3 gd := by
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hS : RO_MS = 0xffe7f0 := rfl
  have k1 : ∀ n : Nat, 0x10e0 ≤ n → n < 0x1120 → t.getMem (BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 n) := fun n h1 h2 =>
    fr hm (by omega) fun r hrm => by have := (hr r hrm).2.2.1; omega
  have k2 : ∀ n : Nat, 0x1400 ≤ n → n < 0x1578 → t.getMem (BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 n) := fun n h1 h2 =>
    fr hm (by omega) fun r hrm => by have := (hr r hrm).2.2.2.1; omega
  have e : ∀ (b a : Nat), (BitVec.ofNat 64 b : Word) + BitVec.ofNat 64 a = BitVec.ofNat 64 (b + a) := fun _ _ => (BitVec.ofNat_add ..).symm
  have hp : ∀ r ∈ rs, r.2 ≤ 0x50000 ∨ 0x50000 + 64 * 2 ^ htHeight 3 ≤ r.1 := fun r hrm => by have := (hr r hrm).2.2.2.2; change _ ∨ 0x50000 + 64 * 512 ≤ _; omega
  refine ⟨fun i hi => (fr hm (by omega) fun r hrm => ?_).trans (h.ro i hi), fun k hk i hi => ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun l hl => dp_frame hl (h.dp l hl) hm fun r hrm => ?_⟩
  · have := (hr r hrm).2.1; omega
  · rw [← h.ms k hk i hi, e]
    exact fr hm (by omega) fun r hrm => by have := (hr r hrm).2.1; omega
  · refine ⟨(k1 0x10e0 (by decide) (by decide)).trans h.gd.pos, fun l hl => ?_, (k1 0x1110 (by decide) (by decide)).trans h.gd.own0, (k1 0x1118 (by decide) (by decide)).trans h.gd.uLog,
      fun r hr => ?_, fun r hr => ?_, fun r => ?_⟩
    · rw [← h.gd.leaf l hl, ADDR_POS, e]; exact k1 _ (by omega) (by omega)
    · rw [← h.gd.leaves r hr, ADDR_LEAVES, e]; exact k2 _ (by omega) (by omega)
    · rw [← h.gd.owners r hr, ADDR_OWNERS, e]; exact k2 _ (by omega) (by omega)
    · have := r.isLt; rw [← h.gd.words r, ADDR_BGS_RK, e]; exact k2 _ (by omega) (by omega)
  · exact (fr (a := 0x10) hm (by decide) fun r hrm => by have := (hr r hrm).1; omega).trans h.seed.1
  · exact (fr (a := 0x18) hm (by decide) fun r hrm => by have := (hr r hrm).1; omega).trans h.seed.2
  · exact leaves_frame (H := 0x50000) (by decide) (by decide) h.top.leaves hm hp
  · exact pair_frame (H := 0x50000) (by decide) (by decide) h.top.pair hm hp
  · have := (hr r hrm).2.2.2.2; omega

theorem meta_of_ro {s : MachineState} (h : RodataAt s) {l : Nat} (hl : l < 4) : MetaAt s (BitVec.ofNat 64 (RODATA_LO + 128 * l)) l := h.meta hl

/-! ### Numbers of a layer -/

/-- Path nodes that layer `l` writes, and the slot after them. -/
abbrev nP (p : HTPos) (l : Nat) : Nat := pathLen l (p.leafAt l) - 1
abbrev pEnd (p : HTPos) (l : Nat) : Nat := laySlot p l + nP p l

theorem pos_nums (p : HTPos) {l : Nat} (hl : l < 4) : p.leafAt l < htN l ∧ shallow l (p.leafAt l) ≤ 1 ∧ 4 ≤ p.uLog ∧ p.uLog ≤ laySlot p l ∧ pEnd p l ≤ 37 ∧
    7 ≤ nP p l ∧ nP p l ≤ 9 ∧ (l < 3 → laySlot p (l + 1) = pEnd p l) ∧ (l = 3 → pEnd p l = 37) ∧ nP p l + 1 = htHeight l - shallow l (p.leafAt l) := by
  obtain ⟨⟨a0, h0⟩, ⟨a1, h1⟩, ⟨a2, h2⟩, ⟨a3, h3⟩⟩ := p
  simp only [htN] at h0 h1 h2 h3
  have n0 : ¬ 512 ≤ a0 := by omega
  have n2 : ¬ 512 ≤ a2 := by omega
  by_cases c1 : 960 ≤ a1 <;> by_cases c3 : 312 ≤ a3 <;> interval_cases l <;>
    simp [pEnd, nP, laySlot, layLen, pathLen, HTPos.uLog, HTPos.sh, HTPos.leafAt, shallow, htHeight, htDeep, htN, n0, n2, c1, c3, h0, h1, h2, h3]

theorem off_nums {l : Nat} (hl : l < 4) : 0x25e0 ≤ slotA (1 + htChainOff l) ∧ slotA (1 + htChainOff (l + 1)) = slotA (1 + htChainOff l) + 32 * htL l ∧
    slotA (1 + htChainOff (l + 1)) ≤ 0x30a0 := by
  interval_cases l <;> decide

/-! ### The way down a chosen tree -/

/-- Heap index at the end of the route `bs` from node `i`. -/
def walk : Nat → List Bool → Nat
  | i, [] => i
  | i, b :: bs => walk (2 * i + b.toNat) bs
/-- The route ends at a nonce node. -/
def Ends : Tr → List Bool → Bool
  | .tip _, bs => bs.isEmpty
  | .join _ _ _ _, [] => false
  | .join _ _ a c, b :: bs => Ends (if b then c else a) bs

theorem walk_div (bs : List Bool) : ∀ i, walk i bs / 2 ^ bs.length = i := by
  induction bs with
  | nil => intro i; simp [walk]
  | cons b bs ih =>
    intro i
    rw [walk, List.length_cons, Nat.pow_succ, ← Nat.div_div_eq_div_mul, ih]
    cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

theorem xor_one (i : Nat) : (2 * i) ^^^ 1 = 2 * i + 1 ∧ (2 * i + 1) ^^^ 1 = 2 * i := by
  constructor
  · rw [Nat.xor_one_of_even (even_two_mul i)]
  · rw [Nat.xor_one_of_odd (odd_two_mul_add_one i)]; rfl

/-- Siblings and nonce of a route, where the program reads them. -/
structure PathAt (s : MachineState) (heap : Word) (e : Nat) (n : Nat) (o : List Node × Nat) : Prop where
  len : o.1.length = n
  mer : ∀ x ∈ o.1, InMerkle x
  sib : ∀ j < n, NodeAt s (heap + BitVec.ofNat 64 (32 * (e / 2 ^ j ^^^ 1))) (o.1.getD j 0)
  non : s.getMem (heap + BitVec.ofNat 64 (32 * e + 24)) = BitVec.ofNat 64 o.2

theorem fit_val : ∀ {tr : Tr} {x : VT}, Fit tr x → InMerkle x.val
  | .tip _, .low _ _, h => h.1
  | .join _ _ _ _, .up _ _ _, h => h.1

theorem vt_val {s : MachineState} {heap : Word} {i : Nat} : ∀ {x : VT}, VTAt s heap x i → NodeAt s (heap + BitVec.ofNat 64 (32 * i)) x.val
  | .low _ _, h => h.1
  | .up _ _ _, h => h.1

/-- One more sibling on top. -/
theorem PathAt.snoc {s : MachineState} {heap : Word} {i : Nat} {b : Bool} {bs : List Bool} {o : List Node × Nat} {v : Node}
    (h : PathAt s heap (walk (2 * i + b.toNat) bs) bs.length o) (hv : NodeAt s (heap + BitVec.ofNat 64 (32 * (2 * i + (!b).toNat))) v) (hk : InMerkle v) :
    PathAt s heap (walk i (b :: bs)) (b :: bs).length (o.1 ++ [v], o.2) := by
  refine ⟨by simp [h.len], fun x hx => ?_, fun j hj => ?_, h.non⟩
  · rcases List.mem_append.1 hx with hx | hx
    · exact h.mer x hx
    · rw [List.mem_singleton.1 hx]; exact hk
  rw [List.length_cons] at hj
  rcases Nat.lt_or_ge j bs.length with hj' | hj'
  · rw [List.getD_append _ _ _ _ (by rw [h.len]; exact hj')]; exact h.sib j hj'
  · obtain rfl : j = bs.length := by omega
    rw [walk, walk_div, List.getD_append_right _ _ _ _ (by rw [h.len]), h.len, Nat.sub_self, List.getD_cons_zero]
    have := xor_one i
    cases b
    · rw [Bool.toNat_false, Nat.add_zero, this.1]; exact hv
    · rw [Bool.toNat_true, this.2]; exact hv

theorem path_at {s : MachineState} {heap : Word} : ∀ (x : VT) (tr : Tr) (i : Nat) (bs : List Bool), Fit tr x → Ends tr bs = true → VTAt s heap x i →
    PathAt s heap (walk i bs) bs.length (x.path bs)
  | .low v n, .tip r, i, [], _, _, h => ⟨rfl, fun x hx => absurd hx List.not_mem_nil, fun j hj => absurd hj (Nat.not_lt_zero j), h.2⟩
  | .low v n, .tip r, i, b :: bs, _, he, _ => by simp [Ends] at he
  | .low v n, .join _ _ _ _, i, bs, hf, _, _ => hf.elim
  | .up v x y, .tip r, i, bs, hf, _, _ => hf.elim
  | .up v x y, .join _ _ a c, i, [], _, he, _ => by simp [Ends] at he
  | .up v x y, .join _ _ a c, i, false :: bs, hf, he, h => PathAt.snoc (path_at x a (2 * i) bs hf.2.1 he h.2.1) (vt_val h.2.2) (fit_val hf.2.2)
  | .up v x y, .join _ _ a c, i, true :: bs, hf, he, h => PathAt.snoc (path_at y c (2 * i + 1) bs hf.2.2 he h.2.2) (vt_val h.2.1) (fit_val hf.2.1)

theorem open_at {s : MachineState} {heap : Word} {tr : Tr} {p : VT × VT} {bs : List Bool} (h : PairAt s heap tr p) (he : Ends tr bs = true) (hb : bs ≠ []) :
    PathAt s heap (walk 1 bs) bs.length (openPair p bs) := by
  obtain ⟨hf, h1, h2⟩ := h
  cases tr with
  | tip r => exact hf.elim
  | join _ _ a c =>
    match bs, hb, he with
    | false :: bs, _, he => exact PathAt.snoc (i := 1) (b := false) (path_at p.1 a 2 bs hf.1 he h1) (vt_val h2) (fit_val hf.2)
    | true :: bs, _, he => exact PathAt.snoc (i := 1) (b := true) (path_at p.2 c 3 bs hf.2 he h2) (vt_val h1) (fit_val hf.1)

private theorem ends_bitsOn (t : Tr) (bs : List Bool) :
    Ends t bs = (ShrincsGolfCandidate.S2769.Corr.bitsOn t bs).isSome := by
  induction bs generalizing t with
  | nil => cases t <;> rfl
  | cons b bs ih =>
    cases t with
    | tip => rfl
    | join k n a c => rw [Ends, ShrincsGolfCandidate.S2769.Corr.bitsOn, ih]; simp

private theorem walk_route (idx m k : Nat) :
    walk (k + idx / 2 ^ m) (route m idx) = k * 2 ^ m + idx := by
  induction m generalizing k with
  | zero => simp [route, walk]
  | succ m ih =>
    rw [ShrincsGolfCandidate.S2769.Corr.route_succ, walk,
        show 2 * (k + idx / 2 ^ (m + 1)) + (idx.testBit m).toNat =
          2 * k + idx / 2 ^ m by rw [ShrincsGolfCandidate.S2769.Corr.bit_div idx m]; omega,
        ih, pow_succ]
    ring

/-- The route of a leaf, and its sibling leaf. -/
theorem route_ok : ∀ l < 4, ∀ lf < htN l, Ends (htShape l) (leafRoute l lf) = true ∧ walk 1 (leafRoute l lf) = lfN l lf / 2 ∧ (leafRoute l lf).length = pathLen l lf - 1 := by
  intro l hl lf hf
  refine ⟨by rw [ends_bitsOn, ShrincsGolfCandidate.S2769.Corr.bits_ht l hl lf hf]; rfl, ?_, by simp [leafRoute, route]⟩
  have hi : leafIdx l lf / 2 < 2 ^ (pathLen l lf - 1) := by
    unfold pathLen shallow leafIdx
    interval_cases l <;> simp only [htN, htHeight, htDeep] at * <;>
      split_ifs <;> norm_num <;> omega
  have he := walk_route (leafIdx l lf / 2) (pathLen l lf - 1) 1
  rw [Nat.div_eq_of_lt hi, Nat.add_zero, Nat.one_mul] at he
  have hlen : 1 ≤ pathLen l lf := by
    unfold pathLen shallow
    interval_cases l <;> simp only [htHeight] <;> split <;> decide
  rw [leafRoute, he]
  change _ = (2 ^ pathLen l lf + leafIdx l lf) / 2
  have hh : 2 ^ pathLen l lf = 2 ^ (pathLen l lf - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel hlen]
  rw [hh]; omega

theorem sib_ok : ∀ l < 4, ∀ lf < htN l, leafAtIdx l (shallow l lf) (leafIdx l lf ^^^ 1) = lf ^^^ 1 ∧ lf ^^^ 1 < htN l ∧ lfN l (lf ^^^ 1) = lfN l lf ^^^ 1 := by
  intro l hl lf h
  have toggle (n : Nat) : n ^^^ 1 = if n % 2 = 0 then n + 1 else n - 1 := by
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [if_pos h]; exact Nat.xor_one_of_even (Nat.even_iff.2 h)
    · rw [if_neg (by omega)]; exact Nat.xor_one_of_odd (Nat.odd_iff.2 h)
  have plus (a b : Nat) (he : a % 2 = 0) : (a + b) ^^^ 1 = a + (b ^^^ 1) := by
    rw [toggle, toggle, Nat.add_mod a b 2, he, Nat.zero_add, Nat.mod_mod]
    split <;> omega
  have geom : htDeep l % 2 = 0 ∧ htDeep l / 2 % 2 = 0 ∧ htN l % 2 = 0 ∧
      (2 ^ htHeight l) % 2 = 0 ∧ (2 ^ (htHeight l - 1)) % 2 = 0 := by interval_cases l <;> decide
  obtain ⟨h0,h1,h2,h3,h4⟩ := geom
  have bn (n : Nat) (he : n % 2 = 0) : lf ^^^ 1 < n ↔ lf < n := by rw [toggle]; split <;> omega
  have hb := (bn _ h2).mpr h
  unfold lfN leafAtIdx shallow leafIdx
  by_cases e : htDeep l ≤ lf
  · have f : htDeep l ≤ lf ^^^ 1 := by have := bn _ h0; omega
    have g : lf ^^^ 1 = htDeep l + ((lf - htDeep l) ^^^ 1) := by rw [← plus _ _ h0, Nat.add_sub_of_le e]
    simp only [if_pos e, if_pos f, one_ne_zero, if_false, plus _ _ h1, plus _ _ h4]
    exact ⟨by omega, hb, by congr 1; omega⟩
  · have f : ¬htDeep l ≤ lf ^^^ 1 := by have := bn _ h0; omega
    simp only [if_neg e, if_neg f, if_true, Nat.sub_zero, plus _ _ h3, hb, and_self]


end ShrincsGolfCandidate.S2769.Machine.HtS

end E1HtSignEnv

section E1HtSignStep

/-!
# the parts of `ht_sign`, stated

Round `l` (0 to 3) starts at word 28. It computes the sibling leaf of layer `l` (`SibSpec`, words 28 to 87 and 152, 153; in round 0 `Sib0Spec` reads the one that
`hs_pre0` made, words 28 to 53, 152, 154 to 158, 75 to 87). Round 0 then asks the message call of the accepted pair of the few-time top once more (`Ag0Spec`, 130 to 151
and 202 to 206; 2,760 has no counter search). Round `l + 1` builds tree `l`, whose last call gives the word of layer `l + 1` (`TreeRSpec`, 88 to 129). `KeepSpec` (207 to 230) puts layer `l` where the next round reads it (`Wait`). `TopSpec` (231 to 242) opens layer 3.

`TreeRSpec` follows from `HtTreeUSpec`, the others need no search. `HtSignRest.lean` proves `HtSignSpec` from them.
-/

namespace ShrincsGolfCandidate.S2769.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

/-! ### Frame and registers -/

/-- The frame of `ht_sign`: 224 bytes at `F`. -/
structure Fr (F : Nat) : Prop where
  f8 : F % 8 = 0
  lo : 0xfe0000 + 304 ≤ F
  hi : F + 224 ≤ RO_MS

theorem Fr.num {F : Nat} (h : Fr F) : 0xfe0130 ≤ F ∧ F + 224 ≤ RO_MS ∧ RO_MS ≤ 0x1000000 := ⟨h.lo, h.hi, by decide⟩

/-- Message of layer 0, in the frame. -/
structure FM (s : MachineState) (F : Nat) (msg : Node × Node) : Prop where
  a0 : s.getMem (BitVec.ofNat 64 (F + 104)) = nodeLo0 msg.1
  a1 : s.getMem (BitVec.ofNat 64 (F + 112)) = nodeLo1 msg.1
  a2 : s.getMem (BitVec.ofNat 64 (F + 120)) = BitVec.ofNat 64 (nodeHiBit msg.1)
  b0 : s.getMem (BitVec.ofNat 64 (F + 128)) = nodeLo0 msg.2
  b1 : s.getMem (BitVec.ofNat 64 (F + 136)) = nodeLo1 msg.2
  b2 : s.getMem (BitVec.ofNat 64 (F + 144)) = BitVec.ofNat 64 (nodeHiBit msg.2)

theorem FM.frame {rs : List (Nat × Nat)} {s t : MachineState} {F : Nat} {msg : Node × Node} (h : FM s F msg) (hm : MemEqOutside rs s t) (hF : F + 160 < 2 ^ 64)
    (hr : ∀ rng ∈ rs, rng.2 ≤ F + 104 ∨ F + 152 ≤ rng.1) : FM t F msg := by
  have k : ∀ n : Nat, 104 ≤ n → n < 152 → t.getMem (BitVec.ofNat 64 (F + n)) = s.getMem (BitVec.ofNat 64 (F + n)) := fun n h1 h2 => fr hm (by omega) fun r hrm => by have := hr r hrm; omega
  exact ⟨(k _ (by decide) (by decide)).trans h.a0, (k _ (by decide) (by decide)).trans h.a1, (k _ (by decide) (by decide)).trans h.a2,
    (k _ (by decide) (by decide)).trans h.b0, (k _ (by decide) (by decide)).trans h.b1, (k _ (by decide) (by decide)).trans h.b2⟩

/-- The place of the next path node, in the frame. -/
def PT (s : MachineState) (F d : Nat) : Prop := s.getMem (BitVec.ofNat 64 (F + 160)) = BitVec.ofNat 64 (mnodeA d)
theorem PT.frame {rs : List (Nat × Nat)} {s t : MachineState} {F d : Nat} (h : PT s F d) (hm : MemEqOutside rs s t) (hF : F + 168 < 2 ^ 64)
    (hr : ∀ rng ∈ rs, rng.2 ≤ F + 160 ∨ F + 168 ≤ rng.1) : PT t F d := (fr hm (by omega) fun r h => by have := hr r h; omega).trans h

/-- Registers of layer `l`; `i` is the round counter (`l`, and `l + 1` after `hs_keep`), `H` the heap of the tree. -/
structure LR (t : MachineState) (F l i H : Nat) (p : HTPos) : Prop where
  x2 : t.getReg .x2 = BitVec.ofNat 64 F
  x20 : t.getReg .x20 = BitVec.ofNat 64 i
  x21 : t.getReg .x21 = BitVec.ofNat 64 (htTree l p.nat)
  x22 : t.getReg .x22 = BitVec.ofNat 64 (p.leafAt l)
  x23 : t.getReg .x23 = BitVec.ofNat 64 (lfN l (p.leafAt l))
  x25 : t.getReg .x25 = BitVec.ofNat 64 H
  x27 : t.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * l)

def topH (l : Nat) : Nat := if l = 3 then 0x50000 else 0x100000

/-! ### Invariants -/

/-- The sibling leaf `up` of layer `l` is known; its node is in the frame, its coefficients are at `0x6400`. -/
structure Sib (s : MachineState) (p : HTPos) (F l : Nat) (up : Pre) : Prop where
  lr : LR s F l l (topH l) p
  lf : up.lf = p.leafAt l ^^^ 1
  mer : InLeaf l up.nd
  nd : NodeAt s (BitVec.ofNat 64 (F + 168)) up.nd
  co : l < 3 → CoefAt s 0x6400#64 up.coefs
  rem : W2At s (ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1))) (auth0Strip l up.nd).1

/-- Counter and word of layer `l`. -/
structure Got (s : MachineState) (l ctr : Nat) (ds : List Nat) : Prop where
  ctr : s.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l)) = BitVec.ofNat 64 ctr
  wd : WDigs s ds (htL l)
  lt : ∀ c, ds.getD c 0 < htW l

/-- Layer `l` waits for its tree: sibling leaf, counter, word, and its four numbers in the frame. -/
structure Wait (s : MachineState) (p : HTPos) (F l ctr : Nat) (pre : Pre) (ds : List Nat) : Prop where
  got : Got s l ctr ds
  lf : pre.lf = p.leafAt l ^^^ 1
  mer : InLeaf l pre.nd
  nd : NodeAt s ADDR_AUTH0 pre.nd
  co : l < 3 → CoefAt s coefBufB pre.coefs
  rem : W2At s (ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1))) (auth0Strip l pre.nd).1
  pt : PT s F (laySlot p l)
  tree : s.getMem (BitVec.ofNat 64 (F + 192)) = BitVec.ofNat 64 (htTree l p.nat)
  leaf : s.getMem (BitVec.ofNat 64 (F + 200)) = BitVec.ofNat 64 (p.leafAt l)
  node : s.getMem (BitVec.ofNat 64 (F + 208)) = BitVec.ofNat 64 (lfN l (p.leafAt l))
  row : s.getMem (BitVec.ofNat 64 (F + 216)) = BitVec.ofNat 64 (RODATA_LO + 128 * l)

/-! ### What the parts write -/

def sibR (l F : Nat) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x10a0 + 16 * l, 0x10a0 + 16 * l + 16), (0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x6400, 0x6728), (F - 304, F), (F + 168, F + 192)]
def sib0R (F : Nat) : List (Nat × Nat) := [(0x10a0, 0x10b0), (F + 168, F + 192)]
def ag0R : List (Nat × Nat) := [(0x1000, 0x1060), (0x1070, 0x1078)]
def treeR (p : HTPos) (l F : Nat) : List (Nat × Nat) :=
  uMem ++ [(0x1070 + 8 * (l + 1), 0x1070 + 8 * (l + 1) + 8), (0x1600, 0x1780), (0x3600, 0x38d0), (0x1a20 + 8 * l, 0x1a20 + 8 * l + 8), (slotA (1 + htChainOff l), slotA (1 + htChainOff (l + 1))),
    (mnodeA (laySlot p l), mnodeA (pEnd p l)), (0x4000, 0x41a0), (0x5c00, 0x5f28), (0x100000, 0x110000), (MS_STATE, MS_TAB_END), (F - 304, F), (F + 160, F + 168)]
def keepR (F : Nat) : List (Nat × Nat) := [(0x1360, 0x1378), (0x6000, 0x6328), (F + 192, F + 224)]
def topR (p : HTPos) (F : Nat) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x1a38, 0x1a40), (slotA (1 + htChainOff 3), slotA 133), (mnodeA (laySlot p 3), mnodeA 37), (0x4000, 0x41a0), (0x6000, 0x6328), (F - 304, F), (F + 160, F + 168)]

/-! ### The parts -/

/-- Blocks of the sibling leaf of layer `l`. -/
def sibBl (l : Nat) : Nat := if l = 3 then 0 else htL l * (htW l - 1) + 15 + dblN l

/-- Words 28 to 87 (and 152, 153 for layers 1 and 2), in rounds 1 to 3. -/
def SibSpec : Prop := ∀ (s : MachineState) (seed : BitVec 128) (t3 : Scheme.Top) (gd : GoodDigest) (F l : Nat), Fr F → 0 < l → l < 4 → s.pc = hsP 28 → s.getReg .x2 = BitVec.ofNat 64 F →
  s.getReg .x20 = BitVec.ofNat 64 l → Env s seed t3 gd →
  SimRun signImage s (sibM seed t3 gd.pos l) 290000 (fun t up c => t.pc = (if l = 0 then hsP 130 else hsP 88) ∧ Sib t gd.pos F l up ∧ t.getReg .x8 = BitVec.ofNat 64 (auth0Strip l up.nd).2 ∧
    (l = 3 → up.nd = (authPath 3 (gd.pos.leafAt 3) t3.nds t3.pair).1.getD 0 0) ∧ RegsPreserved allClob s t ∧ MemEqOutside (sibR l F) s t ∧ Cost c 290000 (sibBl l))

/-- Round 0, words 28 to 53, 152, 154 to 158 and 75 to 87: the sibling leaf `up` of layer 0, made by `hs_pre0`, is read from `ADDR_AUTH0`. -/
def Sib0Spec : Prop := ∀ (s : MachineState) (seed : BitVec 128) (t3 : Scheme.Top) (gd : GoodDigest) (F : Nat) (up : Pre), Fr F → s.pc = hsP 28 →
  s.getReg .x2 = BitVec.ofNat 64 F → s.getReg .x20 = BitVec.ofNat 64 0 → Env s seed t3 gd → up.lf = gd.pos.leafAt 0 ^^^ 1 → InLeaf 0 up.nd → NodeAt s ADDR_AUTH0 up.nd →
  CoefAt s 0x6400#64 up.coefs →
  ∃ t k c, k ≤ 800 ∧ c ≤ 800 ∧ Steps signImage s k c t ∧ t.pc = hsP 130 ∧ Sib t gd.pos F 0 up ∧ t.getReg .x8 = BitVec.ofNat 64 (auth0Strip 0 up.nd).2 ∧
    RegsPreserved allClob s t ∧ MemEqOutside (sib0R F) s t

/-- Words 130 to 151 and 202 to 206: the message call of the accepted pair `msg` once more (`againS0`), counter 0 to `ADDR_CTRS`; the word `ds` stays. -/
def Ag0Spec : Prop := ∀ (s : MachineState) (gd : GoodDigest) (msg : Node × Node) (F : Nat) (up : Pre) (ds : List Nat), Fr F → s.pc = hsP 130 →
  FM s F msg → InMerkle msg.1 → InMerkle msg.2 → Sib s gd.pos F 0 up → WDigs s ds (htL 0) → (∀ c, ds.getD c 0 < htW 0) →
  SimRun signImage s (againS0 gd.pos msg) 30 (fun t _ c => t.pc = hsP 207 ∧ LR t F 0 0 (topH 0) gd.pos ∧ Got t 0 0 ds ∧
    RegsPreserved allClob s t ∧ MemEqOutside ag0R s t ∧ Cost c 30 1)

/-- Words 88 to 129 in round `l + 1`: tree `l`, and the word of layer `l + 1`. -/
def TreeRSpec : Prop := ∀ (s : MachineState) (seed : BitVec 128) (t3 : Scheme.Top) (gd : GoodDigest) (F l ctr : Nat) (pre up : Pre) (ds : List Nat), Fr F → l < 3 → s.pc = hsP 88 →
  Env s seed t3 gd → Wait s gd.pos F l ctr pre ds → Sib s gd.pos F (l + 1) up → s.getReg .x8 = BitVec.ofNat 64 (auth0Strip (l + 1) up.nd).2 →
  SimRun signImage s (signTreeS (againU fullUP) seed gd.pos l ctr pre up ds) (trCyc l + msCyc l + PC * mTop l + 300 + (trBl l + mTop l + 1)) (fun t r c =>
    RegsPreserved allClob s t ∧ MemEqOutside (treeR gd.pos l F) s t ∧ Cost c (trCyc l + msCyc l + PC * mTop l + 300) (trBl l + mTop l + 1) ∧
    match r with
    | .inl k => k = l + 1 ∧ t.pc = hsP 243 ∧ t.getReg .x10 = BitVec.ofNat 64 k
    | .inr (o, d) => t.pc = hsP 207 ∧ LR t F (l + 1) (l + 1) (topH (l + 1)) gd.pos ∧ Got t (l + 1) 0 d ∧ LayerInMem t gd.pos l o ∧ PT t F (laySlot gd.pos (l + 1)))

/-- Words 207 to 230. -/
def KeepSpec : Prop := ∀ (s : MachineState) (p : HTPos) (F l ctr : Nat) (up : Pre) (ds : List Nat), Fr F → l < 4 → s.pc = hsP 207 → Sib s p F l up → Got s l ctr ds → PT s F (laySlot p l) →
  ∃ t k, k ≤ 500 ∧ Steps signImage s k k t ∧ t.pc = (if l < 3 then hsP 28 else hsP 231) ∧ LR t F l (l + 1) (topH l) p ∧ Wait t p F l ctr up ds ∧
    RegsPreserved allClob s t ∧ MemEqOutside (keepR F) s t

/-- Words 231 to 242: layer 3 is opened. -/
def TopSpec : Prop := ∀ (s : MachineState) (seed : BitVec 128) (t3 : Scheme.Top) (gd : GoodDigest) (F : Nat) (pre : Pre) (ds : List Nat), Fr F → s.pc = hsP 231 → Env s seed t3 gd →
  LR s F 3 4 (topH 3) gd.pos → Wait s gd.pos F 3 0 pre ds → pre.nd = (authPath 3 (gd.pos.leafAt 3) t3.nds t3.pair).1.getD 0 0 →
  SimRun signImage s (signTopM seed t3 gd.pos ds) 90000 (fun t o c => t.pc = hsP 243 ∧ t.getReg .x10 = -1 ∧ LayerInMem t gd.pos 3 o ∧
    RegsPreserved allClob s t ∧ MemEqOutside (topR gd.pos F) s t ∧ Cost c 90000 154)

/-! ### Entry and exit -/

def svR : List Reg := [.x1, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]

/-- The registers of `s` are saved at `F`. -/
def Sv (s t : MachineState) (F : Nat) : Prop := ∀ i < 13, t.getMem (BitVec.ofNat 64 (F + 8 * i)) = s.getReg (svR.getD i .x1)

/-- Words 0 to 27. -/
def EntrySpec : Prop := ∀ (s : MachineState) (F d : Nat) (msg : Node × Node), Fr F → s.pc = SG_PC_ht_sign → s.getReg .x2 = BitVec.ofNat 64 (F + 224) → d ≤ 6 →
  s.getMem (BitVec.ofNat 64 0x1118) = BitVec.ofNat 64 d → NodeRegs s .x10 .x11 .x12 msg.1 → NodeRegs s .x13 .x14 .x15 msg.2 →
  ∃ t, Steps signImage s 28 28 t ∧ t.pc = hsP 28 ∧ t.getReg .x2 = BitVec.ofNat 64 F ∧ t.getReg .x20 = BitVec.ofNat 64 0 ∧ Sv s t F ∧ FM t F msg ∧ PT t F d ∧
    RegsPreserved [.x2, .x5, .x6, .x20] s t ∧ MemEqOutside [(F, F + 168)] s t

/-- Words 243 and 244, and `restore`. -/
def ExitSpec : Prop := ∀ (s0 s : MachineState) (F : Nat), Fr F → s.pc = hsP 243 → s0.getReg .x2 = BitVec.ofNat 64 (F + 224) → s.getReg .x2 = BitVec.ofNat 64 F → Sv s0 s F →
  RegsPreserved (.x2 :: allClob) s0 s →
  ∃ t, Steps signImage s 17 17 t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = s.getReg .x10 ∧ RegsPreserved callerClob s0 t ∧ ∀ a, t.getMem a = s.getMem a

end ShrincsGolfCandidate.S2769.Machine.HtS

end E1HtSignStep
