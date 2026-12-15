import ShrincsGolfCandidate.Match.Machine.SparseSpec
import ShrincsGolfCandidate.Match.Machine.HtSignSearch
import ShrincsGolfCandidate.Match.Machine.GuestRun
import ShrincsGolfCandidate.Match.Machine.PackStub

set_option Elab.async false

/-! # `SG_scan` and `SG_commit` as cold guest code (PR 898 port, unit HT-3)

898's `Retry.Probe` (HtOpenLoop, `SG_scan`: newest-first record scan) and `Retry.Commit` (HtOpenProof, `SG_commit`:
copy the winning heap and WOTS word into the retry record, then bump the layer count), with `Steps signImage` ->
`ColdSteps` (`symRun_cold_sound`; `obligsSafe`; addresses below `0xfd0000`). Converted by `tools/p99b_cold.py`
from 898's text; 898 names kept so HtOpenProof / SparseTree's `Retry.*` use them unchanged.

Worst case of `SG_commit` (`Commit.commit_run` / `Commit.record`): `k ≤ 41077` guest instructions with `k` cycles
(two copy loops of 5 instructions per word: `words l ≤ 8192` heap words, `htL (l+1) ≤ 22` digits). Under the VM
(`GuestRun.steps`: 30 host cycles per guest cycle) that is `≤ 30 * 41077 = 1,232,310` host cycles per call, one call
per layer (≤ 3 per attempt). -/

namespace ShrincsGolfCandidate.S2769.Machine.Retry

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.HybridSafe

/-- 898's `ev` (HtSignPath) with the VM-safe obligations. -/
macro "cev" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [Result.toState_getReg, Result.toState_getMem, Result.toState_pc, RegFile.get, E.eval, BinOp.eval,
    CmpOp.eval, memEval, Addr.eval, Result.obligsSafe, Oblig.allSafe, Oblig.holdsSafe, bv_ofNat_add, BitVec.add_zero,
    and_true, $ts,*])

/-- 898's `rng` / `rngat` (HtSignStep), renamed so both can be imported. -/
macro "crng" : tactic => `(tactic| simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true])
macro "crngat" h:ident : tactic => `(tactic| simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at $h:ident ⊢)

/-- An aligned 8-byte access below the VM window. -/
theorem sav8 {a : Nat} (h8 : a % 8 = 0) (h : a + 8 ≤ 0xfd0000) : safeAccessValid (BitVec.ofNat 64 a) 8 = true :=
  Open3.safe8 h8 (by omega) (.inl (by omega))

/-- An aligned 8-byte access below or above the VM window (stack frames live above `VM_HI`). -/
theorem sav8' {a : Nat} (h8 : a % 8 = 0) (h : a + 8 ≤ 0xfd0000 ∨ (0xfe0000 ≤ a ∧ a + 8 ≤ 0x1000000)) :
    safeAccessValid (BitVec.ofNat 64 a) 8 = true := by
  rcases h with h | h
  · exact Open3.safe8 h8 (by omega) (.inl (by omega))
  · exact Open3.safe8 h8 h.2 (.inr h.1)

theorem sh3 : (3#64 : Word).toNat % 64 = 3 := rfl

/-- Words written to one range (898 HtSignPath `memOne`). -/
theorem memOne {s t : MachineState} {lo hi : Nat} (hhi : hi < 2 ^ 64)
    (h : ∀ a : Word, (∀ n : Nat, lo ≤ n → n < hi → a ≠ BitVec.ofNat 64 n) → t.getMem a = s.getMem a) :
    MemEqOutside [(lo, hi)] s t := fun a ha => h a (by
  rintro n h1 h2 rfl; have := ha _ List.mem_cons_self; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp only at this; omega)

namespace Tl
/-! 898 `HtS` helpers (HtSignTools / HtSignStep / HtSign), copied so this file needs no HTA module. -/

theorem ofN {a k : Nat} (h : a + k < 2 ^ 64) : (BitVec.ofNat 64 a + BitVec.ofNat 64 k).toNat = a + k := by
  rw [← BitVec.ofNat_add, bv_ofNat_toNat_of_lt h]

theorem node_frame {rs : List (Nat × Nat)} {s t : MachineState} {a : Nat} {nd : Node} (hm : MemEqOutside rs s t) (h : NodeAt s (BitVec.ofNat 64 a) nd)
    (ha : a + 24 < 2 ^ 64) (hr : ∀ rng ∈ rs, rng.2 ≤ a ∨ a + 24 ≤ rng.1) : NodeAt t (BitVec.ofNat 64 a) nd := by
  refine NodeAt.of_memEqOutside hm h (fun r h => ?_) (fun r h => ?_) (fun r h => ?_) <;> have := hr r h
  · rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  · rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, ofN (by omega)]; omega
  · rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, ofN (by omega)]; omega

theorem fr {rs : List (Nat × Nat)} {s t : MachineState} (hm : MemEqOutside rs s t) {a : Nat} (ha : a < 2 ^ 64) (hr : ∀ rng ∈ rs, a < rng.1 ∨ rng.2 ≤ a) :
    t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := hm _ fun r h => by rw [bv_ofNat_toNat_of_lt ha]; exact hr r h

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
  | low v n mid =>
    intro tr i m _ _ hi h
    have h1 := le i m hi
    refine ⟨nf i v h1 h.1, ?_⟩
    rw [← BitVec.ofNat_add]
    exact (fr hm (by omega) fun r hrm => by have := hr r hrm; omega).trans ((congrArg s.getMem (BitVec.ofNat_add ..)).trans h.2)
  | up v x y mid ihx ihy =>
    intro tr i m hd hf hi h
    cases tr with
    | tip r => exact hf.elim
    | join b n a c =>
      simp only [dep] at hd
      obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [Nat.pow_succ] at hi
      have h2 : (2 * i + 1 + 1) * 2 ^ m ≤ 2 * N := by rw [show (2 * i + 1 + 1) * 2 ^ m = (i + 1) * (2 ^ m * 2) by ring]; exact hi
      exact ⟨nf i v (le i (m + 1) (by rw [Nat.pow_succ]; exact hi)) h.1, ihx a _ m (by omega) hf.2.1 ((Nat.mul_le_mul_right _ (by omega)).trans h2) h.2.1, ihy c _ m (by omega) hf.2.2 h2 h.2.2⟩

theorem dep_ht : ∀ l < 4, dep (htShape l) = htHeight l := by decide +kernel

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
      have e : 2 * 2 ^ htHeight l = 4 * 2 ^ (htHeight l - 1) := by
        obtain ⟨k, hk⟩ : ∃ k, htHeight l = k + 1 := ⟨_, (Nat.sub_add_cancel (by omega)).symm⟩
        rw [hk, Nat.add_sub_cancel, Nat.pow_add]; ring
      first
        | exact vt_frame hH hm hr p.1 x 2 (htHeight l - 1) (by omega) hf.1 (by omega) h1
        | exact vt_frame hH hm hr p.2 y 3 (htHeight l - 1) (by omega) hf.2 (by omega) h2

theorem digs_lt {l : Nat} {ds : List Nat} (hl : l < 4) (h : WotsOK l ds) (c : Nat) : ds.getD c 0 < htW l := by
  rw [List.getD_eq_getElem?_getD]
  rcases lt_or_ge c ds.length with hc | hc
  · rw [List.getElem?_eq_getElem hc]; exact h.2.1 _ (List.getElem_mem hc)
  · rw [List.getElem?_eq_none hc]; interval_cases l <;> decide

/-- 898 `HtS.Hit.pc` (= `SG_PC_hit`). -/
abbrev hitPC : Word := 0x4c94#64

end Tl

end ShrincsGolfCandidate.S2769.Machine.Retry

/-! ### `SG_scan` (898 HtOpenLoop `Retry.Probe`) -/

namespace ShrincsGolfCandidate.S2769.Machine.Retry.Probe
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open FtsOwn
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.HybridSafe
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

abbrev W := BitVec.ofNat 64
abbrev pc (i : Nat) := W (0x4dc4+4*i)
abbrev part (i n : Nat) := (CODE_SG_scan.drop i).take n
shrincs_block check := symRun {} (part 0 1) (pc 0) 60
shrincs_block read := symRun {} (part 1 5) (pc 1) 60
shrincs_block found := symRun {} (part 6 2) (pc 6) 60
shrincs_block miss := symRun {} (part 8 2) (pc 8) 60
abbrev changes := [Reg.x10,.x14,.x15]
abbrev addr (b d i : Nat) := b+i*d
variable {s t : MachineState} {b d n : Nat} {key : Word}

structure Input (s : MachineState) (b d n : Nat) (key : Word) : Prop where
  start : s.pc = pc 0
  count : s.getReg .x10 = W n
  base : s.getReg .x11 = W b
  stride : s.getReg .x12 = W d
  keyReg : s.getReg .x13 = key

def Output (t : MachineState) (b d : Nat) : Option Nat → Prop
  | none => t.getReg .x10 = 0#64 ∧ t.getReg .x14 = 0#64
  | some i => t.getReg .x10 = W (i+1) ∧ t.getReg .x14 = W (addr b d i)

section

theorem first (h : Input s b d n key) (hn : n ≤ REJ_CAP+1) :
    ∃ t, ColdSteps s 1 1 t ∧ t.pc = (if n = 0 then pc 8 else pc 1) ∧
      (∀ r, t.getReg r = s.getReg r) ∧ ∀ y, t.getMem y = s.getMem y := by
  refine ⟨_,symRun_cold_sound check (CodeAt.sub codeAt_SG_scan 0 1 (by decide)) s h.start trivial,?_,fun r => by cases r <;> rfl,fun _ => rfl⟩
  cev [check.res,h.count,W,beq_iff_eq]
  unfold REJ_CAP at hn
  by_cases e : n = 0
  · subst n; rfl
  · rw [if_neg e, if_neg (by exact fun hh => e ((ofNat_inj (a := n) (b := 0) (by omega) (by decide)).mp hh))]

theorem probe (hp : s.pc = pc 1) (x10 : s.getReg .x10 = W (n+1)) (x11 : s.getReg .x11 = W b)
    (x12 : s.getReg .x12 = W d) (x13 : s.getReg .x13 = key)
    (valid : addr b d n % 8 = 0 ∧ addr b d n + 8 ≤ 0xfd0000) :
    ∃ t, ColdSteps s 5 8 t ∧ t.pc = (if cell s (addr b d n) = key then pc 6 else pc 0) ∧
      t.getReg .x10 = W n ∧ t.getReg .x14 = W (addr b d n) ∧
      RegsPreserved changes s t ∧ ∀ y, t.getMem y = s.getMem y := by
  have sub : W (n+1) + 18446744073709551615#64 = W n := by
    rw [W,BitVec.ofNat_add,BitVec.add_assoc,show BitVec.ofNat 64 1 + 18446744073709551615#64 = 0#64 from rfl,BitVec.add_zero]
  refine ⟨_,symRun_cold_sound read (CodeAt.sub codeAt_SG_scan 1 5 (by decide)) s hp ?_,?_,?_,?_,
    SymState.regsPreserved rfl _ _,SymState.memEq_of_nil rfl _ _⟩
  all_goals cev [read.res,x10,x11,x12,x13,W,sub,bv_ofNat_mul,bv_ofNat_add,bne_iff_ne]
  · exact sav8 valid.1 valid.2
  · rw [ite_not]; rfl

theorem absent (hp : s.pc = pc 8) (x10 : s.getReg .x10 = 0#64) :
    ∃ t, ColdSteps s 2 2 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      Output t b d none ∧ RegsPreserved changes s t ∧ ∀ y, t.getMem y = s.getMem y :=
  ⟨_,symRun_cold_sound miss (CodeAt.sub codeAt_SG_scan 8 2 (by decide)) s hp trivial,rfl,
    ⟨x10,rfl⟩,SymState.regsPreserved rfl _ _,SymState.memEq_of_nil rfl _ _⟩

theorem present (hp : s.pc = pc 6) (x10 : s.getReg .x10 = W n)
    (x14 : s.getReg .x14 = W (addr b d n)) :
    ∃ t, ColdSteps s 2 2 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      Output t b d (some n) ∧ RegsPreserved changes s t ∧ ∀ y, t.getMem y = s.getMem y := by
  refine ⟨_,symRun_cold_sound found (CodeAt.sub codeAt_SG_scan 6 2 (by decide)) s hp trivial,rfl,
    ⟨?_,x14⟩,SymState.regsPreserved rfl _ _,SymState.memEq_of_nil rfl _ _⟩
  cev [found.res,x10,W,bv_ofNat_add]

theorem scan_eq {addr' : Nat → Nat} (h : ∀ i, addr b d i = addr' i)
    (m : ∀ y, t.getMem y = s.getMem y) :
    scan t (addr b d) key n = scan s addr' key n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : cell t (addr b d n) = cell s (addr' n) := by rw [h]; exact m _
    simp only [scan,ih,e]

theorem loop (h : Input s b d n key) (hn : n ≤ REJ_CAP+1)
    (valid : ∀ i < n, addr b d i % 8 = 0 ∧ addr b d i + 8 ≤ 0xfd0000) :
    ∃ t k c, k ≤ 6*n+3 ∧ c ≤ 9*n+3 ∧ ColdSteps s k c t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ Output t b d (scan s (addr b d) key n) ∧
      RegsPreserved changes s t ∧ ∀ y, t.getMem y = s.getMem y := by
  induction n generalizing s
  all_goals
    obtain ⟨u,z,pu,r,m⟩ := first h hn
    have r0 : RegsPreserved changes s u := fun x _ => r x
  case zero =>
    rw [if_pos rfl] at pu
    obtain ⟨v,y,pv,out,rv,mv⟩ := absent (b := b) (d := d) pu ((r _).trans h.count)
    rw [r] at pv
    exact ⟨v,3,3,le_rfl,le_rfl,z.trans y,pv,out,r0.trans rv (fun _ x => x) (fun _ x => x),
      fun a => (mv a).trans (m a)⟩
  case succ n ih =>
    rw [if_neg (by omega)] at pu
    obtain ⟨v,y,pv,v10,v14,rv,mv⟩ := probe pu ((r _).trans h.count)
      ((r _).trans h.base) ((r _).trans h.stride) ((r _).trans h.keyReg) (valid n (by omega))
    have R := r0.trans rv (c := changes) (fun _ x => x) (fun _ x => x)
    have M : ∀ a, v.getMem a = s.getMem a := fun a => (mv a).trans (m a)
    have eq : cell u (addr b d n) = cell s (addr b d n) := m _
    rw [eq] at pv
    rw [scan]
    by_cases e : cell s (addr b d n) = key
    · rw [if_pos e] at pv ⊢
      obtain ⟨w,j,pw,out,rw',mw⟩ := present pv v10 v14
      rw [R _ (by decide)] at pw
      exact ⟨w,8,11,by omega,by omega,(z.trans y).trans j,pw,out,
        R.trans rw' (fun _ x => x) (fun _ x => x),fun a => (mw a).trans (M a)⟩
    rw [if_neg e] at pv ⊢
    obtain ⟨w,k,c,hk,hc,j,pw,out,rw',mw⟩ := ih
      ⟨pv,v10,(R _ (by decide)).trans h.base,(R _ (by decide)).trans h.stride,
        (R _ (by decide)).trans h.keyReg⟩ (by omega) (fun i hi => valid i (by omega))
    rw [R _ (by decide)] at pw
    rw [scan_eq (addr' := addr b d) (fun _ => rfl) M] at out
    exact ⟨w,6+k,9+c,by omega,by omega,(z.trans y).trans j,pw,out,
      R.trans rw' (fun _ x => x) (fun _ x => x),fun a => (mw a).trans (M a)⟩

theorem index_lt {i : Nat} {f : Nat → Nat} (h : scan s f key n = some i) : i < n := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [scan] at h
    split at h
    · cases h; omega
    · have := ih h; omega

variable {cache : PrefixCache}

/-- The returned key is the same one as the ideal newest-first lookup,
including when a later attempt has inserted a duplicate. -/
theorem lookup_run {l tree : Nat} (c : PrefixAt s n cache) (hl : l < 3) (hn : (wins l cache.wins).length ≤ REJ_CAP)
    (ht : tree < 2^64) (h : Input s (recordAt l 0) 0x21000
      (cell s (0x740000+8*l)).toNat (W tree)) :
    ∃ t k j, k ≤ 153 ∧ j ≤ 228 ∧ ColdSteps s k j t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved changes s t ∧
      (∀ y, t.getMem y = s.getMem y) ∧
      match cache.wins.lookup (l,tree) with
      | none => t.getReg .x10 = 0#64 ∧ t.getReg .x14 = 0#64
      | some w => ∃ i, i < (wins l cache.wins).length ∧ WinAt s l i tree w ∧
          t.getReg .x10 = W (i+1) ∧ t.getReg .x14 = W (recordAt l i) := by
  have hm := (c.win l hl).2.1
  unfold REJ_CAP at hn
  have count : (cell s (0x740000+8*l)).toNat ≤ (wins l cache.wins).length := by
    rw [hm,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have eq : ∀ i, addr (recordAt l 0) 0x21000 i = recordAt l i := by
    intro i; unfold addr recordAt base; omega
  obtain ⟨t,k,j,hk,hj,z,pt,out,r,m⟩ := loop h (by unfold REJ_CAP; omega)
    (by intro i hi; rw [eq]; unfold recordAt base; omega)
  rw [scan_eq eq (s := s) (fun _ => rfl)] at out
  have ok := c.lookup hl ht
  refine ⟨t,k,j,by omega,by omega,z,pt,r,m,?_⟩
  generalize he : scan s (recordAt l) (W tree) (cell s (0x740000+8*l)).toNat = res at out ok
  generalize cache.wins.lookup (l,tree) = ans at ok ⊢
  cases res with
  | none =>
    cases ans <;> simp only [Found] at ok
    all_goals exact out
  | some i =>
    cases ans with
    | none => contradiction
    | some w =>
      exact ⟨i,lt_of_lt_of_le (index_lt he) count,ok,out.1,by rw [← eq]; exact out.2⟩

theorem bad_run {a count k : Nat} {xs : List Nat} (hk : k < 2^64)
    (ha : a = 0x740100 ∨ a = 0x740200) (len : xs.length ≤ REJ_CAP)
    (num : cell s count = W xs.length) (list : BadList s a xs)
    (h : Input s a 8 (cell s count).toNat (W k)) :
    ∃ t i j, i ≤ 153 ∧ j ≤ 228 ∧ ColdSteps s i j t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved changes s t ∧
      (∀ y, t.getMem y = s.getMem y) ∧ (t.getReg .x10 ≠ 0#64 ↔ xs.contains k = true) := by
  unfold REJ_CAP at len
  rw [num,W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at h
  obtain ⟨t,i,j,hi,hj,z,pt,out,r,m⟩ := loop h (by unfold REJ_CAP; omega)
    (by intro i hi; unfold addr; omega)
  have eq : ∀ i, addr a 8 i = a+8*i := by intro i; unfold addr; omega
  rw [scan_eq eq (s := s) (fun _ => rfl)] at out
  refine ⟨t,i,j,by omega,by omega,z,pt,r,m,?_⟩
  rw [← bad_scan hk _ list]
  cases e : scan s (fun i => a+8*i) (W k) xs.length with
  | none => rw [e] at out; simp [out.1]
  | some u =>
    rw [e] at out
    have := index_lt e
    have ne := mt (ofNat_inj (a := u+1) (b := 0) (by omega) (by decide)).mp (by omega)
    simp only [out.1,Option.isSome_some,iff_true]
    exact ne
end
end ShrincsGolfCandidate.S2769.Machine.Retry.Probe

/-! ### `SG_commit` (898 HtOpenProof `Retry.Commit`) -/

namespace ShrincsGolfCandidate.S2769.Machine.Retry.Commit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open FtsOwn
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.HybridSafe
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

abbrev W := BitVec.ofNat 64
abbrev pc (i : Nat) := W (0x4df0+4*i)
abbrev copyLoop := CODE_SG_commit.take 5
abbrev saveKey := (CODE_SG_commit.drop 5).take 5
abbrev bump := CODE_SG_commit.drop 15
shrincs_block cp0 := symRun {} copyLoop (pc 0) 60
shrincs_block cp1 := symRun {} copyLoop (pc 10) 60
shrincs_block key := symRun {} saveKey (pc 5) 60
shrincs_block endCopy := symRun {} bump (pc 15) 60
abbrev cl := [Reg.x5,.x10,.x11]
variable {s t : MachineState} {a b d n i j l : Nat}

/-- The two code sites share a loop with a PC-relative branch. -/
def Iter (p : Word) : Prop :=
  ∀ (s : MachineState) (a b d : Nat), s.pc = p → s.getReg .x10 = W a →
    s.getReg .x11 = W b → s.getReg .x12 = W d → a%8 = 0 → b%8 = 0 →
    a+8 ≤ d → d ≤ 0xfd0000 → b+8 ≤ 0xfd0000 →
    ∃ t, ColdSteps s 5 5 t ∧ t.pc = (if a+8 = d then p+20#64 else p) ∧
      t.getReg .x10 = W (a+8) ∧ t.getReg .x11 = W (b+8) ∧ cell t b = cell s a ∧
      RegsPreserved cl s t ∧ MemEqOutside [(b,b+8)] s t

theorem iter (hj : j = 0 ∨ j = 10) : Iter (pc j) := by
  intro s a b d hp x10 x11 x12 aa ba h1 h2 h3
  rcases hj with rfl | rfl
  · refine ⟨_,symRun_cold_sound cp0 (CodeAt.sub codeAt_SG_commit 0 5 (by decide)) s hp ?_,?_,?_,?_,?_,
      SymState.regsPreserved rfl _ _,Retry.memOne (by omega) fun y hy => ?_⟩
    all_goals cev [cp0.res,x10,x11,x12,W,bv_ofNat_add,Nat.add_zero,cell,bne_iff_ne,Result.toState_getMem,memEval]
    · exact ⟨sav8 ba h3,sav8 aa (by omega)⟩
    · by_cases e : a+8 = d
      · rw [if_pos e,if_neg (by rw [e]; simp)]
      · rw [if_neg e,if_pos (mt (ofNat_inj (by omega) (by omega)).mp e)]
    · exact if_pos trivial
    · rw [if_neg (hy b le_rfl (by omega))]
  · refine ⟨_,symRun_cold_sound cp1 (CodeAt.sub codeAt_SG_commit 10 5 (by decide)) s hp ?_,?_,?_,?_,?_,
      SymState.regsPreserved rfl _ _,Retry.memOne (by omega) fun y hy => ?_⟩
    all_goals cev [cp1.res,x10,x11,x12,W,bv_ofNat_add,Nat.add_zero,cell,bne_iff_ne,Result.toState_getMem,memEval]
    · exact ⟨sav8 ba h3,sav8 aa (by omega)⟩
    · by_cases e : a+8 = d
      · rw [if_pos e,if_neg (by rw [e]; simp)]
      · rw [if_neg e,if_pos (mt (ofNat_inj (by omega) (by omega)).mp e)]
    · exact if_pos trivial
    · rw [if_neg (hy b le_rfl (by omega))]

def Copied (s t : MachineState) (a b n : Nat) : Prop :=
  ∀ k < n, cell t (b+8*k) = cell s (a+8*k)

theorem loop {p : Word} (step : Iter p) (len : 0 < n)
    (hp : s.pc = p) (x10 : s.getReg .x10 = W a) (x11 : s.getReg .x11 = W b)
    (x12 : s.getReg .x12 = W (a+8*n)) (aa : a%8 = 0) (ba : b%8 = 0)
    (lo : a+8*n ≤ b) (hi : b+8*n ≤ 0xfd0000) :
    ∃ t, ColdSteps s (5*n) (5*n) t ∧ t.pc = p+20#64 ∧
      RegsPreserved cl s t ∧ MemEqOutside [(b,b+8*n)] s t ∧ Copied s t a b n := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt len)
  clear len
  induction n generalizing a b s
  all_goals
    obtain ⟨u,z,pu,u10,u11,get,r,m⟩ := step s a b _ hp x10 x11 x12 aa ba (by omega) (by omega) (by omega)
  case zero =>
    rw [if_pos (by omega)] at pu
    exact ⟨_,z,pu,r,m,fun k hk => by obtain rfl : k = 0 := by omega
                                     exact get⟩
  case succ n ih =>
    rw [if_neg (by omega)] at pu
    obtain ⟨v,y,pv,rv,mv,cp⟩ := ih pu u10 u11
      (by omega) (by omega) (by rw [r _ (by decide),x12]; congr 1; omega) (by omega) (by omega)
    refine ⟨_,(z.trans y).of_eq (by omega) (by omega),pv,r.trans rv (fun _ x => x) (fun _ x => x),
      fun z hz => ?_,fun k hk => ?_⟩
    · simp only [List.forall_mem_singleton] at hz
      rw [mv z (by simp; omega),m z (by simp; omega)]
    · cases k with
      | zero => exact (mem_nat mv (a := b) (by omega) (by simp)).trans get
      | succ k =>
        rw [show b + 8*(k+1) = b+8+8*k by omega,show a + 8*(k+1) = a+8+8*k by omega,
          cp k (by omega)]
        exact mem_nat m (by omega) (by simp; omega)

theorem relocate {N : Nat} (cp : Copied s t a b (8*N)) :
    ∀ (v : VT) (tr : Tr) (i m : Nat), Retry.Tl.dep tr ≤ m → Fit tr v →
      (i+1)*2^m ≤ 2*N → VTAt s (W a) v i → VTAt t (W b) v i := by
  have move : ∀ i, i+1 ≤ 2*N → ∀ j < 4,
      cell t (b+(32*i+8*j)) = cell s (a+(32*i+8*j)) := by
    intro i hi j hj
    rw [show 32*i+8*j = 8*(4*i+j) by omega]
    exact cp _ (by omega)
  have node : ∀ i, i+1 ≤ 2*N → ∀ x, NodeAt s (W a+W (32*i)) x → NodeAt t (W b+W (32*i)) x := by
    intro i hi x h
    simp only [NodeAt,W,bv_ofNat_add,Nat.add_assoc] at h ⊢
    exact ⟨(move i hi 0 (by decide)).trans h.1,(move i hi 1 (by decide)).trans h.2.1,
      (move i hi 2 (by decide)).trans h.2.2⟩
  have small : ∀ i m, (i+1)*2^m ≤ 2*N → i+1 ≤ 2*N :=
    fun i m h => (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos m)).trans h
  intro v
  induction v with
  | low x n mid =>
    intro tr i m _ _ hi h
    have le := small i m hi
    refine ⟨node i le x h.1,?_⟩
    have read := h.2
    simp only [W,bv_ofNat_add] at read ⊢
    exact (move i le 3 (by decide)).trans read
  | up x vl vr mid ihl ihr =>
    intro tr i m hd hf hi h
    cases tr with
    | tip => exact hf.elim
    | join w n tl tr =>
      simp only [Retry.Tl.dep] at hd
      obtain ⟨m,rfl⟩ : ∃ k, m = k+1 := ⟨m-1,by omega⟩
      have le := small i _ hi
      rw [Nat.pow_succ] at hi
      have right : (2*i+1+1)*2^m ≤ 2*N := by
        rw [show (2*i+1+1)*2^m = (i+1)*(2^m*2) by ring]
        exact hi
      exact ⟨node i le x h.1,ihl tl _ m (by omega) hf.2.1
        ((Nat.mul_le_mul_right _ (by omega)).trans right) h.2.1,
        ihr tr _ m (by omega) hf.2.2 right h.2.2⟩

abbrev words (l : Nat) := 8 * 2 ^ htHeight l

theorem pair {q : VT × VT} (hl : l < 3) (cp : Copied s t a b (words l))
    (h : PairAt s (W a) (htShape l) q) : PairAt t (W b) (htShape l) q := by
  obtain ⟨fit,left,right⟩ := h
  have dep := Retry.Tl.dep_ht l (by omega)
  have ht : 0 < htHeight l := by interval_cases l <;> decide
  have eq : 2 * 2 ^ htHeight l = 4 * 2 ^ (htHeight l - 1) := by
    obtain ⟨m,hm⟩ : ∃ m, htHeight l = m+1 := ⟨htHeight l-1,by omega⟩
    rw [hm,Nat.add_sub_cancel,Nat.pow_succ]; ring
  refine ⟨fit,?_,?_⟩
  all_goals
    revert fit dep
    cases htShape l with
    | tip => exact fun h => h.elim
    | join w n tl tr =>
      intro f d
      simp only [Retry.Tl.dep] at d
      first
      | exact relocate cp q.1 tl 2 (htHeight l-1) (by omega) f.1 (by omega) left
      | exact relocate cp q.2 tr 3 (htHeight l-1) (by omega) f.2 (by omega) right

abbrev counter (l : Nat) := 0x740000 + 8*l
abbrev digitEnd (l : Nat) := 0x1260 + 8*htL (l+1)
abbrev heapEnd (l : Nat) := 0x100000 + 8*words l

structure Args (s : MachineState) (l i tree : Nat) : Prop where
  hp : s.pc = pc 0
  x10 : s.getReg .x10 = W 0x100000
  x11 : s.getReg .x11 = W (heap l i)
  x12 : s.getReg .x12 = W (heapEnd l)
  x13 : s.getReg .x13 = W (recordAt l i)
  x14 : s.getReg .x14 = W tree
  x15 : s.getReg .x15 = W (digitEnd l)
  x16 : s.getReg .x16 = W (counter l)
  x17 : s.getReg .x17 = W (i+1)

theorem layout (hl : l < 3) (hi : i ≤ REJ_CAP) :
    0 < words l ∧ words l ≤ 8192 ∧ 0 < htL (l+1) ∧ htL (l+1) ≤ 22 ∧
    0x800000 ≤ heap l i ∧ heap l i % 8 = 0 ∧ heap l i + 8*words l ≤ recordAt l i ∧
    recordAt l i % 8 = 0 ∧ recordAt l i + 8 + 8*htL (l+1) ≤ 0xde0000 ∧
    8*words l = 64 * 2 ^ htHeight l := by
  unfold REJ_CAP at hi
  interval_cases l <;> norm_num [words,htHeight,htL,heap,base,recordAt] <;> omega

variable {tree : Nat} {w : Selected}
section

theorem store_key (hp : s.pc = pc 5) (x13 : s.getReg .x13 = W b)
    (x14 : s.getReg .x14 = W tree) (x15 : s.getReg .x15 = W d)
    (al : b % 8 = 0) (hi : b+8 ≤ 0xfd0000) :
    ∃ t, ColdSteps s 5 5 t ∧ t.pc = pc 10 ∧ t.getReg .x10 = W 0x1260 ∧
      t.getReg .x11 = W (b+8) ∧ t.getReg .x12 = W d ∧ cell t b = W tree ∧
      RegsPreserved [.x10,.x11,.x12] s t ∧ MemEqOutside [(b,b+8)] s t := by
  refine ⟨_,symRun_cold_sound key (CodeAt.sub codeAt_SG_commit 5 5 (by decide)) s hp ?_,rfl,rfl,?_,x15,?_,
    SymState.regsPreserved rfl _ _,Retry.memOne (by omega) fun y hy => ?_⟩
  all_goals cev [key.res,x13,x14,W,bv_ofNat_add,Nat.add_zero,cell,Result.toState_getMem,memEval]
  · exact sav8 al hi
  · exact if_pos trivial
  · rw [if_neg (hy _ le_rfl (by omega))]

theorem publish (hp : s.pc = pc 15) (x16 : s.getReg .x16 = W b)
    (x17 : s.getReg .x17 = W (i+1)) (al : b % 8 = 0) (hi : b+8 ≤ 0xfd0000) :
    ∃ t, ColdSteps s 2 2 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ cell t b = W (i+1) ∧
      RegsPreserved [] s t ∧ MemEqOutside [(b,b+8)] s t := by
  refine ⟨_,symRun_cold_sound endCopy (CodeAt.sub codeAt_SG_commit 15 2 (by decide)) s hp ?_,rfl,?_,
    SymState.regsPreserved rfl _ _,Retry.memOne (by omega) fun y hy => ?_⟩
  all_goals cev [endCopy.res,x16,x17,W,bv_ofNat_add,Nat.add_zero,cell,Result.toState_getMem,memEval]
  · exact sav8 al hi
  · exact if_pos trivial
  · rw [if_neg (hy _ le_rfl (by omega))]

def ranges (l i : Nat) : List (Nat × Nat) :=
  [(counter l,counter l+8),(heap l i,heap l i+8*words l),
   (recordAt l i,recordAt l i+8+8*htL (l+1))]

set_option maxHeartbeats 600000 in
theorem commit_run (hl : l < 3) (hi : i ≤ REJ_CAP) (ht : tree < 2^64)
    (args : Args s l i tree) (q : PairAt s ADDR_HT_HEAP (htShape l) w.pair)
    (wd : WDigs s w.word (htL (l+1))) (ok : WotsOK (l+1) w.word) :
    ∃ t k, k ≤ 41077 ∧ ColdSteps s k k t ∧
      Ret s t callerClob (ranges l i) ∧ WinAt t l i tree w ∧ cell t (counter l) = W (i+1) := by
  obtain ⟨len,sz,dl,ds,low,al,room,ral,high,eq⟩ := layout hl hi
  obtain ⟨u,z,pu,r,m,cp⟩ := loop (iter (Or.inl rfl)) len args.hp args.x10 args.x11 args.x12
    (by decide) al (by omega) (by omega)
  obtain ⟨v,y,pv,v10,v11,v12,keyVal,rv,mv⟩ := store_key pu
    ((r _ (by decide)).trans args.x13) ((r _ (by decide)).trans args.x14)
    ((r _ (by decide)).trans args.x15) ral (by omega)
  obtain ⟨x,g,px,rx,mx,digits⟩ := loop (iter (Or.inr rfl)) dl pv v10 v11 v12
    (by decide) (by omega) (by omega) (by omega)
  have R := (r.trans rv (c := [.x5,.x10,.x11,.x12]) (by decide) (by decide)).trans rx
    (c := [.x5,.x10,.x11,.x12]) (fun _ z => z) (by decide)
  have cn : counter l = 0x740000+8*l := rfl
  obtain ⟨t,j,pt,count,rt,mt⟩ := publish px ((R _ (by decide)).trans args.x16)
    ((R _ (by decide)).trans args.x17) (by omega) (by omega)
  rw [R _ (by decide)] at pt
  have pairU := pair (a := 0x100000) hl cp q
  have rest : MemEqOutside [(counter l,counter l+8),(recordAt l i,recordAt l i+8+8*htL (l+1))] u t :=
    fun a ha => by
      simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at ha
      rw [mt a (by simp; omega),mx a (by simp; omega),mv a (by simp; omega)]
  refine ⟨t,_,by omega,((z.trans y).trans g).trans j,
    ⟨pt,R.trans rt (by decide) (by decide),fun a ha => ?_⟩,
    ⟨ht,?_,Retry.Tl.pair_frame (by omega) (by omega) pairU rest (by simp; omega),ok.1,fun c hc => ?_⟩,count⟩
  · simp only [ranges,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at ha
    rw [rest a (by simp; omega),m a (by simp; omega)]
  · unfold cell
    rw [mem_nat mt (by omega) (by simp; omega),mem_nat mx (by omega) (by simp)]
    exact keyVal
  · refine ⟨Retry.Tl.digs_lt (by omega) ok c,?_⟩
    rw [show recordAt l i + 8*(1+c) = recordAt l i + 8 + 8*c by omega]
    unfold cell
    rw [mem_nat mt (by omega) (by simp; omega)]
    refine (digits c hc).trans ?_
    unfold cell
    rw [mem_nat mv (by omega) (by simp; omega),mem_nat m (by omega) (by simp; omega),
      BitVec.ofNat_add]
    exact wd c hc
end

theorem extent (hl : l < 3) (i : Nat) :
    base i ≤ heap l i ∧ heap l i + 8*words l ≤ base i+0x20000 ∧
    base i+0x20000 ≤ recordAt l i ∧ recordAt l i + 184 ≤ base (i+1) := by
  interval_cases l <;> norm_num [heap,recordAt,words,htHeight,base] <;> omega

theorem earlier {k : Nat} (hl : l < 3) (hk : k < l) (i : Nat) :
    heap k i + 8*words k ≤ heap l i ∧ recordAt k i + 184 ≤ recordAt l i := by
  interval_cases l <;> interval_cases k <;> norm_num [heap,recordAt,words,htHeight]

/-- Different layers may be writing the same record number. Bound each
heap by its full power-of-two extent, even on the shallow layer. -/
theorem apart {k : Nat} (hl : l < 3) (hk : k < 3) (hi : i ≤ REJ_CAP)
    (hj : j ≤ REJ_CAP) (diff : k ≠ l ∨ j < i) :
    ∀ z ∈ ranges l i,
      (z.2 ≤ heap k j ∨ heap k j + 64 * 2 ^ htHeight k ≤ z.1) ∧
      (z.2 ≤ recordAt k j ∨ recordAt k j + 184 ≤ z.1) := by
  have ⟨_,_,_,len,_,_,_,_,_,_⟩ := layout hl hi
  have ⟨_,_,_,_,low,_,_,_,_,eq⟩ := layout hk hj
  rw [← eq]
  have e1 := extent hl i
  have e2 := extent hk j
  have cnt : counter l + 8 ≤ 0x740018 := by unfold counter; omega
  simp only [ranges,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  rcases lt_trichotomy j i with lt | rfl | gt
  · have := separate lt; omega
  · rcases lt_trichotomy k l with lt | rfl | gt
    · have := earlier hl lt j; omega
    · omega
    · have := earlier hk gt j; omega
  · have := separate gt; omega

theorem win_keep {k : Nat} (hl : l < 3) (hk : k < 3) (hi : i ≤ REJ_CAP)
    (hj : j ≤ REJ_CAP) (diff : k ≠ l ∨ j < i) (h : WinAt s k j tree w)
    (m : MemEqOutside (ranges l i) s t) : WinAt t k j tree w := by
  obtain ⟨_,_,_,len,_,_,_,_,hi',_⟩ := layout hk hj
  have bound : heap k j + 64 * 2 ^ htHeight k < 2 ^ 63 := by
    have := layout hk hj
    omega
  have dis := apart hl hk hi hj diff
  refine ⟨h.bound, (mem_nat m (by omega) fun z hz => by have := (dis z hz).2; omega).trans h.key,
    Retry.Tl.pair_frame (by omega) bound h.pair m (fun z hz => (dis z hz).1),h.size,
    fun c hc => ⟨(h.digit c hc).1,?_⟩⟩
  exact (mem_nat m (by omega) fun z hz => by have := (dis z hz).2; omega).trans (h.digit c hc).2

theorem list_keep {k : Nat} (hl : l < 3) (hk : k < 3) (hi : i ≤ REJ_CAP)
    (m : MemEqOutside (ranges l i) s t) : ∀ xs, xs.length ≤ REJ_CAP+1 →
    (k ≠ l ∨ xs.length ≤ i) → WinList s k xs → WinList t k xs
  | [],_,_,_ => trivial
  | (key,w)::xs,le,dis,h => by
    rw [List.length_cons] at le dis
    exact ⟨win_keep hl hk hi (by omega) (by omega) h.1 m,
      list_keep hl hk hi m xs (by omega) (by omega) h.2⟩

theorem bad_keep {a : Nat} (ha : a = 0x740100 ∨ a = 0x740200)
    (km : ∀ j, 0x740018 ≤ j → j < 0x740300 → cell t j = cell s j) :
    ∀ xs, xs.length ≤ REJ_CAP+1 → BadList s a xs → BadList t a xs
  | [],_,_ => trivial
  | x::xs,le,h => by
    rw [List.length_cons] at le
    unfold REJ_CAP at le
    exact ⟨h.1,(km _ (by omega) (by omega)).trans h.2.1,
      bad_keep ha km xs (by unfold REJ_CAP; omega) h.2.2⟩

theorem update {c : PrefixCache} (hl : l < 3)
    (h : PrefixAt s n c) (idx : i = (wins l c.wins).length) (space : i < n)
    (win : WinAt t l i tree w) (cnt : cell t (counter l) = W (i+1))
    (m : MemEqOutside (ranges l i) s t) :
    PrefixAt t n {c with wins := ((l,tree),w) :: c.wins} := by
  have count := h.count
  have hi : i ≤ REJ_CAP := by omega
  obtain ⟨_,_,_,_,low,_,room,_⟩ := layout hl hi
  have cntAddr : counter l = 0x740000 + 8*l := rfl
  have keep : ∀ j, j < counter l ∨ counter l+8 ≤ j → j < 0x740300 → cell t j = cell s j :=
    fun j a b => mem_nat m (by omega) (by simp [ranges]; omega)
  have km : ∀ j, 0x740018 ≤ j → j < 0x740300 → cell t j = cell s j :=
    fun j a b => keep _ (by omega) b
  refine ⟨count,fun j hj => ?_,fun j hj => ?_,
    ⟨h.b1.1,(km _ (by decide) (by decide)).trans h.b1.2.1,
      bad_keep (.inl rfl) km c.bad1 (h.b1.1.trans count) h.b1.2.2⟩,
    ⟨h.b0.1,(km _ (by decide) (by decide)).trans h.b0.2.1,
      bad_keep (.inr rfl) km c.bad0 (h.b0.1.trans count) h.b0.2.2⟩,fun k hk => ?_⟩
  · rw [bit,keep _ (by omega) (by omega)]; exact h.b3 _ hj
  · rw [bit,keep _ (by omega) (by omega)]; exact h.b2 _ hj
  · obtain ⟨len,sz,ls⟩ := h.win k hk
    simp only [wins]
    by_cases e : k = l
    · subst k
      rw [if_pos rfl,List.length_cons,← idx]
      exact ⟨space,cnt,by rw [WinList,← idx]; exact ⟨win,list_keep hl hl hi m _ (by omega) (by omega) ls⟩⟩
    · rw [if_neg e]
      exact ⟨len,(keep _ (by omega) (by omega)).trans sz,
        list_keep hl hk hi m _ (by omega) (.inl e) ls⟩

/-- The suffix of the descent has not yet been visited on this attempt.
Higher layers may already have published their new record. -/
structure Stage (s : MachineState) (n level : Nat) (c : PrefixCache) : Prop where
  bound : n ≤ REJ_CAP
  saved : PrefixAt s (n+1) c
  rest : ∀ l < level, (wins l c.wins).length ≤ n
  one : c.bad1.length ≤ n
  zero : c.bad0.length ≤ n

variable {c : PrefixCache}
theorem beginStage (hn : n ≤ REJ_CAP) (h : PrefixAt s n c) : Stage s n 3 c := by
  refine ⟨hn,⟨by omega,h.b3,h.b2,⟨Nat.le.step h.b1.1,h.b1.2⟩,
    ⟨Nat.le.step h.b0.1,h.b0.2⟩,fun k hk =>
      ⟨Nat.le.step (h.win k hk).1,(h.win k hk).2⟩⟩,fun k hk => (h.win k hk).1,h.b1.1,h.b0.1⟩

theorem Stage.hit (h : Stage s n (l+1) c) : Stage s n l c :=
  ⟨h.bound,h.saved,fun k hk => h.rest k (by omega),h.one,h.zero⟩

theorem record (hl : l < 3) (ht : tree < 2^64) (h : Stage s n (l+1) c)
    (idx : i = (wins l c.wins).length)
    (args : Args s l i tree) (q : PairAt s ADDR_HT_HEAP (htShape l) w.pair)
    (wd : WDigs s w.word (htL (l+1))) (ok : WotsOK (l+1) w.word) :
    ∃ t k, k ≤ 41077 ∧ ColdSteps s k k t ∧
      Ret s t callerClob (ranges l i) ∧ WinAt t l i tree w ∧
      Stage t n l {c with wins := ((l,tree),w) :: c.wins} := by
  have space : i ≤ n := by rw [idx]; exact h.rest _ (Nat.lt_succ_self l)
  obtain ⟨t,k,hk,z,r,w',cnt⟩ := commit_run hl (space.trans h.bound) ht args q wd ok
  refine ⟨t,k,hk,z,r,w',h.bound,update hl h.saved idx (by omega) w' cnt r.2.2,?_,h.one,h.zero⟩
  intro j hj
  simp only [wins,if_neg (Nat.ne_of_lt hj)]
  exact h.rest j (by omega)

/-- Search, staging, F, and the per-attempt descriptors leave all these
parts of the cache untouched. -/
def Disjoint (z : Nat × Nat) : Prop :=
  (z.2 ≤ 0x60000 ∨ 0x70000 ≤ z.1) ∧ (z.2 ≤ 0x740000 ∨ 0x740300 ≤ z.1) ∧
  (z.2 ≤ 0x800000 ∨ 0xde0000 ≤ z.1)

variable {rs : List (Nat × Nat)}
theorem keepWin (hl : l < 3) (hi : i ≤ REJ_CAP) (m : MemEqOutside rs s t)
    (dis : ∀ z ∈ rs, z.2 ≤ 0x800000 ∨ 0xde0000 ≤ z.1) (h : WinAt s l i tree w) : WinAt t l i tree w := by
  obtain ⟨_,_,_,len,low,_,room,_,high,eq⟩ := layout hl hi
  refine ⟨h.bound, (mem_nat m (by omega) fun z hz => by have := dis z hz; omega).trans h.key,
    Retry.Tl.pair_frame (by omega) (by omega) h.pair m (fun z hz => by have := dis z hz; omega),
    h.size,fun c hc => ⟨(h.digit c hc).1,?_⟩⟩
  exact (mem_nat m (by omega) fun z hz => by have := dis z hz; omega).trans (h.digit c hc).2

theorem keepList (hl : l < 3) (m : MemEqOutside rs s t)
    (dis : ∀ z ∈ rs, z.2 ≤ 0x800000 ∨ 0xde0000 ≤ z.1) :
    ∀ xs, xs.length ≤ REJ_CAP+1 → WinList s l xs → WinList t l xs
  | [],_,_ => trivial
  | (key,w)::xs,le,h => by
    rw [List.length_cons] at le
    exact ⟨keepWin hl (by omega) m dis h.1,keepList hl m dis xs (by omega) h.2⟩

theorem frame (h : PrefixAt s n c) (m : MemEqOutside rs s t)
    (dis : ∀ z ∈ rs, Disjoint z) : PrefixAt t n c := by
  have ban : ∀ j, 0x60000 ≤ j → j < 0x70000 → cell t j = cell s j :=
    fun j a b => mem_nat m (by omega) fun z hz => by have := (dis z hz).1; omega
  have keep : ∀ j, 0x740000 ≤ j → j < 0x740300 → cell t j = cell s j :=
    fun j a b => mem_nat m (by omega) fun z hz => by have := (dis z hz).2.1; omega
  have km : ∀ j, 0x740018 ≤ j → j < 0x740300 → cell t j = cell s j :=
    fun j a b => keep _ (by omega) b
  refine ⟨h.count,fun j hj => ?_,fun j hj => ?_,
    ⟨h.b1.1,(km _ (by decide) (by decide)).trans h.b1.2.1,
      bad_keep (.inl rfl) km _ (h.b1.1.trans h.count) h.b1.2.2⟩,
    ⟨h.b0.1,(km _ (by decide) (by decide)).trans h.b0.2.1,
      bad_keep (.inr rfl) km _ (h.b0.1.trans h.count) h.b0.2.2⟩,fun k hk =>
      ⟨(h.win k hk).1,(keep _ (by omega) (by omega)).trans (h.win k hk).2.1,
        keepList hk m (fun z hz => (dis z hz).2.2) _ ((h.win k hk).1.trans h.count) (h.win k hk).2.2⟩⟩
  · rw [bit,ban _ (by omega) (by omega)]; exact h.b3 _ hj
  · rw [bit,ban _ (by omega) (by omega)]; exact h.b2 _ hj

theorem Stage.frame (h : Stage s n l c) (m : MemEqOutside rs s t)
    (dis : ∀ z ∈ rs, Disjoint z) : Stage t n l c :=
  ⟨h.bound,Commit.frame h.saved m dis,h.rest,h.one,h.zero⟩
end ShrincsGolfCandidate.S2769.Machine.Retry.Commit

namespace ShrincsGolfCandidate.S2769.Machine.Retry.Commit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.HybridSafe
set_option maxRecDepth 16000

/-- A hit skips the trace, record scan and publication loops. -/
theorem firstJump : CodeAt signImage (Retry.Tl.hitPC + 52#64) [0x0f80006f#32] := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  change [0x0f80006f#32] <+: signImage.code.drop 3890
  exact ⟨signImage.code.drop 3891, rfl⟩

shrincs_block skipTrace := symRun {} [0x0f80006f#32] (Retry.Tl.hitPC + 52#64) 2
shrincs_block skipScan := symRun {} [0x02c0006f#32] SG_PC_hit_jump 2
shrincs_block skipSave := symRun {} [0x0480006f#32] SG_PC_scan_jump 2

theorem hit_next {s : MachineState} {n l : Nat} {c : PrefixCache}
    (hp : s.pc = Retry.Tl.hitPC + 52#64) (h : Stage s n (l+1) c) :
    ∃ t, ColdSteps s 3 3 t ∧ t.pc = 0x4e34#64 ∧
      RegsPreserved [] s t ∧ (∀ y, t.getMem y = s.getMem y) ∧ Stage t n l c := by
  have a := symRun_cold_sound skipTrace firstJump s hp trivial
  have b := symRun_cold_sound skipScan codeAt_SG_hit_jump (skipTrace.res.toState s) rfl trivial
  have d := symRun_cold_sound skipSave codeAt_SG_scan_jump (skipScan.res.toState (skipTrace.res.toState s)) rfl trivial
  refine ⟨_,(a.trans b).trans d,rfl,?_,fun _ => rfl,h.hit.frame (rs := []) (fun _ _ => rfl) (by simp)⟩
  intro r _
  cases r <;> rfl
end ShrincsGolfCandidate.S2769.Machine.Retry.Commit



/-! ### Hybrid replacements of 898's `sdone` / `srun` / `cost_st` (HtSignSearch)

898 composes straight-line `Steps signImage s k cyc t` with `SimRun signImage` runs and charges `cost_st k cyc`.
Ours composes `ColdSteps` with `HybRun` (a `GuestRun s p K B P` is `HybRun s p K (P ∧ Cost c K B)`); `k` guest steps
cost at most `29 k` host steps and `30 k` host cycles (`HybRun.of_cold_steps_val`, `HybRun.steps_then`). `CS c k` is that
cost; `cost_hst` turns it into `Cost c (30 k) 0`. -/

namespace ShrincsGolfCandidate.S2769.Machine.Retry.H
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.HybridSafe

/-- Host cost of `k` cold guest steps. -/
def CS (c : ExecCost) (k : Nat) : Prop := c.steps ≤ 29 * k ∧ c.cycles ≤ 30 * k ∧ c.blocks = 0 ∧ c.calls = 0

theorem cost_hst {c : ExecCost} {k : Nat} (h : CS c k) : Cost c (30 * k) 0 :=
  ⟨by have := h.2.1; omega, by rw [h.2.2.1]⟩

theorem CS.mono {c : ExecCost} {k k' : Nat} (h : CS c k) (hk : k ≤ k') : CS c k' :=
  ⟨by have := h.1; omega, by have := h.2.1; omega, h.2.2.1, h.2.2.2⟩

theorem CS.zero : CS ⟨0, 0, 0, 0⟩ 0 := ⟨le_rfl, le_rfl, rfl, rfl⟩

/-- A `GuestRun` is a `HybRun` whose post carries `Cost c K B`. -/
theorem of_guest {α : Type} {s : MachineState} {p : OracleComp HashSpec α} {K B : Nat} {P : MachineState → α → Prop}
    (h : Open3.GuestRun s p K B P) : HybRun s p K (fun t a c => P t a ∧ Cost c K B) := h

/-- Straight-line cold steps that end the computation (898 `sdone`). -/
theorem hdone {s t : MachineState} {k cyc m : Nat} {α : Type} {v : α} {Q : MachineState → α → ExecCost → Prop}
    (hs : ColdSteps s k cyc t) (hq : ∀ c, CS c k → Q t v c) (hm : 29 * k ≤ m) : HybRun s (pure v) m Q :=
  (HybRun.of_cold_steps_val hs v).conseq hm fun _ _ c ⟨h1, h2, h3, h4, h5, h6⟩ _ => by
    subst h1 h2; exact hq c ⟨h3, h4, h5, h6⟩

/-- Straight-line cold steps, then a run (898 `srun`). -/
theorem hrun {s t : MachineState} {k cyc m m' : Nat} {α : Type} {ideal : OracleComp HashSpec α}
    {Q : MachineState → α → ExecCost → Prop} (hs : ColdSteps s k cyc t)
    (hr : HybRun t ideal m (fun u a c => ∀ c0, CS c0 k → Q u a (c0.add c))) (hm : 29 * k + m ≤ m') :
    HybRun s ideal m' Q :=
  (HybRun.steps_then hs hr).conseq hm fun _ _ _ ⟨c0, _, h1, h2, h3, h4, hp, _, hc⟩ _ => hc ▸ hp c0 ⟨h1, h2, h3, h4⟩

theorem add_zero' (c : ExecCost) : c.add ⟨0, 0, 0, 0⟩ = c := by
  cases c; simp only [ExecCost.add, Nat.add_zero]

/-- `PkSteps` (cold steps plus PACK's stub slot 2801) that end the computation. -/
theorem pkdone {s t : MachineState} {k cyc m : Nat} {α : Type} {v : α} {Q : MachineState → α → ExecCost → Prop}
    (hs : PkStub.PkSteps s k cyc t) (hq : ∀ c, CS c k → Q t v c) (hm : 29 * k ≤ m) : HybRun s (pure v) m Q :=
  (PkStub.HybRun.pk_steps_then hs (HybRun.ret v)).conseq (by omega)
    fun _ _ _ ⟨c0, _, h1, h2, h3, h4, ⟨e1, e2, e3⟩, _, hc⟩ _ => by
      subst e1 e2 e3 hc; rw [add_zero']; exact hq c0 ⟨h1, h2, h3, h4⟩

/-- 898 `SimRun.inv` for `HybRun`. -/
theorem inv {α : Type} {s : MachineState} {p : OracleComp HashSpec α} {m : Nat} {P : MachineState → α → ExecCost → Prop}
    {I : α → Prop} (h : HybRun s p m P) (hi : PathInv I p) : HybRun s p m (fun t a c => P t a c ∧ I a) := fun hh hm =>
  ((h hh hm).inv hi).conseq le_rfl fun _ _ _ ⟨⟨g', hm', hp⟩, hia⟩ _ => ⟨g', hm', hp, hia⟩

/-- 898 `cost_pre` for a cold prefix. -/
theorem cost_pre {c c0 : ExecCost} {K B k : Nat} (h0 : CS c0 k) (h : Cost c K B) : Cost (c0.add c) (30 * k + K) B := by
  obtain ⟨_, h2, h3, _⟩ := h0
  obtain ⟨a, b⟩ := h
  refine ⟨?_, ?_⟩ <;> simp only [ExecCost.add, h3, Nat.zero_add, Nat.mul_add] at * <;> omega

end ShrincsGolfCandidate.S2769.Machine.Retry.H
