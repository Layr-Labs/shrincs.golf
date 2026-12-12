import ShrincsGolfCandidate.Match.Machine.HtSignCache
import ShrincsGolfCandidate.Match.Machine.HtSignPath
import ShrincsGolfCandidate.Match.Machine.TreeLeafOpen
import ShrincsGolfCandidate.Match.Machine.TreeLeafFieldRun
import ShrincsGolfCandidate.Match.Machine.TreeLeafPos

/-!
# `ht_sign` building blocks (`Env`, `PathAt`, `prep`, `strip_ub`, `again_copy`, `extract_mids`, `reopen_layer`)

Provides all reusable specs for the top-down `CODE_ht_sign` proof:
* `Env` / `Free` / `PathAt` / `path_of_pair`: environment invariant and H0-LN Merkle path extraction from `PairAt`.
* `HsLocals` / `hs_prep_run`: prologue + `prep_loop` (`hsP 0 .. hsP 39`).
* `stripUb3/2/1/0`: `divmod_128_64` + carry rem store + `CODE_hs_ub`.
* `againCopy3/2/1/0`: `CODE_hs_again+11` (`hQuery (wireHWots ...)`) + `cp_ds` copy to `ADDR_DS3/2/1/0`.
* `extMids2/1/0`: `extractMids` from `SavedAt` to chain slots (`slotA (1 + htChainOff L)`).
* `reopen3/2/1`: `ld_ds` + `CODE_coefs` + `CODE_SG_ht_leaf_open`.
-/

namespace ShrincsGolfCandidate.S2769.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.TreeT
open ShrincsGolfCandidate.S2769.Machine.SgLeaf

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Environment, digits, and frame lemmas -/

/-- A range that leaves all read-only/input structures of `ht_sign` untouched (seed, rodata, ms tables, digest, DP tables, T3 heap). -/
def Free (r : Nat × Nat) : Prop :=
  0x20 ≤ r.1 ∧ r.2 ≤ RO_R0 ∧ (r.2 ≤ 0x10e0 ∨ 0x1120 ≤ r.1) ∧ (r.2 ≤ 0x1400 ∨ 0x1578 ≤ r.1) ∧ (r.2 ≤ 0x10000 ∨ 0x58000 ≤ r.1)

/-- The read-only inputs of `ht_sign`. -/
structure Env (s : MachineState) (seed : BitVec 128) (t3 : Scheme.Top) (gd : GoodDigest) : Prop where
  ro : RodataAt s
  ms : MsTabs s
  gd : DigestInMem s gd
  seed : SkSeedInMem s seed
  top : TopTreeAt s t3
  dp : ∀ l < 4, DpInMem s (dpA l) (htW l) (htV l)

/-- WOTS digits stored as `n` 64-bit words at `base`. -/
def DsAt (s : MachineState) (base : Nat) (ds : List Nat) (n : Nat) : Prop :=
  ∀ c < n, s.getMem (BitVec.ofNat 64 (base + 8 * c)) = BitVec.ofNat 64 (ds.getD c 0)

theorem DsAt.frame {rs : List (Nat × Nat)} {s t : MachineState} {base n : Nat} {ds : List Nat}
    (hm : MemEqOutside rs s t) (h : DsAt s base ds n) (hhi : base + 8 * n < 2 ^ 64)
    (hr : ∀ rng ∈ rs, rng.2 ≤ base ∨ base + 8 * n ≤ rng.1) : DsAt t base ds n := fun c hc =>
  (fr hm (by omega) fun r hrm => by have := hr r hrm; omega).trans (h c hc)

theorem SavedAt.frame {rs : List (Nat × Nat)} {s t : MachineState} {buf l : Nat} {sv : List (List Node)}
    (hl : l < 4) (hm : MemEqOutside rs s t) (h : SavedAt s (BitVec.ofNat 64 buf) l sv)
    (hhi : buf + 32 * htL l * htW l < 2 ^ 64)
    (hr : ∀ rng ∈ rs, rng.2 ≤ buf ∨ buf + 32 * htL l * htW l ≤ rng.1) : SavedAt t (BitVec.ofNat 64 buf) l sv := by
  intro c hc st hst
  have h1 : htW l * c + st < htL l * htW l := by
    have : htW l * c + htW l ≤ htW l * htL l := by simpa [Nat.mul_add] using Nat.mul_le_mul_left (htW l) (show c + 1 ≤ htL l by omega)
    rw [Nat.mul_comm (htW l) (htL l)] at this; omega
  have hbound : 32 * (htW l * c + st) + 24 ≤ 32 * htL l * htW l := by
    have : 32 * (htW l * c + st + 1) ≤ 32 * (htL l * htW l) := Nat.mul_le_mul_left 32 (by omega)
    rw [Nat.mul_assoc] at hhi ⊢; omega
  have h2 := h c hc st hst
  rw [← BitVec.ofNat_add] at h2 ⊢
  exact node_frame hm h2 (by omega) fun r hrm => by have := hr r hrm; omega

theorem w2_frame {rs : List (Nat × Nat)} {s t : MachineState} {a : Nat} {x : Nat}
    (ha : a + 16 < 2 ^ 64) (hm : MemEqOutside rs s t) (h : W2At s (BitVec.ofNat 64 a) x)
    (hr : ∀ rng ∈ rs, rng.2 ≤ a ∨ a + 16 ≤ rng.1) : W2At t (BitVec.ofNat 64 a) x := by
  obtain ⟨h0, h1⟩ := h
  refine ⟨(fr hm (by omega) fun r hrm => by have := hr r hrm; omega).trans h0, ?_⟩
  rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add] at h1 ⊢
  exact (fr hm (by omega) fun r hrm => by have := hr r hrm; omega).trans h1

/-! ### Chosen trees and H0-LN Merkle paths -/

def dep : Tr → Nat
  | .tip _ => 0
  | .join _ _ a b => max (dep a) (dep b) + 1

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
        rw [hk, Nat.add_sub_cancel, Nat.pow_succ]; ring
      first
        | exact vt_frame hH hm hr p.1 x 2 (htHeight l - 1) (by omega) hf.1 (by omega) h1
        | exact vt_frame hH hm hr p.2 y 3 (htHeight l - 1) (by omega) hf.2 (by omega) h2

theorem dp_frame {rs : List (Nat × Nat)} {s t : MachineState} {l : Nat} (hl : l < 4) (h : DpInMem s (dpA l) (htW l) (htV l))
    (hm : MemEqOutside rs s t) (hr : ∀ rng ∈ rs, rng.2 ≤ 0x10000 ∨ 0x40000 ≤ rng.1) : DpInMem t (dpA l) (htW l) (htV l) := by
  have hbd : 0x10000 ≤ dpA l ∧ dpA l + 8192 * 11 + 512 + 8 * htV l < 0x40000 := by interval_cases l <;> decide
  intro k hk x hx
  exact (fr hm (by omega) fun r hrm => by have := hr r hrm; omega).trans (h k hk x hx)

theorem Env.frame {s t : MachineState} {seed : BitVec 128} {t3 : Scheme.Top} {gd : GoodDigest} {rs : List (Nat × Nat)} (h : Env s seed t3 gd)
    (hm : MemEqOutside rs s t) (hr : ∀ rng ∈ rs, Free rng) : Env t seed t3 gd := by
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hS : RO_R0 = 0xffe4f0 := rfl
  have hMS : RO_MS = 0xffe7f0 := rfl
  have hR_lt : RODATA_LO + 8 * roWords.length < 2 ^ 64 := by decide
  have k1 : ∀ n : Nat, 0x10e0 ≤ n → n < 0x1120 → t.getMem (BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 n) := fun n h1 h2 =>
    fr hm (by omega) fun r hrm => by have := (hr r hrm).2.2.1; omega
  have k2 : ∀ n : Nat, 0x1400 ≤ n → n < 0x1578 → t.getMem (BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 n) := fun n h1 h2 =>
    fr hm (by omega) fun r hrm => by have := (hr r hrm).2.2.2.1; omega
  have e : ∀ (b a : Nat), (BitVec.ofNat 64 b : Word) + BitVec.ofNat 64 a = BitVec.ofNat 64 (b + a) := fun _ _ => (BitVec.ofNat_add ..).symm
  have hp : ∀ r ∈ rs, r.2 ≤ 0x40000 ∨ 0x40000 + 64 * 2 ^ htHeight 3 ≤ r.1 := fun r hrm => by
    have := (hr r hrm).2.2.2.2; change _ ∨ 0x40000 + 64 * 512 ≤ _; omega
  refine ⟨fun i hi => (fr hm (by omega) fun r hrm => ?_).trans (h.ro i hi), fun k hk i hi => ?_, ?_, ⟨?_, ?_⟩, ⟨?_⟩, fun l hl => dp_frame hl (h.dp l hl) hm fun r hrm => ?_⟩
  · have := (hr r hrm).2.1; omega
  · have hms_lt : RO_MS + msByteOff k + 8 * msWordsLen k < 2 ^ 64 := by interval_cases k <;> decide
    rw [← h.ms k hk i hi, e]
    exact fr hm (by omega) fun r hrm => by have := (hr r hrm).2.1; omega
  · refine ⟨(k1 0x10e0 (by decide) (by decide)).trans h.gd.pos, fun l hl => ?_, (k1 0x1110 (by decide) (by decide)).trans h.gd.own0, (k1 0x1118 (by decide) (by decide)).trans h.gd.uLog,
      fun r hr => ?_, fun r hr => ?_, fun r => ?_⟩
    · rw [← h.gd.leaf l hl, ADDR_POS, e]; exact k1 _ (by omega) (by omega)
    · rw [← h.gd.leaves r hr, ADDR_LEAVES, e]; exact k2 _ (by omega) (by omega)
    · rw [← h.gd.owners r hr, ADDR_OWNERS, e]; exact k2 _ (by omega) (by omega)
    · have := r.isLt; rw [← h.gd.words r, ADDR_BGS_RK, e]; exact k2 _ (by omega) (by omega)
  · exact (fr (a := 0x10) hm (by decide) fun r hrm => by have := (hr r hrm).1; omega).trans h.seed.1
  · exact (fr (a := 0x18) hm (by decide) fun r hrm => by have := (hr r hrm).1; omega).trans h.seed.2
  · exact pair_frame (H := 0x40000) (by decide) (by decide) h.top.pair hm hp
  · have := (hr r hrm).2.2.2.2; omega

theorem Env.upAt {s : MachineState} {seed : BitVec 128} {t3 : Scheme.Top} {gd : GoodDigest}
    (h : Env s seed t3 gd) {l : Nat} (hl : l < 3) (hsp : (s.getReg .x2).toNat ≤ RO_R0) :
    UpAt s l (BitVec.ofNat 64 (RODATA_LO + 128 * (l + 1))) := by
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hS : RO_R0 = 0xffe4f0 := rfl
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  refine ⟨h.ro.meta (by omega), ?_, ?_, ?_, h.dp (l + 1) (by omega)⟩
  · rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  · rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  · rw [bv_ofNat_toNat_of_lt (by omega)]; omega

theorem Env.up0At {s : MachineState} {seed : BitVec 128} {t3 : Scheme.Top} {gd : GoodDigest}
    (h : Env s seed t3 gd) (hsp : (s.getReg .x2).toNat ≤ RO_R0) :
    Up0At s (BitVec.ofNat 64 RODATA_LO) := by
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hS : RO_R0 = 0xffe4f0 := rfl
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  refine ⟨by simpa using h.ro.meta (l := 0) (by decide), ?_, ?_, ?_, h.dp 0 (by decide)⟩
  · rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  · rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  · rw [bv_ofNat_toNat_of_lt (by omega)]; omega

abbrev lfN (l lf : Nat) : Nat := 2 ^ (htHeight l - shallow l lf) + leafIdx l lf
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

def walk : Nat → List Bool → Nat
  | i, [] => i
  | i, b :: bs => walk (2 * i + b.toNat) bs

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

/-- H0-LN route properties: every leaf is a nonce node at heap index `lfN l lf`. -/
theorem route_ok : ∀ l < 4, ∀ lf < htN l,
    Ends (htShape l) (leafRoute l lf) = true ∧ walk 1 (leafRoute l lf) = lfN l lf ∧
    (leafRoute l lf).length = pathLen l lf ∧ lfN l lf < 2048 ∧ lfN l lf / 2 ^ pathLen l lf = 1 ∧ 1 ≤ pathLen l lf := by
  decide +kernel

/-- Extract `auth0`, upper siblings (`o.1.drop 1`), and nonce from `PairAt` for `pathHT_run`. -/
theorem path_of_pair {s : MachineState} {H l lf : Nat} {p : VT × VT} (hl : l < 4) (hlf : lf < htN l)
    (hp : PairAt s (BitVec.ofNat 64 H) (htShape l) p) :
    let o := authPath l lf p
    o.1.length = pathLen l lf ∧
    (∀ x ∈ o.1, InMerkle x) ∧
    InMerkle (o.1.getD 0 0) ∧
    (∀ x ∈ o.1.drop 1, InMerkle x) ∧
    (o.1.drop 1).length = pathLen l lf - 1 ∧
    NodeAt s (BitVec.ofNat 64 (H + 32 * (lfN l lf ^^^ 1))) (o.1.getD 0 0) ∧
    (∀ i < pathLen l lf - 1, NodeAt s (BitVec.ofNat 64 (H + 32 * ((lfN l lf / 2) / 2 ^ i ^^^ 1))) ((o.1.drop 1).getD i 0)) ∧
    s.getMem (BitVec.ofNat 64 (H + 32 * lfN l lf + 24)) = BitVec.ofNat 64 o.2 := by
  obtain ⟨hE, hW, hL, _, _, hP1⟩ := route_ok l hl lf hlf
  have hne : leafRoute l lf ≠ [] := fun h => by rw [h] at hL; simp at hL; omega
  have hpa := open_at hp hE hne
  rw [hW, hL] at hpa
  dsimp only [authPath]
  refine ⟨hpa.len, hpa.mer, ?_, fun x hx => hpa.mer x (List.mem_of_mem_drop hx), by simp [hpa.len], ?_, fun i hi => ?_, ?_⟩
  · rw [List.getD_eq_getElem _ _ (by rw [hpa.len]; omega)]; exact hpa.mer _ (List.getElem_mem _)
  · have := hpa.sib 0 (by omega)
    rw [pow_zero, Nat.div_one, bv_ofNat_add] at this; exact this
  · have := hpa.sib (i + 1) (by omega)
    rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, bv_ofNat_add] at this
    simpa [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_comm 1 i] using this
  · have := hpa.non; rw [bv_ofNat_add, ← Nat.add_assoc] at this; exact this

theorem node_val {nd : Node} (h : InMerkle nd) : (nodeLo0 nd).toNat + (nodeLo1 nd).toNat * 2 ^ 64 = nd.toNat := by
  have h0 : nodeHiBit nd = 0 := merkle_hiBit_zero h
  have hlt : nd.toNat < 2 ^ 128 := by
    have his := nd.isLt
    unfold nodeHiBit at h0
    have hf : nd.getLsbD 128 = false := by revert h0; cases nd.getLsbD 128 <;> decide
    rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow] at hf
    have : nd.toNat / 2 ^ 128 % 2 = 0 := by
      have : (nd.toNat / 2 ^ 128 &&& 1) = 0 := by revert hf; cases (nd.toNat / 2 ^ 128 &&& 1 == 1) <;> simp
      rwa [Nat.and_one_is_mod] at this
    omega
  unfold nodeLo0 nodeLo1
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.div_one]
  have h1 : nd.toNat / 2 ^ 64 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt h1]; omega

/-! ### `CODE_ht_sign` stack frame & `prep_loop` (`hsP 0 .. hsP 39`) -/

/-- The precomputed per-layer locals stored on the 256-byte frame of `ht_sign`. -/
structure HsLocals (F : Nat) (s : MachineState) (p : HTPos) : Prop where
  r2 : s.getReg .x2 = BitVec.ofNat 64 F
  r3 : s.getReg .x3 = 0x1000#64
  r4 : s.getReg .x4 = 0x1000000#64
  slotBase : ∀ l < 4, s.getMem (BitVec.ofNat 64 (F + 120 + 8 * l)) = BitVec.ofNat 64 (mnodeA (laySlot p l))
  tree : ∀ l < 4, s.getMem (BitVec.ofNat 64 (F + 152 + 8 * l)) = BitVec.ofNat 64 (htTree l p.nat)
  heapIdx : ∀ l < 4, s.getMem (BitVec.ofNat 64 (F + 184 + 8 * l)) = BitVec.ofNat 64 (lfN l (p.leafAt l))
  lf : ∀ l < 4, s.getMem (BitVec.ofNat 64 (F + 216 + 8 * l)) = BitVec.ofNat 64 (p.leafAt l)

theorem HsLocals.frame {rs : List (Nat × Nat)} {F : Nat} {s t : MachineState} {p : HTPos}
    (h : HsLocals F s p) (hFhi : F + 256 ≤ 2 ^ 24)
    (hr2 : t.getReg .x2 = s.getReg .x2) (hr3 : t.getReg .x3 = s.getReg .x3) (hr4 : t.getReg .x4 = s.getReg .x4)
    (hm : MemEqOutside rs s t) (hr : ∀ rng ∈ rs, rng.2 ≤ F + 120 ∨ F + 248 ≤ rng.1) :
    HsLocals F t p :=
  ⟨hr2.trans h.r2, hr3.trans h.r3, hr4.trans h.r4,
   fun l hl => (fr hm (by omega) fun r hrm => by have := hr r hrm; omega).trans (h.slotBase l hl),
   fun l hl => (fr hm (by omega) fun r hrm => by have := hr r hrm; omega).trans (h.tree l hl),
   fun l hl => (fr hm (by omega) fun r hrm => by have := hr r hrm; omega).trans (h.heapIdx l hl),
   fun l hl => (fr hm (by omega) fun r hrm => by have := hr r hrm; omega).trans (h.lf l hl)⟩

shrincs_block hsPInit := symRun {} (hsC 2 6) (hsP 2) 60
shrincs_block hsPPre  := symRun {} (hsC 8 13) (hsP 8) 60
shrincs_block hsPPost := symRun {} (hsC 22 17) (hsP 22) 60

private theorem htTree_shr (p : HTPos) {l : Nat} (hl : l < 4) :
    BitVec.ofNat 64 p.nat >>> ((htHeight l + htBitOffset l) % 64) = BitVec.ofNat 64 (htTree l p.nat) := by
  have hlt : htHeight l + htBitOffset l < 64 := by interval_cases l <;> decide
  have hnat : p.nat < 2 ^ 64 := by
    have := p.lf0.isLt; have := p.lf1.isLt; have := p.lf2.isLt; have := p.lf3.isLt
    unfold HTPos.nat; simp only [htN] at *; omega
  rw [Nat.mod_eq_of_lt hlt, bv_shr_ofNat_eq p.nat _ hnat, htTree, Nat.add_comm]

private theorem prep_one {F l : Nat} {s : MachineState} {seed : BitVec 128} {t3 : Scheme.Top} {gd : GoodDigest}
    (hl : l < 4) (hF8 : F % 8 = 0) (hFlo : MS_TAB_END ≤ F) (hFhi : F + 256 ≤ RO_R0)
    (hpc : s.pc = hsP 8) (h2 : s.getReg .x2 = BitVec.ofNat 64 F) (h3 : s.getReg .x3 = 0x1000#64) (h4 : s.getReg .x4 = 0x1000000#64)
    (h18 : s.getReg .x18 = BitVec.ofNat 64 (mnodeA (laySlot gd.pos l))) (h20 : s.getReg .x20 = BitVec.ofNat 64 l)
    (henv : Env s seed t3 gd) :
    ∃ t k, k ≤ 50 ∧ Steps signImage s k k t ∧ t.pc = (if l + 1 < 4 then hsP 8 else hsP 39) ∧
      t.getReg .x18 = BitVec.ofNat 64 (mnodeA (laySlot gd.pos l + nP gd.pos l)) ∧
      t.getReg .x20 = BitVec.ofNat 64 (l + 1) ∧
      t.getMem (BitVec.ofNat 64 (F + 120 + 8 * l)) = BitVec.ofNat 64 (mnodeA (laySlot gd.pos l)) ∧
      t.getMem (BitVec.ofNat 64 (F + 152 + 8 * l)) = BitVec.ofNat 64 (htTree l gd.pos.nat) ∧
      t.getMem (BitVec.ofNat 64 (F + 184 + 8 * l)) = BitVec.ofNat 64 (lfN l (gd.pos.leafAt l)) ∧
      t.getMem (BitVec.ofNat 64 (F + 216 + 8 * l)) = BitVec.ofNat 64 (gd.pos.leafAt l) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x18, .x20, .x21, .x22, .x23, .x27, .x28] s t ∧
      MemEqOutside [(F + 120 + 8 * l, F + 128 + 8 * l), (F + 152 + 8 * l, F + 160 + 8 * l),
        (F + 184 + 8 * l, F + 192 + 8 * l), (F + 216 + 8 * l, F + 224 + 8 * l)] s t := by
  have hR : RODATA_LO = 16775792 := rfl
  have hS : RO_R0 = 0xffe4f0 := rfl
  have hTE : MS_TAB_END = 0xe10000 := rfl
  have mv := metaV hl (henv.ro.meta hl)
  have hpn := pos_nums gd.pos hl
  have hlf : gd.pos.leafAt l < htN l := hpn.1
  have e7 := shlN (a := l) (k := 7) (by decide) (by omega)
  have e3 := shlN (a := l) (k := 3) (by decide) (by omega)
  have hro : (0x1000000#64 : Word) + (-1424#64) = BitVec.ofNat 64 RODATA_LO := by decide
  have hm0 : s.getMem (BitVec.ofNat 64 (RODATA_LO + 128 * l)) = BitVec.ofNat 64 (htHeight l) := mv.h
  have hm16 : s.getMem (BitVec.ofNat 64 (RODATA_LO + 128 * l + 16)) = BitVec.ofNat 64 (htBitOffset l) := by
    have := mv.off; rwa [bv_ofNat_add] at this
  have hm104 : s.getMem (BitVec.ofNat 64 (RODATA_LO + 128 * l + 104)) = BitVec.ofNat 64 (htDeep l) := by
    have := mv.deep; rwa [bv_ofNat_add] at this
  have hpos : s.getMem (BitVec.ofNat 64 0x10e0) = BitVec.ofNat 64 gd.pos.nat := henv.gd.pos
  have hro0 : BitVec.ofNat 64 (16777216 + 18446744073709550192 + l * 2 ^ 7) = BitVec.ofNat 64 (RODATA_LO + 128 * l) := by interval_cases l <;> decide
  have hro16 : BitVec.ofNat 64 (16777216 + 18446744073709550192 + l * 2 ^ 7 + 16) = BitVec.ofNat 64 (RODATA_LO + 128 * l + 16) := by interval_cases l <;> decide
  have hro104 : BitVec.ofNat 64 (16777216 + 18446744073709550192 + l * 2 ^ 7 + 104) = BitVec.ofNat 64 (RODATA_LO + 128 * l + 104) := by interval_cases l <;> decide
  have hglf : s.getMem (BitVec.ofNat 64 (0x10e8 + 8 * l)) = BitVec.ofNat 64 (gd.pos.leafAt l) := by
    have := henv.gd.leaf l hl; rw [ADDR_POS, bv_ofNat_add] at this
    convert this using 2; exact congrArg (BitVec.ofNat 64) (by omega)
  have hH64 : htHeight l + htBitOffset l < 64 := by interval_cases l <;> decide
  have s0 := hs_steps 8 13 hsPPre (by decide) s hpc (by
    ev [hsPPre.res, h3, h4, h20, sh7, sh3, e7, e3, hro0, hro16, hro104]
    have a3 : l * 2 ^ 3 = 8 * l := by omega
    simp only [a3, hR]
    exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega),
      accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩)
  set u0 := hsPPre.res.toState s
  have r0 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x21, .x22, .x27, .x28] s u0 := SymState.regsPreserved rfl s _
  have m0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hcall : CallAt signImage (hsP 21) SG_PC_leaf_pos :=
    ⟨0x9c1fe0ef#32, _, CodeAt.sub codeAt_SG_ht_sign 21 1 (by decide +kernel), rfl, by decide⟩
  obtain ⟨u1, s1, p1, ra1, r1, m1⟩ := call_step hcall u0 (by dsimp only [u0]; ev [hsPPre.res])
  have u1_10 : u1.getReg .x10 = BitVec.ofNat 64 (gd.pos.leafAt l) := by
    rw [r1 .x10 (by decide)]; dsimp only [u0]; ev [hsPPre.res, h3, h20, sh3, e3]
    have : 4096 + l * 2 ^ 3 + 232 = 0x10e8 + 8 * l := by omega
    rw [this, hglf]
  have u1_11 : u1.getReg .x11 = BitVec.ofNat 64 (htDeep l) := by
    rw [r1 .x11 (by decide)]; dsimp only [u0]; ev [hsPPre.res, h4, h20, sh7, e7, hro104]; exact hm104
  obtain ⟨u2, s2, x10_2, x11_2, p2, r2, m2⟩ := leafPos_spec codeAt_SG_leaf_pos u1 p1 l (gd.pos.leafAt l) hl hlf u1_10 u1_11
  rw [ra1] at p2
  have R02 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x21, .x22, .x27, .x28] s u2 :=
    (r0.trans (c := [.x1, .x5, .x6, .x7, .x10, .x11, .x21, .x22, .x27, .x28]) r1 (by decide) (by decide)).trans r2 (by decide) (by decide)
  have m02 : ∀ a, u2.getMem a = s.getMem a := fun a => (m2 a (by simp)).trans ((m1 a).trans (m0 a))
  have u2_27 : u2.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * l) := by
    rw [r2 .x27 (by decide), r1 .x27 (by decide)]; dsimp only [u0]; ev [hsPPre.res, h4, h20, sh7, e7, hro0]
  have u2_21 : u2.getReg .x21 = BitVec.ofNat 64 (htTree l gd.pos.nat) := by
    rw [r2 .x21 (by decide), r1 .x21 (by decide)]; dsimp only [u0]; ev [hsPPre.res, h3, h4, h20, sh7, e7, hro0, hro16]
    rw [hm0, hm16, hpos, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]
    exact htTree_shr gd.pos hl
  have u2_22 : u2.getReg .x22 = BitVec.ofNat 64 (gd.pos.leafAt l) := by
    rw [r2 .x22 (by decide), r1 .x22 (by decide)]; dsimp only [u0]; ev [hsPPre.res, h3, h20, sh3, e3]
    have : 4096 + l * 2 ^ 3 + 232 = 0x10e8 + 8 * l := by omega
    rw [this, hglf]
  have u2_2 : u2.getReg .x2 = BitVec.ofNat 64 F := (R02 .x2 (by decide)).trans h2
  have u2_18 : u2.getReg .x18 = BitVec.ofNat 64 (mnodeA (laySlot gd.pos l)) := (R02 .x18 (by decide)).trans h18
  have u2_20 : u2.getReg .x20 = BitVec.ofNat 64 l := (R02 .x20 (by decide)).trans h20
  have hHsh : htHeight l - shallow l (gd.pos.leafAt l) < 64 := by interval_cases l <;> omega
  have hsub : BitVec.ofNat 64 (htHeight l) - BitVec.ofNat 64 (shallow l (gd.pos.leafAt l)) = BitVec.ofNat 64 (htHeight l - shallow l (gd.pos.leafAt l)) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by interval_cases l <;> omega),
      bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega
  have hsh1 : (1#64 : Word) <<< (htHeight l - shallow l (gd.pos.leafAt l)) = BitVec.ofNat 64 (2 ^ (htHeight l - shallow l (gd.pos.leafAt l))) := by
    have hle10 : htHeight l - shallow l (gd.pos.leafAt l) ≤ 10 := by interval_cases l <;> omega
    have h2p : 2 ^ (htHeight l - shallow l (gd.pos.leafAt l)) ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) hle10
    simpa using shlN (a := 1) (k := htHeight l - shallow l (gd.pos.leafAt l)) hHsh (by omega)
  have hnP : nP gd.pos l + 1 = htHeight l - shallow l (gd.pos.leafAt l) := hpn.2.2.2.2.2.2.2.2.2
  have hsub1 : BitVec.ofNat 64 (htHeight l - shallow l (gd.pos.leafAt l)) + 18446744073709551615#64 = BitVec.ofNat 64 (nP gd.pos l) := by
    rw [← hnP]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), BitVec.toNat_ofNat]
    omega
  have esh5 := shlN (a := nP gd.pos l) (k := 5) (by decide) (by omega)
  have s3 := hs_steps 22 17 hsPPost (by decide) u2 (p2.trans (by decide)) (by
    ev [hsPPost.res, u2_2, u2_20, u2_27, sh3, e3, hR]
    exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega),
      accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩)
  set u3 := hsPPost.res.toState u2
  have r3 : RegsPreserved [.x5, .x6, .x18, .x20, .x23] u2 u3 := SymState.regsPreserved rfl u2 _
  have hm02 : u2.getMem (BitVec.ofNat 64 (RODATA_LO + 128 * l)) = BitVec.ofNat 64 (htHeight l) := (m02 _).trans hm0
  have he3_eq : l * 2 ^ 3 = 8 * l := by omega
  have m3 : MemEqOutside [(F + 120 + 8 * l, F + 128 + 8 * l), (F + 152 + 8 * l, F + 160 + 8 * l),
      (F + 184 + 8 * l, F + 192 + 8 * l), (F + 216 + 8 * l, F + 224 + 8 * l)] u2 u3 := fun a ha => by
    rngat ha
    have h1 : a ≠ BitVec.ofNat 64 (F + 8 * l + 120) := fun e => by subst e; rw [bv_ofNat_toNat_of_lt (by omega)] at ha; omega
    have h2' : a ≠ BitVec.ofNat 64 (F + 8 * l + 152) := fun e => by subst e; rw [bv_ofNat_toNat_of_lt (by omega)] at ha; omega
    have h3' : a ≠ BitVec.ofNat 64 (F + 8 * l + 184) := fun e => by subst e; rw [bv_ofNat_toNat_of_lt (by omega)] at ha; omega
    have h4' : a ≠ BitVec.ofNat 64 (F + 8 * l + 216) := fun e => by subst e; rw [bv_ofNat_toNat_of_lt (by omega)] at ha; omega
    dsimp only [u3]; ev [hsPPost.res, u2_2, u2_20, sh3, e3, he3_eq]
    rw [if_neg h4', if_neg h3', if_neg h2', if_neg h1]
  refine ⟨u3, _, by simp only [hsPPre.res, hsPPost.res]; omega, ((s0.trans s1).trans s2).trans s3,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, R02.trans r3 (by decide) (by decide), fun a ha => (m3 a ha).trans (m02 a)⟩
  · dsimp only [u3]; ev [hsPPost.res, u2_20]
    by_cases hlt : l + 1 < 4
    · rw [if_pos hlt, if_pos (by simp only [BitVec.ult, bv_ofNat_toNat_of_lt (show l + 1 < 2 ^ 64 by omega), BitVec.toNat_ofNat, decide_eq_true_eq]; omega)]
    · rw [if_neg hlt, if_neg (by simp only [BitVec.ult, bv_ofNat_toNat_of_lt (show l + 1 < 2 ^ 64 by omega), BitVec.toNat_ofNat, decide_eq_true_eq]; omega)]
  · dsimp only [u3]; ev [hsPPost.res, u2_27, u2_18, x11_2, hm02, hsub, hsub1, sh5, esh5]
    rw [show mnodeA (laySlot gd.pos l) + nP gd.pos l * 2 ^ 5 = mnodeA (laySlot gd.pos l + nP gd.pos l) by unfold mnodeA; omega]
  · dsimp only [u3]; ev [hsPPost.res, u2_20]
  · dsimp only [u3]; ev [hsPPost.res, u2_2, u2_20, u2_18, sh3, e3, he3_eq]
    rw [if_neg (ofNat_ne (by omega) (by omega) (by omega)), if_neg (ofNat_ne (by omega) (by omega) (by omega)),
      if_neg (ofNat_ne (by omega) (by omega) (by omega)), if_pos (congrArg (BitVec.ofNat 64) (by omega))]
  · dsimp only [u3]; ev [hsPPost.res, u2_2, u2_20, u2_21, sh3, e3, he3_eq]
    rw [if_neg (ofNat_ne (by omega) (by omega) (by omega)), if_neg (ofNat_ne (by omega) (by omega) (by omega)),
      if_pos (congrArg (BitVec.ofNat 64) (by omega))]
  · dsimp only [u3]; ev [hsPPost.res, u2_2, u2_20, u2_27, x10_2, x11_2, hm02, hsub, sh3, e3, he3_eq]
    rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt hHsh, hsh1, bv_ofNat_add]
    rw [if_neg (ofNat_ne (by omega) (by omega) (by omega)), if_pos (congrArg (BitVec.ofNat 64) (by omega))]
  · dsimp only [u3]; ev [hsPPost.res, u2_2, u2_20, u2_22, sh3, e3, he3_eq]
    rw [if_pos (congrArg (BitVec.ofNat 64) (by omega))]

/-- **`CODE_ht_sign[0..38]` (`prep`)**: saves all callee-saved registers on 256-byte frame and populates `HsLocals F t gd.pos`. -/
theorem hs_prep_run {s : MachineState} {seed : BitVec 128} {t3 : Scheme.Top} {gd : GoodDigest}
    (hpc : s.pc = SG_PC_ht_sign) (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x1000000#64)
    (hsp : StackMS s 560) (hspHi : (s.getReg .x2).toNat ≤ RO_R0) (henv : Env s seed t3 gd) :
    let F := (s.getReg .x2).toNat - 256
    ∃ t k, k ≤ 250 ∧ Steps signImage s k k t ∧ t.pc = hsP 39 ∧
      sgSaved0 F s t ∧ HsLocals F t gd.pos ∧
      MemEqOutside [(F, F + 248)] s t := by
  intro F
  have hS : RO_R0 = 0xffe4f0 := rfl
  have hTE : MS_TAB_END = 0xe10000 := rfl
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨sp8, splo, sphi⟩ := hsp
  have hF : (s.getReg .x2).toNat = F + 256 := by omega
  have hx2 : s.getReg .x2 = BitVec.ofNat 64 (F + 256) := by rw [← hF, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  -- 1. Prologue: addi sp, -256; jal x29, CODE_save+0 (16 steps)
  obtain ⟨t0, s0, p0, u2, r0, sv0, m0⟩ := SgSave.pro_spec (CodeAt.sub codeAt_SG_ht_sign 0 2 (by decide +kernel)) 0 (by decide)
    0xf00#12 0x1130#21 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (by decide) s (hpc.trans (by decide)) F
    (SgSave.sp_sub 256 _ hx2 (by decide) (by decide) (by omega)) (by omega) (by omega)
  have m0' : MemEqOutside [(F, F + 104)] s t0 := SgSave.save_out (by omega) m0 104 (by decide)
  have e0 : Env t0 seed t3 gd := henv.frame m0' (by rng; unfold Free; simp only; omega)
  -- 2. hsPInit (6 steps)
  have huLog : t0.getMem (BitVec.ofNat 64 0x1118) = BitVec.ofNat 64 gd.pos.uLog := e0.gd.uLog
  have s1 := hs_steps 2 6 hsPInit (by decide) t0 (p0.trans (by decide)) (by
    ev [hsPInit.res, r0 .x3 (by decide) (by decide), hgp]; exact accN0 (by decide) (by decide))
  set t1 := hsPInit.res.toState t0
  have r1 : RegsPreserved [.x5, .x6, .x18, .x20] t0 t1 := SymState.regsPreserved rfl t0 _
  have m1 : ∀ a, t1.getMem a = t0.getMem a := SymState.memEq_of_nil rfl t0 _
  have e1 : Env t1 seed t3 gd := e0.frame (rs := []) (fun a _ => m1 a) (by simp)
  have t1_2 : t1.getReg .x2 = BitVec.ofNat 64 F := (r1 .x2 (by decide)).trans u2
  have t1_3 : t1.getReg .x3 = 0x1000#64 := (r1 .x3 (by decide)).trans ((r0 .x3 (by decide) (by decide)).trans hgp)
  have t1_4 : t1.getReg .x4 = 0x1000000#64 := (r1 .x4 (by decide)).trans ((r0 .x4 (by decide) (by decide)).trans htp)
  have huLogLt : gd.pos.uLog ≤ 30 := by
    obtain ⟨_, _, _, h1, h2, h3, _⟩ := pos_nums gd.pos (l := 0) (by decide)
    unfold pEnd at h2; omega
  have es5 := shlN (a := gd.pos.uLog) (k := 5) (by decide) (by omega)
  have t1_18 : t1.getReg .x18 = BitVec.ofNat 64 (mnodeA (laySlot gd.pos 0)) := by
    dsimp only [t1]; ev [hsPInit.res, r0 .x3 (by decide) (by decide), hgp, huLog, sh5, es5]
    have hl0 : laySlot gd.pos 0 = gd.pos.uLog := rfl
    rw [hl0]; unfold mnodeA; congr 1; omega
  have t1_20 : t1.getReg .x20 = BitVec.ofNat 64 0 := by dsimp only [t1]; ev [hsPInit.res]
  -- 3. Unroll prep_one for l = 0, 1, 2, 3
  have hlay1 : laySlot gd.pos 1 = laySlot gd.pos 0 + nP gd.pos 0 := (pos_nums gd.pos (l := 0) (by decide)).2.2.2.2.2.2.2.1 (by decide)
  have hlay2 : laySlot gd.pos 2 = laySlot gd.pos 1 + nP gd.pos 1 := (pos_nums gd.pos (l := 1) (by decide)).2.2.2.2.2.2.2.1 (by decide)
  have hlay3 : laySlot gd.pos 3 = laySlot gd.pos 2 + nP gd.pos 2 := (pos_nums gd.pos (l := 2) (by decide)).2.2.2.2.2.2.2.1 (by decide)
  obtain ⟨uL0, kL0, hkL0, sL0, pL0, x18_0, x20_0, sb0, tr0, hi0, lf0, rL0, mL0⟩ :=
    prep_one (l := 0) (by decide) (by omega) (by omega) (by omega) (by dsimp only [t1]; ev [hsPInit.res]) t1_2 t1_3 t1_4 t1_18 t1_20 e1
  have eL0 : Env uL0 seed t3 gd := e1.frame mL0 (by rng <;> (unfold Free; simp only; omega))
  obtain ⟨uL1, kL1, hkL1, sL1, pL1, x18_1, x20_1, sb1, tr1, hi1, lf1, rL1, mL1⟩ :=
    prep_one (l := 1) (by decide) (by omega) (by omega) (by omega) (by simpa using pL0)
      ((rL0 .x2 (by decide)).trans t1_2) ((rL0 .x3 (by decide)).trans t1_3) ((rL0 .x4 (by decide)).trans t1_4)
      (by rwa [← hlay1] at x18_0) x20_0 eL0
  have eL1 : Env uL1 seed t3 gd := eL0.frame mL1 (by rng <;> (unfold Free; simp only; omega))
  obtain ⟨uL2, kL2, hkL2, sL2, pL2, x18_2, x20_2, sb2, tr2, hi2, lf2, rL2, mL2⟩ :=
    prep_one (l := 2) (by decide) (by omega) (by omega) (by omega) (by simpa using pL1)
      ((rL1 .x2 (by decide)).trans ((rL0 .x2 (by decide)).trans t1_2))
      ((rL1 .x3 (by decide)).trans ((rL0 .x3 (by decide)).trans t1_3))
      ((rL1 .x4 (by decide)).trans ((rL0 .x4 (by decide)).trans t1_4))
      (by rwa [← hlay2] at x18_1) x20_1 eL1
  have eL2 : Env uL2 seed t3 gd := eL1.frame mL2 (by rng <;> (unfold Free; simp only; omega))
  obtain ⟨uL3, kL3, hkL3, sL3, pL3, _, _, sb3, tr3, hi3, lf3, rL3, mL3⟩ :=
    prep_one (l := 3) (by decide) (by omega) (by omega) (by omega) (by simpa using pL2)
      ((rL2 .x2 (by decide)).trans ((rL1 .x2 (by decide)).trans ((rL0 .x2 (by decide)).trans t1_2)))
      ((rL2 .x3 (by decide)).trans ((rL1 .x3 (by decide)).trans ((rL0 .x3 (by decide)).trans t1_3)))
      ((rL2 .x4 (by decide)).trans ((rL1 .x4 (by decide)).trans ((rL0 .x4 (by decide)).trans t1_4)))
      (by rwa [← hlay3] at x18_2) x20_2 eL2
  have mAll : MemEqOutside [(F, F + 248)] s uL3 := fun a ha => by
    rngat ha
    rw [mL3 a (by rng; omega), mL2 a (by rng; omega), mL1 a (by rng; omega), mL0 a (by rng; omega), m1, m0' a (by rng; omega)]
  refine ⟨uL3, _, by simp only [hsPInit.res]; omega, ((((s0.trans s1).trans sL0).trans sL1).trans sL2).trans sL3,
    by simpa using pL3, fun i hi => ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, mAll⟩
  · rw [fr mL3 (by omega) (by rng; omega), fr mL2 (by omega) (by rng; omega), fr mL1 (by omega) (by rng; omega),
      fr mL0 (by omega) (by rng; omega), m1, sv0 i (Nat.zero_le _) hi]
  · exact (rL3 .x2 (by decide)).trans ((rL2 .x2 (by decide)).trans ((rL1 .x2 (by decide)).trans ((rL0 .x2 (by decide)).trans t1_2)))
  · exact (rL3 .x3 (by decide)).trans ((rL2 .x3 (by decide)).trans ((rL1 .x3 (by decide)).trans ((rL0 .x3 (by decide)).trans t1_3)))
  · exact (rL3 .x4 (by decide)).trans ((rL2 .x4 (by decide)).trans ((rL1 .x4 (by decide)).trans ((rL0 .x4 (by decide)).trans t1_4)))
  · intro l hl; interval_cases l
    · rw [fr mL3 (by omega) (by rng; omega), fr mL2 (by omega) (by rng; omega), fr mL1 (by omega) (by rng; omega), sb0]
    · rw [fr mL3 (by omega) (by rng; omega), fr mL2 (by omega) (by rng; omega), sb1]
    · rw [fr mL3 (by omega) (by rng; omega), sb2]
    · exact sb3
  · intro l hl; interval_cases l
    · rw [fr mL3 (by omega) (by rng; omega), fr mL2 (by omega) (by rng; omega), fr mL1 (by omega) (by rng; omega), tr0]
    · rw [fr mL3 (by omega) (by rng; omega), fr mL2 (by omega) (by rng; omega), tr1]
    · rw [fr mL3 (by omega) (by rng; omega), tr2]
    · exact tr3
  · intro l hl; interval_cases l
    · rw [fr mL3 (by omega) (by rng; omega), fr mL2 (by omega) (by rng; omega), fr mL1 (by omega) (by rng; omega), hi0]
    · rw [fr mL3 (by omega) (by rng; omega), fr mL2 (by omega) (by rng; omega), hi1]
    · rw [fr mL3 (by omega) (by rng; omega), hi2]
    · exact hi3
  · intro l hl; interval_cases l
    · rw [fr mL3 (by omega) (by rng; omega), fr mL2 (by omega) (by rng; omega), fr mL1 (by omega) (by rng; omega), lf0]
    · rw [fr mL3 (by omega) (by rng; omega), fr mL2 (by omega) (by rng; omega), lf1]
    · rw [fr mL3 (by omega) (by rng; omega), lf2]
    · exact lf3

/-! ### `strip_and_ub` (`divmod_128_64` + carry rem store + `CODE_hs_ub`) -/

private theorem hs_strip_ub_core {s : MachineState} {F L idx : Nat} {auth0 : Node} {seed : BitVec 128} {t3 : Scheme.Top} {gd : GoodDigest}
    (hL : L < 4) (hidx : idx + 9 ≤ CODE_ht_sign.length) (hF8 : F % 8 = 0) (hFhi : F + 256 ≤ RO_R0)
    (hl : HsLocals F s gd.pos) (henv : Env s seed t3 gd)
    (h10 : s.getReg .x10 = nodeLo0 auth0) (h11 : s.getReg .x11 = nodeLo1 auth0) (hmk : InMerkle auth0)
    (hpre : ∃ u, Steps signImage s 2 2 u ∧ u.pc = hsP (idx + 2) ∧
      u.getReg .x12 = BitVec.ofNat 64 (htCarryT L) ∧ u.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * L) ∧
      RegsPreserved [.x12, .x27] s u ∧ ∀ a, u.getMem a = s.getMem a)
    (hcallD : CallAt signImage (hsP (idx + 2)) SG_PC_divmod_128_64)
    (hmid : ∀ (u : MachineState) (r0 r1 : Word), u.pc = hsP (idx + 3) →
      u.getReg .x2 = BitVec.ofNat 64 F → u.getReg .x3 = 0x1000#64 →
      u.getReg .x10 = r0 → u.getReg .x11 = r1 →
      u.getMem (BitVec.ofNat 64 (F + 152 + 8 * L)) = BitVec.ofNat 64 (htTree L gd.pos.nat) →
      u.getMem (BitVec.ofNat 64 (F + 216 + 8 * L)) = BitVec.ofNat 64 (gd.pos.leafAt L) →
      ∃ v, Steps signImage u 5 5 v ∧ v.pc = hsP (idx + 8) ∧
        v.getMem (ADDR_CARRY + BitVec.ofNat 64 (16 * (L + 1))) = r0 ∧
        v.getMem (ADDR_CARRY + BitVec.ofNat 64 (16 * (L + 1)) + 8#64) = r1 ∧
        v.getReg .x20 = BitVec.ofNat 64 L ∧ v.getReg .x21 = BitVec.ofNat 64 (htTree L gd.pos.nat) ∧
        v.getReg .x22 = BitVec.ofNat 64 (gd.pos.leafAt L) ∧
        RegsPreserved [.x20, .x21, .x22] u v ∧
        MemEqOutside [(0x10a0 + 16 * L, 0x10a0 + 16 * L + 16)] u v)
    (hcallU : CallAt signImage (hsP (idx + 8)) SG_PC_hs_ub) :
    ∃ t k c, k ≤ 1000 ∧ c ≤ 1000 ∧ Steps signImage s k c t ∧ t.pc = hsP (idx + 9) ∧
      W2At t (ADDR_CARRY + BitVec.ofNat 64 (16 * (L + 1))) (auth0Strip L auth0).1 ∧
      (∀ (hpos : 0 < L), UBAt t (L - 1) (htTree L gd.pos.nat) (gd.pos.leafAt L) (auth0Strip L auth0).2 (BitVec.ofNat 64 (RODATA_LO + 128 * L))) ∧
      (L = 0 → UBFAt t (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) (auth0Strip 0 auth0).2 (BitVec.ofNat 64 RODATA_LO)) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x20, .x21, .x22, .x27, .x28, .x29, .x30] s t ∧
      MemEqOutside [(0x10a0 + 16 * L, 0x10a0 + 16 * L + 16), (ADDR_UB, ADDR_UB + 0xb8)] s t := by
  have hS : RO_R0 = 0xffe4f0 := rfl
  have hTbd : 0 < htCarryT L ∧ htCarryT L < 2 ^ 63 := by interval_cases L <;> decide
  have hlfLt : gd.pos.leafAt L < 1024 := lt_of_lt_of_le (pos_nums gd.pos hL).1 (by interval_cases L <;> decide)
  obtain ⟨u0, s0, p0, u0_12, u0_27, r0, m0⟩ := hpre
  obtain ⟨u1, s1, p1, ra1, r1, m1⟩ := call_step hcallD u0 p0
  obtain ⟨u2, kD, cD, hkD, hcD, s2, p2, v10, v11, v12, r2, m2⟩ :=
    S2769.Machine.divmod128_64_spec codeAt_SG_divmod_128_64 u1 p1 (nodeLo0 auth0) (nodeLo1 auth0) (htCarryT L) hTbd.1 hTbd.2
      ((r1 .x10 (by decide)).trans ((r0 .x10 (by decide)).trans h10))
      ((r1 .x11 (by decide)).trans ((r0 .x11 (by decide)).trans h11))
      ((r1 .x12 (by decide)).trans u0_12)
  rw [ra1, show hsP (idx + 2) + 4#64 = hsP (idx + 3) from by unfold hsP; rw [BitVec.add_assoc, show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add]; congr 2] at p2
  rw [node_val hmk] at v10 v11 v12
  have R02 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x27, .x28, .x29, .x30] s u2 :=
    (r0.trans (c := [.x1, .x12, .x27]) r1 (by decide) (by decide)).trans r2 (by decide) (by decide)
  have m02 : ∀ a, u2.getMem a = s.getMem a := fun a => (m2 a).trans ((m1 a).trans (m0 a))
  obtain ⟨u3, s3, p3, c0, c1, u3_20, u3_21, u3_22, r3, m3⟩ :=
    hmid u2 _ _ p2 ((R02 .x2 (by decide)).trans hl.r2) ((R02 .x3 (by decide)).trans hl.r3) v10 v11
      ((m02 _).trans (hl.tree L hL)) ((m02 _).trans (hl.lf L hL))
  obtain ⟨u4, s4, p4, ra4, r4, m4⟩ := call_step hcallU u3 p3
  have R24 : RegsPreserved [.x1, .x20, .x21, .x22] u2 u4 := r3.trans r4 (by decide) (by decide)
  have u4_27 : u4.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * L) :=
    (R24 .x27 (by decide)).trans ((r2 .x27 (by decide)).trans ((r1 .x27 (by decide)).trans u0_27))
  have u4_12 : u4.getReg .x12 = BitVec.ofNat 64 (auth0Strip L auth0).2 :=
    (R24 .x12 (by decide)).trans v12
  have hmv := (metaV hL (henv.ro.meta hL)).cap
  have hcap4 : u4.getMem (BitVec.ofNat 64 (RODATA_LO + 128 * L + 56)) = BitVec.ofNat 64 (if L = 0 then mTop 4 else mTop (L - 1)) := by
    rw [m4, fr m3 (by have : RODATA_LO = 0xfffa70 := rfl; omega) (by rng; have : RODATA_LO = 0xfffa70 := rfl; omega), m02]
    simpa [bv_ofNat_add] using hmv
  obtain ⟨u5, s5, p5, ub0, ub8, ub48, ub56, ub96, ub104, ub112, ub120, ub144, r5, m5⟩ :=
    hsUb_run p4 hL hlfLt ((r4 .x20 (by decide)).trans u3_20) ((r4 .x21 (by decide)).trans u3_21)
      ((r4 .x22 (by decide)).trans u3_22) u4_12 u4_27 hcap4
  rw [ra4, show hsP (idx + 8) + 4#64 = hsP (idx + 9) from by unfold hsP; rw [BitVec.add_assoc, show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add]; congr 2] at p5
  have R05 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x20, .x21, .x22, .x27, .x28, .x29, .x30] s u5 :=
    (R02.trans (c := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x20, .x21, .x22, .x27, .x28, .x29, .x30]) R24 (by decide) (by decide)).trans r5 (by decide) (by decide)
  have m05 : MemEqOutside [(0x10a0 + 16 * L, 0x10a0 + 16 * L + 16), (ADDR_UB, ADDR_UB + 0xb8)] s u5 := fun a ha => by
    have hB : ADDR_UB = 0x4900 := rfl
    rngat ha; rw [m5 a (by rng; omega), m4, m3 a (by rng; omega), m02]
  have e16 : ADDR_CARRY + BitVec.ofNat 64 (16 * (L + 1)) = BitVec.ofNat 64 (0x10a0 + 16 * L) := by
    rw [show ADDR_CARRY = BitVec.ofNat 64 0x1090 from rfl, bv_ofNat_add]; congr 1; omega
  refine ⟨u5, _, _, by omega, by omega, ((((s0.trans s1).trans s2).trans s3).trans s4).trans s5, p5, ⟨?_, ?_⟩, fun hpos => ?_, fun h0 => ?_, R05, m05⟩
  · rw [e16, fr m5 (by omega) (by rng; omega), m4, ← e16, c0]
    apply BitVec.eq_of_toNat_eq; simp [auth0Strip]
  · rw [e16, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, fr m5 (by omega) (by rng; omega), m4, ← bv_ofNat_add, ← e16, c1]; rfl
  · have hL1 : L - 1 + 1 = L := by omega
    have hLne : L ≠ 0 := by omega
    refine ⟨by rw [ub0, hL1], ub8, ub48, ub56, ub96, ub104, by rw [ub112, if_neg hLne], ub120, ub144⟩
  · subst h0
    refine ⟨by simpa using ub0, ub8, ub48, ub56, ub96, by simpa using ub104, by simpa using ub112, ub120, ub144⟩

shrincs_block su3Pre := symRun {} (hsC 46 2) (hsP 46) 60
shrincs_block su3Mid := symRun { noAlias := true } (hsC 49 5) (hsP 49) 60
shrincs_block su2Pre := symRun {} (hsC 132 2) (hsP 132) 60
shrincs_block su2Mid := symRun { noAlias := true } (hsC 135 5) (hsP 135) 60
shrincs_block su1Pre := symRun {} (hsC 226 2) (hsP 226) 60
shrincs_block su1Mid := symRun { noAlias := true } (hsC 229 5) (hsP 229) 60
shrincs_block su0Pre := symRun {} (hsC 274 2) (hsP 274) 60
shrincs_block su0Mid := symRun { noAlias := true } (hsC 277 5) (hsP 277) 60

private theorem mk_su_pre {s : MachineState} {L idx : Nat} {r : Result} {seed : BitVec 128} {t3 : Scheme.Top} {gd : GoodDigest}
    (hL : L < 4) (hin : idx + 2 ≤ CODE_ht_sign.length) (hblk : symRun {} (hsC idx 2) (hsP idx) 60 = some r)
    (hst : r.steps = 2 ∧ r.cycles = 2)
    (hpc : s.pc = hsP idx) (h4 : s.getReg .x4 = 0x1000000#64) (henv : Env s seed t3 gd)
    (hrun : r.obligs s ∧ (r.toState s).pc = hsP (idx + 2) ∧
      (r.toState s).getReg .x12 = BitVec.ofNat 64 (htCarryT L) ∧
      (r.toState s).getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * L) ∧
      RegsPreserved [.x12, .x27] s (r.toState s) ∧ ∀ a, (r.toState s).getMem a = s.getMem a) :
    ∃ u, Steps signImage s 2 2 u ∧ u.pc = hsP (idx + 2) ∧
      u.getReg .x12 = BitVec.ofNat 64 (htCarryT L) ∧ u.getReg .x27 = BitVec.ofNat 64 (RODATA_LO + 128 * L) ∧
      RegsPreserved [.x12, .x27] s u ∧ ∀ a, u.getMem a = s.getMem a :=
  ⟨r.toState s, (symRun_sound hblk (CodeAt.sub codeAt_SG_ht_sign idx 2 hin) s hpc hrun.1).of_eq hst.1 hst.2, hrun.2⟩

theorem stripUb3 {s : MachineState} {F : Nat} {auth0 : Node} {seed : BitVec 128} {t3 : Scheme.Top} {gd : GoodDigest}
    (hF8 : F % 8 = 0) (hFlo : MS_TAB_END ≤ F) (hFhi : F + 256 ≤ RO_R0) (hpc : s.pc = hsP 46)
    (hl : HsLocals F s gd.pos) (henv : Env s seed t3 gd)
    (h10 : s.getReg .x10 = nodeLo0 auth0) (h11 : s.getReg .x11 = nodeLo1 auth0) (hmk : InMerkle auth0) :
    ∃ t k c, k ≤ 1000 ∧ c ≤ 1000 ∧ Steps signImage s k c t ∧ t.pc = hsP 55 ∧
      W2At t (ADDR_CARRY + BitVec.ofNat 64 (16 * 4)) (auth0Strip 3 auth0).1 ∧
      UBAt t 2 (htTree 3 gd.pos.nat) (gd.pos.leafAt 3) (auth0Strip 3 auth0).2 (BitVec.ofNat 64 (RODATA_LO + 128 * 3)) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x20, .x21, .x22, .x27, .x28, .x29, .x30] s t ∧
      MemEqOutside [(0x10d0, 0x10e0), (ADDR_UB, ADDR_UB + 0xb8)] s t := by
  have hS : RO_R0 = 0xffe4f0 := rfl
  have hTE : MS_TAB_END = 0xe10000 := rfl
  have hmT : s.getMem (BitVec.ofNat 64 (RODATA_LO + 128 * 3 + 48)) = BitVec.ofNat 64 (htCarryT 3) := by
    have := (metaV (l := 3) (by decide) (henv.ro.meta (by decide))).T; rwa [bv_ofNat_add] at this
  obtain ⟨t, k, c, hk, hc, st, pt, hw2, hub, _, R, M⟩ := hs_strip_ub_core (L := 3) (idx := 46) (by decide) (by decide) hF8 hFhi hl henv h10 h11 hmk
    (⟨_, (symRun_sound su3Pre (CodeAt.sub codeAt_SG_ht_sign 46 2 (by decide)) s hpc (by ev [su3Pre.res, hl.r4]; decide)),
      by ev [su3Pre.res], by ev [su3Pre.res, hl.r4]; simpa [RODATA_LO] using hmT, by ev [su3Pre.res, hl.r4]; decide,
      SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩)
    ⟨0xe00ff0ef#32, _, CodeAt.sub codeAt_SG_ht_sign 48 1 (by decide +kernel), rfl, by decide⟩
    (fun u r0 r1 pu u2 u3 u10 u11 utr ulf =>
      ⟨_, (symRun_sound su3Mid (CodeAt.sub codeAt_SG_ht_sign 49 5 (by decide)) u pu (by
          ev [su3Mid.res, u2, u3]
          refine ⟨ofNat_ne (by omega) (by omega) (by omega), ofNat_ne (by omega) (by omega) (by omega), accN0 (by omega) (by omega),
            ofNat_ne (by omega) (by omega) (by omega), ofNat_ne (by omega) (by omega) (by omega), accN0 (by omega) (by omega),
            accN0 (by decide) (by decide), accN0 (by decide) (by decide)⟩)),
        by ev [su3Mid.res],
        by ev [su3Mid.res, u2, u3, u10, ADDR_CARRY]; simp,
        by ev [su3Mid.res, u2, u3, u11, ADDR_CARRY]; simp,
        by ev [su3Mid.res],
        by ev [su3Mid.res, u2, u3]; simpa using utr,
        by ev [su3Mid.res, u2, u3]; simpa using ulf,
        SymState.regsPreserved rfl u _,
        memOne (by decide) fun a ha => by ev [su3Mid.res, u3]; rw [if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega))]⟩)
    ⟨0xee5ff0ef#32, _, CodeAt.sub codeAt_SG_ht_sign 54 1 (by decide +kernel), rfl, by decide⟩
  exact ⟨t, k, c, hk, hc, st, pt, hw2, hub (by decide), R, M⟩

theorem stripUb2 {s : MachineState} {F : Nat} {auth0 : Node} {seed : BitVec 128} {t3 : Scheme.Top} {gd : GoodDigest}
    (hF8 : F % 8 = 0) (hFlo : MS_TAB_END ≤ F) (hFhi : F + 256 ≤ RO_R0) (hpc : s.pc = hsP 132)
    (hl : HsLocals F s gd.pos) (henv : Env s seed t3 gd)
    (h10 : s.getReg .x10 = nodeLo0 auth0) (h11 : s.getReg .x11 = nodeLo1 auth0) (hmk : InMerkle auth0) :
    ∃ t k c, k ≤ 1000 ∧ c ≤ 1000 ∧ Steps signImage s k c t ∧ t.pc = hsP 141 ∧
      W2At t (ADDR_CARRY + BitVec.ofNat 64 (16 * 3)) (auth0Strip 2 auth0).1 ∧
      UBAt t 1 (htTree 2 gd.pos.nat) (gd.pos.leafAt 2) (auth0Strip 2 auth0).2 (BitVec.ofNat 64 (RODATA_LO + 128 * 2)) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x20, .x21, .x22, .x27, .x28, .x29, .x30] s t ∧
      MemEqOutside [(0x10c0, 0x10d0), (ADDR_UB, ADDR_UB + 0xb8)] s t := by
  have hS : RO_R0 = 0xffe4f0 := rfl
  have hTE : MS_TAB_END = 0xe10000 := rfl
  have hmT : s.getMem (BitVec.ofNat 64 (RODATA_LO + 128 * 2 + 48)) = BitVec.ofNat 64 (htCarryT 2) := by
    have := (metaV (l := 2) (by decide) (henv.ro.meta (by decide))).T; rwa [bv_ofNat_add] at this
  obtain ⟨t, k, c, hk, hc, st, pt, hw2, hub, _, R, M⟩ := hs_strip_ub_core (L := 2) (idx := 132) (by decide) (by decide) hF8 hFhi hl henv h10 h11 hmk
    (⟨_, (symRun_sound su2Pre (CodeAt.sub codeAt_SG_ht_sign 132 2 (by decide)) s hpc (by ev [su2Pre.res, hl.r4]; decide)),
      by ev [su2Pre.res], by ev [su2Pre.res, hl.r4]; simpa [RODATA_LO] using hmT, by ev [su2Pre.res, hl.r4]; decide,
      SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩)
    ⟨0xca8ff0ef#32, _, CodeAt.sub codeAt_SG_ht_sign 134 1 (by decide +kernel), rfl, by decide⟩
    (fun u r0 r1 pu u2 u3 u10 u11 utr ulf =>
      ⟨_, (symRun_sound su2Mid (CodeAt.sub codeAt_SG_ht_sign 135 5 (by decide)) u pu (by
          ev [su2Mid.res, u2, u3]
          refine ⟨ofNat_ne (by omega) (by omega) (by omega), ofNat_ne (by omega) (by omega) (by omega), accN0 (by omega) (by omega),
            ofNat_ne (by omega) (by omega) (by omega), ofNat_ne (by omega) (by omega) (by omega), accN0 (by omega) (by omega),
            accN0 (by decide) (by decide), accN0 (by decide) (by decide)⟩)),
        by ev [su2Mid.res],
        by ev [su2Mid.res, u2, u3, u10, ADDR_CARRY]; simp,
        by ev [su2Mid.res, u2, u3, u11, ADDR_CARRY]; simp,
        by ev [su2Mid.res],
        by ev [su2Mid.res, u2, u3]; simpa using utr,
        by ev [su2Mid.res, u2, u3]; simpa using ulf,
        SymState.regsPreserved rfl u _,
        memOne (by decide) fun a ha => by ev [su2Mid.res, u3]; rw [if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega))]⟩)
    ⟨0xd8dff0ef#32, _, CodeAt.sub codeAt_SG_ht_sign 140 1 (by decide +kernel), rfl, by decide⟩
  exact ⟨t, k, c, hk, hc, st, pt, hw2, hub (by decide), R, M⟩

theorem stripUb1 {s : MachineState} {F : Nat} {auth0 : Node} {seed : BitVec 128} {t3 : Scheme.Top} {gd : GoodDigest}
    (hF8 : F % 8 = 0) (hFlo : MS_TAB_END ≤ F) (hFhi : F + 256 ≤ RO_R0) (hpc : s.pc = hsP 226)
    (hl : HsLocals F s gd.pos) (henv : Env s seed t3 gd)
    (h10 : s.getReg .x10 = nodeLo0 auth0) (h11 : s.getReg .x11 = nodeLo1 auth0) (hmk : InMerkle auth0) :
    ∃ t k c, k ≤ 1000 ∧ c ≤ 1000 ∧ Steps signImage s k c t ∧ t.pc = hsP 235 ∧
      W2At t (ADDR_CARRY + BitVec.ofNat 64 (16 * 2)) (auth0Strip 1 auth0).1 ∧
      UBAt t 0 (htTree 1 gd.pos.nat) (gd.pos.leafAt 1) (auth0Strip 1 auth0).2 (BitVec.ofNat 64 (RODATA_LO + 128 * 1)) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x20, .x21, .x22, .x27, .x28, .x29, .x30] s t ∧
      MemEqOutside [(0x10b0, 0x10c0), (ADDR_UB, ADDR_UB + 0xb8)] s t := by
  have hS : RO_R0 = 0xffe4f0 := rfl
  have hTE : MS_TAB_END = 0xe10000 := rfl
  have hmT : s.getMem (BitVec.ofNat 64 (RODATA_LO + 128 * 1 + 48)) = BitVec.ofNat 64 (htCarryT 1) := by
    have := (metaV (l := 1) (by decide) (henv.ro.meta (by decide))).T; rwa [bv_ofNat_add] at this
  obtain ⟨t, k, c, hk, hc, st, pt, hw2, hub, _, R, M⟩ := hs_strip_ub_core (L := 1) (idx := 226) (by decide) (by decide) hF8 hFhi hl henv h10 h11 hmk
    (⟨_, (symRun_sound su1Pre (CodeAt.sub codeAt_SG_ht_sign 226 2 (by decide)) s hpc (by ev [su1Pre.res, hl.r4]; decide)),
      by ev [su1Pre.res], by ev [su1Pre.res, hl.r4]; simpa [RODATA_LO] using hmT, by ev [su1Pre.res, hl.r4]; decide,
      SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩)
    ⟨0xb30ff0ef#32, _, CodeAt.sub codeAt_SG_ht_sign 228 1 (by decide +kernel), rfl, by decide⟩
    (fun u r0 r1 pu u2 u3 u10 u11 utr ulf =>
      ⟨_, (symRun_sound su1Mid (CodeAt.sub codeAt_SG_ht_sign 229 5 (by decide)) u pu (by
          ev [su1Mid.res, u2, u3]
          refine ⟨ofNat_ne (by omega) (by omega) (by omega), ofNat_ne (by omega) (by omega) (by omega), accN0 (by omega) (by omega),
            ofNat_ne (by omega) (by omega) (by omega), ofNat_ne (by omega) (by omega) (by omega), accN0 (by omega) (by omega),
            accN0 (by decide) (by decide), accN0 (by decide) (by decide)⟩)),
        by ev [su1Mid.res],
        by ev [su1Mid.res, u2, u3, u10, ADDR_CARRY]; simp,
        by ev [su1Mid.res, u2, u3, u11, ADDR_CARRY]; simp,
        by ev [su1Mid.res],
        by ev [su1Mid.res, u2, u3]; simpa using utr,
        by ev [su1Mid.res, u2, u3]; simpa using ulf,
        SymState.regsPreserved rfl u _,
        memOne (by decide) fun a ha => by ev [su1Mid.res, u3]; rw [if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega))]⟩)
    ⟨0xc15ff0ef#32, _, CodeAt.sub codeAt_SG_ht_sign 234 1 (by decide +kernel), rfl, by decide⟩
  exact ⟨t, k, c, hk, hc, st, pt, hw2, hub (by decide), R, M⟩

theorem stripUb0 {s : MachineState} {F : Nat} {auth0 : Node} {seed : BitVec 128} {t3 : Scheme.Top} {gd : GoodDigest}
    (hF8 : F % 8 = 0) (hFlo : MS_TAB_END ≤ F) (hFhi : F + 256 ≤ RO_R0) (hpc : s.pc = hsP 274)
    (hl : HsLocals F s gd.pos) (henv : Env s seed t3 gd)
    (h10 : s.getReg .x10 = nodeLo0 auth0) (h11 : s.getReg .x11 = nodeLo1 auth0) (hmk : InMerkle auth0) :
    ∃ t k c, k ≤ 1000 ∧ c ≤ 1000 ∧ Steps signImage s k c t ∧ t.pc = hsP 283 ∧
      W2At t (ADDR_CARRY + BitVec.ofNat 64 (16 * 1)) (auth0Strip 0 auth0).1 ∧
      UBFAt t (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) (auth0Strip 0 auth0).2 (BitVec.ofNat 64 RODATA_LO) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x20, .x21, .x22, .x27, .x28, .x29, .x30] s t ∧
      MemEqOutside [(0x10a0, 0x10b0), (ADDR_UB, ADDR_UB + 0xb8)] s t := by
  have hS : RO_R0 = 0xffe4f0 := rfl
  have hTE : MS_TAB_END = 0xe10000 := rfl
  have hmT : s.getMem (BitVec.ofNat 64 (RODATA_LO + 128 * 0 + 48)) = BitVec.ofNat 64 (htCarryT 0) := by
    have := (metaV (l := 0) (by decide) (henv.ro.meta (by decide))).T; rwa [bv_ofNat_add] at this
  obtain ⟨t, k, c, hk, hc, st, pt, hw2, _, hubf, R, M⟩ := hs_strip_ub_core (L := 0) (idx := 274) (by decide) (by decide) hF8 hFhi hl henv h10 h11 hmk
    (⟨_, (symRun_sound su0Pre (CodeAt.sub codeAt_SG_ht_sign 274 2 (by decide)) s hpc (by ev [su0Pre.res, hl.r4]; decide)),
      by ev [su0Pre.res], by ev [su0Pre.res, hl.r4]; simpa [RODATA_LO] using hmT, by ev [su0Pre.res, hl.r4]; decide,
      SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩)
    ⟨0xa70ff0ef#32, _, CodeAt.sub codeAt_SG_ht_sign 276 1 (by decide +kernel), rfl, by decide⟩
    (fun u r0 r1 pu u2 u3 u10 u11 utr ulf =>
      ⟨_, (symRun_sound su0Mid (CodeAt.sub codeAt_SG_ht_sign 277 5 (by decide)) u pu (by
          ev [su0Mid.res, u2, u3]
          refine ⟨ofNat_ne (by omega) (by omega) (by omega), ofNat_ne (by omega) (by omega) (by omega), accN0 (by omega) (by omega),
            ofNat_ne (by omega) (by omega) (by omega), ofNat_ne (by omega) (by omega) (by omega), accN0 (by omega) (by omega),
            accN0 (by decide) (by decide), accN0 (by decide) (by decide)⟩)),
        by ev [su0Mid.res],
        by ev [su0Mid.res, u2, u3, u10, ADDR_CARRY]; simp,
        by ev [su0Mid.res, u2, u3, u11, ADDR_CARRY]; simp,
        by ev [su0Mid.res],
        by ev [su0Mid.res, u2, u3]; simpa using utr,
        by ev [su0Mid.res, u2, u3]; simpa using ulf,
        SymState.regsPreserved rfl u _,
        memOne (by decide) fun a ha => by ev [su0Mid.res, u3]; rw [if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega))]⟩)
    ⟨0xb55ff0ef#32, _, CodeAt.sub codeAt_SG_ht_sign 282 1 (by decide +kernel), rfl, by decide⟩
  exact ⟨t, k, c, hk, hc, st, pt, hw2, hubf rfl, R, M⟩

/-! ### Generic 5-instruction word-copy loop (`cp_ds` and `ld_ds`) -/

private theorem cp_words_loop {idx src dst N : Nat} {r : Result}
    (hblk : symRun {} (hsC idx 5) (hsP idx) 60 = some r)
    (hin : idx + 5 ≤ CODE_ht_sign.length) (hN : 1 ≤ N)
    (hS8 : src % 8 = 0) (hD8 : dst % 8 = 0) (hShi : src + 8 * N ≤ 2 ^ 24) (hDhi : dst + 8 * N ≤ 2 ^ 24)
    (hdisj : src + 8 * N ≤ dst ∨ dst + 8 * N ≤ src)
    (hstep : ∀ (s : MachineState) (j : Nat), j < N → s.pc = hsP idx →
      s.getReg .x5 = BitVec.ofNat 64 (src + 8 * j) → s.getReg .x6 = BitVec.ofNat 64 (dst + 8 * j) →
      s.getReg .x7 = BitVec.ofNat 64 (if true then src + 8 * N else dst + 8 * N) →
      ∃ u, Steps signImage s 5 5 u ∧ u.pc = (if j + 1 < N then hsP idx else hsP (idx + 5)) ∧
        u.getReg .x5 = BitVec.ofNat 64 (src + 8 * (j + 1)) ∧
        u.getReg .x6 = BitVec.ofNat 64 (dst + 8 * (j + 1)) ∧
        u.getMem (BitVec.ofNat 64 (dst + 8 * j)) = s.getMem (BitVec.ofNat 64 (src + 8 * j)) ∧
        RegsPreserved [.x5, .x6, .x28] s u ∧ MemEqOutside [(dst + 8 * j, dst + 8 * j + 8)] s u) :
    ∀ k j (s : MachineState), j + k = N → 1 ≤ k → s.pc = hsP idx →
      s.getReg .x5 = BitVec.ofNat 64 (src + 8 * j) → s.getReg .x6 = BitVec.ofNat 64 (dst + 8 * j) →
      s.getReg .x7 = BitVec.ofNat 64 (src + 8 * N) →
      ∃ t, Steps signImage s (5 * k) (5 * k) t ∧ t.pc = hsP (idx + 5) ∧
        (∀ c, j ≤ c → c < N → t.getMem (BitVec.ofNat 64 (dst + 8 * c)) = s.getMem (BitVec.ofNat 64 (src + 8 * c))) ∧
        RegsPreserved [.x5, .x6, .x28] s t ∧ MemEqOutside [(dst + 8 * j, dst + 8 * N)] s t := by
  intro k
  induction k with
  | zero => intro _ _ _ h; omega
  | succ k ih =>
    intro j s hjk _ hpc h5 h6 h7
    obtain ⟨u, su, pu, u5, u6, wu, ru, mu⟩ := hstep s j (by omega) hpc h5 h6 (by simpa using h7)
    cases k with
    | zero =>
      rw [if_neg (by omega)] at pu
      refine ⟨u, su.of_eq (by omega) (by omega), pu, fun c h1 h2 => ?_, ru, mu.mono fun a ha => by rngat ha; rng; omega⟩
      obtain rfl : c = j := by omega
      exact wu
    | succ k' =>
      rw [if_pos (by omega)] at pu
      obtain ⟨t, st, pt, wt, rt, mt⟩ := ih (j + 1) u (by omega) (by omega) pu u5 u6 ((ru .x7 (by decide)).trans h7)
      refine ⟨t, (su.trans st).of_eq (by omega) (by omega), pt, fun c h1 h2 => ?_,
        ru.trans rt (fun _ h => h) (fun _ h => h), fun a ha => ?_⟩
      · by_cases hcj : c = j
        · subst hcj; exact (fr mt (by omega) (by rng; omega)).trans wu
        · exact (wt c (by omega) h2).trans (fr mu (by omega) (by rng; omega))
      · rngat ha; rw [mt a (by rng; omega), mu a (by rng; omega)]

private theorem ld_words_loop {idx src dst N : Nat}
    (hN : 1 ≤ N)
    (hS8 : src % 8 = 0) (hD8 : dst % 8 = 0) (hShi : src + 8 * N ≤ 2 ^ 24) (hDhi : dst + 8 * N ≤ 2 ^ 24)
    (hdisj : src + 8 * N ≤ dst ∨ dst + 8 * N ≤ src)
    (hstep : ∀ (s : MachineState) (j : Nat), j < N → s.pc = hsP idx →
      s.getReg .x5 = BitVec.ofNat 64 (src + 8 * j) → s.getReg .x6 = BitVec.ofNat 64 (dst + 8 * j) →
      s.getReg .x7 = BitVec.ofNat 64 (dst + 8 * N) →
      ∃ u, Steps signImage s 5 5 u ∧ u.pc = (if j + 1 < N then hsP idx else hsP (idx + 5)) ∧
        u.getReg .x5 = BitVec.ofNat 64 (src + 8 * (j + 1)) ∧
        u.getReg .x6 = BitVec.ofNat 64 (dst + 8 * (j + 1)) ∧
        u.getMem (BitVec.ofNat 64 (dst + 8 * j)) = s.getMem (BitVec.ofNat 64 (src + 8 * j)) ∧
        RegsPreserved [.x5, .x6, .x28] s u ∧ MemEqOutside [(dst + 8 * j, dst + 8 * j + 8)] s u) :
    ∀ k j (s : MachineState), j + k = N → 1 ≤ k → s.pc = hsP idx →
      s.getReg .x5 = BitVec.ofNat 64 (src + 8 * j) → s.getReg .x6 = BitVec.ofNat 64 (dst + 8 * j) →
      s.getReg .x7 = BitVec.ofNat 64 (dst + 8 * N) →
      ∃ t, Steps signImage s (5 * k) (5 * k) t ∧ t.pc = hsP (idx + 5) ∧
        (∀ c, j ≤ c → c < N → t.getMem (BitVec.ofNat 64 (dst + 8 * c)) = s.getMem (BitVec.ofNat 64 (src + 8 * c))) ∧
        RegsPreserved [.x5, .x6, .x28] s t ∧ MemEqOutside [(dst + 8 * j, dst + 8 * N)] s t := by
  intro k
  induction k with
  | zero => intro _ _ _ h; omega
  | succ k ih =>
    intro j s hjk _ hpc h5 h6 h7
    obtain ⟨u, su, pu, u5, u6, wu, ru, mu⟩ := hstep s j (by omega) hpc h5 h6 h7
    cases k with
    | zero =>
      rw [if_neg (by omega)] at pu
      refine ⟨u, su.of_eq (by omega) (by omega), pu, fun c h1 h2 => ?_, ru, mu.mono fun a ha => by rngat ha; rng; omega⟩
      obtain rfl : c = j := by omega
      exact wu
    | succ k' =>
      rw [if_pos (by omega)] at pu
      obtain ⟨t, st, pt, wt, rt, mt⟩ := ih (j + 1) u (by omega) (by omega) pu u5 u6 ((ru .x7 (by decide)).trans h7)
      refine ⟨t, (su.trans st).of_eq (by omega) (by omega), pt, fun c h1 h2 => ?_,
        ru.trans rt (fun _ h => h) (fun _ h => h), fun a ha => ?_⟩
      · by_cases hcj : c = j
        · subst hcj; exact (fr mt (by omega) (by rng; omega)).trans wu
        · exact (wt c (by omega) h2).trans (fr mu (by omega) (by rng; omega))
      · rngat ha; rw [mt a (by rng; omega), mu a (by rng; omega)]

/-! ### `again_and_copy` (`CODE_hs_again + 11` + `cp_ds` for layers 3, 2, 1, 0) -/

shrincs_block ag3Pre := symRun { noAlias := true } (hsC 90 12) (hsP 90) 60
shrincs_block ag3Set := symRun {} (hsC 103 4) (hsP 103) 60
shrincs_block ag3Cp  := symRun {} (hsC 107 5) (hsP 107) 60

shrincs_block ag2Pre := symRun { noAlias := true } (hsC 180 12) (hsP 180) 60
shrincs_block ag2Set := symRun {} (hsC 193 4) (hsP 193) 60
shrincs_block ag2Cp  := symRun {} (hsC 197 5) (hsP 197) 60

shrincs_block ag1Pre := symRun { noAlias := true } (hsC 247 12) (hsP 247) 60
shrincs_block ag1Set := symRun {} (hsC 260 4) (hsP 260) 60
shrincs_block ag1Cp  := symRun {} (hsC 264 5) (hsP 264) 60

shrincs_block ag0Pre := symRun { noAlias := true } (hsC 287 7) (hsP 287) 60
shrincs_block ag0Set := symRun {} (hsC 295 4) (hsP 295) 60
shrincs_block ag0Cp  := symRun {} (hsC 299 5) (hsP 299) 60

private theorem hs_again_copy_core {s : MachineState} {F L callIdx dsDst : Nat} {a b : Node} {ds : List Nat} {p : HTPos}
    (hL : L < 4) (hcallIdx : callIdx + 10 ≤ CODE_ht_sign.length)
    (hD8 : dsDst % 8 = 0) (hDlo : 0x4a00 ≤ dsDst) (hDhi : dsDst + 8 * htL L ≤ 0x4e00)
    (hl : HsLocals F s p) (ka : InMerkle a) (kb : InMerkle b) (hwd : WDigs s ds (htL L))
    (hpre : ∃ u k0, k0 ≤ 12 ∧ Steps signImage s k0 k0 u ∧ u.pc = hsP callIdx ∧
      u.getMem (ADDR_HBUF + 16#64) = nodeLo0 a ∧ u.getMem (ADDR_HBUF + 24#64) = nodeLo1 a ∧
      u.getMem (ADDR_HBUF + 32#64) = nodeLo0 b ∧ u.getMem (ADDR_HBUF + 40#64) = nodeLo1 b ∧
      u.getReg .x20 = BitVec.ofNat 64 L ∧ u.getReg .x21 = BitVec.ofNat 64 (htTree L p.nat) ∧
      u.getReg .x22 = BitVec.ofNat 64 (p.leafAt L) ∧
      RegsPreserved [.x6, .x7, .x20, .x21, .x22] s u ∧ MemEqOutside [(0x1010, 0x1030)] s u)
    (hcallA : CallAt signImage (hsP callIdx) (SG_PC_hs_again + 44#64))
    (hset : ∀ u : MachineState, u.pc = hsP (callIdx + 1) → u.getReg .x3 = 0x1000#64 →
      ∃ v, Steps signImage u 4 4 v ∧ v.pc = hsP (callIdx + 5) ∧
        v.getReg .x5 = BitVec.ofNat 64 0x1260 ∧ v.getReg .x6 = BitVec.ofNat 64 dsDst ∧
        v.getReg .x7 = BitVec.ofNat 64 (0x1260 + 8 * htL L) ∧
        RegsPreserved [.x5, .x6, .x7] u v ∧ ∀ x, v.getMem x = u.getMem x)
    (hcp : ∀ (u : MachineState), u.pc = hsP (callIdx + 5) →
      u.getReg .x5 = BitVec.ofNat 64 0x1260 → u.getReg .x6 = BitVec.ofNat 64 dsDst →
      u.getReg .x7 = BitVec.ofNat 64 (0x1260 + 8 * htL L) →
      ∃ v, Steps signImage u (5 * htL L) (5 * htL L) v ∧ v.pc = hsP (callIdx + 10) ∧
        (∀ c < htL L, v.getMem (BitVec.ofNat 64 (dsDst + 8 * c)) = u.getMem (BitVec.ofNat 64 (0x1260 + 8 * c))) ∧
        RegsPreserved [.x5, .x6, .x28] u v ∧ MemEqOutside [(dsDst, dsDst + 8 * htL L)] u v) :
    SimRun signImage s (hQuery (wireHWots L (htTree L p.nat) (p.leafAt L) 0 a b)) 200 (fun t _ cst =>
      t.pc = hsP (callIdx + 10) ∧ DsAt t dsDst ds (htL L) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x20, .x21, .x22, .x28] s t ∧
      MemEqOutside [(0x1000, 0x1060), (dsDst, dsDst + 8 * htL L)] s t ∧ Cost cst 200 1) := by
  have hlfLt : p.leafAt L < 1024 := lt_of_lt_of_le (pos_nums p hL).1 (by interval_cases L <;> decide)
  have hLbd : 21 ≤ htL L ∧ htL L ≤ 22 := by interval_cases L <;> decide
  obtain ⟨u0, k0, hk0, s0, p0, ha0, ha1, hb0, hb1, u20, u21, u22, r0, m0⟩ := hpre
  obtain ⟨u1, s1, p1, ra1, r1, m1⟩ := call_step hcallA u0 p0
  have R01 : RegsPreserved [.x1, .x6, .x7, .x20, .x21, .x22] s u1 := r0.trans r1 (by decide) (by decide)
  have m01 : MemEqOutside [(0x1010, 0x1030)] s u1 := fun a ha => (m1 a).trans (m0 a ha)
  have runA := againGo_run p1 ((R01 .x3 (by decide)).trans hl.r3) hL hlfLt
    ((r1 .x20 (by decide)).trans u20) ((r1 .x21 (by decide)).trans u21) ((r1 .x22 (by decide)).trans u22)
    ((m1 _).trans ha0) ((m1 _).trans ha1) ((m1 _).trans hb0) ((m1 _).trans hb1) ka kb
  refine srun (m := 176) (s0.trans s1) ?_ (by omega)
  refine runA.then_steps_var (M := 160) ?_
  rintro u2 ans c2 ⟨p2, r2, m2, c2'⟩ _
  rw [ra1, show hsP callIdx + 4#64 = hsP (callIdx + 1) from by unfold hsP; rw [BitVec.add_assoc, show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add]; congr 2] at p2
  have R02 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x20, .x21, .x22] s u2 :=
    R01.trans r2 (by decide) (by decide)
  obtain ⟨u3, s3, p3, v5, v6, v7, r3, m3⟩ := hset u2 p2 ((R02 .x3 (by decide)).trans hl.r3)
  obtain ⟨u4, s4, p4, wcp, r4, m4⟩ := hcp u3 p3 v5 v6 v7
  refine ⟨4 + 5 * htL L, 4 + 5 * htL L, u4, by omega, s3.trans s4, p4, fun c hc => ?_,
    (R02.trans (c := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x20, .x21, .x22]) r3 (by decide) (by decide)).trans r4 (by decide) (by decide),
    fun x hx => ?_, ?_⟩
  · rw [wcp c hc, m3, fr m2 (by omega) (by rng; omega), fr m01 (by omega) (by rng; omega)]
    have := hwd c hc; rwa [ADDR_WOTS_DIGS, bv_ofNat_add] at this
  · rngat hx; rw [m4 x (by rng; omega), m3, m2 x (by rng; omega), m01 x (by rng; omega)]
  · exact cost_mono (cost_pre (cost_add c2' (show Cost ⟨4 + 5 * htL L, 4 + 5 * htL L, 0, 0⟩ (4 + 5 * htL L) 0 from ⟨by simp, by simp⟩))) (by omega) (by omega)

private theorem mk_cp_loop {idx dsDst N : Nat} {r : Result}
    (hblk : symRun {} (hsC idx 5) (hsP idx) 60 = some r)
    (hin : idx + 5 ≤ CODE_ht_sign.length) (hN : 1 ≤ N) (hN22 : N ≤ 22)
    (hD8 : dsDst % 8 = 0) (hDlo : 0x4a00 ≤ dsDst) (hDhi : dsDst + 8 * N ≤ 0x4e00)
    (hr : ∀ (s : MachineState) (j : Nat), j < N → s.pc = hsP idx →
      s.getReg .x5 = BitVec.ofNat 64 (0x1260 + 8 * j) → s.getReg .x6 = BitVec.ofNat 64 (dsDst + 8 * j) →
      s.getReg .x7 = BitVec.ofNat 64 (0x1260 + 8 * N) →
      ∃ u, Steps signImage s 5 5 u ∧ u.pc = (if j + 1 < N then hsP idx else hsP (idx + 5)) ∧
        u.getReg .x5 = BitVec.ofNat 64 (0x1260 + 8 * (j + 1)) ∧
        u.getReg .x6 = BitVec.ofNat 64 (dsDst + 8 * (j + 1)) ∧
        u.getMem (BitVec.ofNat 64 (dsDst + 8 * j)) = s.getMem (BitVec.ofNat 64 (0x1260 + 8 * j)) ∧
        RegsPreserved [.x5, .x6, .x28] s u ∧ MemEqOutside [(dsDst + 8 * j, dsDst + 8 * j + 8)] s u) :
    ∀ u : MachineState, u.pc = hsP idx →
      u.getReg .x5 = BitVec.ofNat 64 0x1260 → u.getReg .x6 = BitVec.ofNat 64 dsDst →
      u.getReg .x7 = BitVec.ofNat 64 (0x1260 + 8 * N) →
      ∃ v, Steps signImage u (5 * N) (5 * N) v ∧ v.pc = hsP (idx + 5) ∧
        (∀ c < N, v.getMem (BitVec.ofNat 64 (dsDst + 8 * c)) = u.getMem (BitVec.ofNat 64 (0x1260 + 8 * c))) ∧
        RegsPreserved [.x5, .x6, .x28] u v ∧ MemEqOutside [(dsDst, dsDst + 8 * N)] u v := fun u pu h5 h6 h7 => by
  obtain ⟨v, sv, pv, wv, rv, mv⟩ := cp_words_loop hblk hin hN (by decide) hD8 (by omega) (by omega) (Or.inl (by omega))
    (fun s j hj ps s5 s6 s7 => hr s j hj ps s5 s6 (by simpa using s7)) N 0 u (by omega) hN pu
    (by simpa using h5) (by simpa using h6) h7
  exact ⟨v, sv, pv, fun c hc => wv c (Nat.zero_le _) hc, rv, by simpa using mv⟩

theorem againCopy3 {s : MachineState} {F : Nat} {a b : Node} {ds : List Nat} {p : HTPos}
    (hF8 : F % 8 = 0) (hFlo : MS_TAB_END ≤ F) (hFhi : F + 256 ≤ RO_R0) (hpc : s.pc = hsP 90)
    (hl : HsLocals F s p) (ha : NodeAt s (ADDR_HT_HEAP_2757 + 64#64) a) (hb : NodeAt s (ADDR_HT_HEAP_2757 + 96#64) b)
    (ka : InMerkle a) (kb : InMerkle b) (hwd : WDigs s ds (htL 3)) :
    SimRun signImage s (hQuery (wireHWots 3 (htTree 3 p.nat) (p.leafAt 3) 0 a b)) 200 (fun t _ cst =>
      t.pc = hsP 112 ∧ DsAt t ADDR_DS3 ds (htL 3) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x20, .x21, .x22, .x28] s t ∧
      MemEqOutside [(0x1000, 0x1060), (ADDR_DS3, ADDR_DS3 + 8 * htL 3)] s t ∧ Cost cst 200 1) := by
  have hS : RO_R0 = 0xffe4f0 := rfl
  have hTE : MS_TAB_END = 0xe10000 := rfl
  have hD : ADDR_DS3 = 0x4a00 := rfl
  have hL : htL 3 = 22 := rfl
  obtain ⟨a0, a1, _⟩ := ha; obtain ⟨b0, b1, _⟩ := hb
  simp only [ADDR_HT_HEAP_2757, bv_ofNat_add] at a0 a1 b0 b1
  refine hs_again_copy_core (L := 3) (callIdx := 102) (dsDst := ADDR_DS3) (by decide) (by decide) (by decide) (by decide) (by decide) hl ka kb hwd ?_
    ⟨0x781000ef#32, _, CodeAt.sub codeAt_SG_ht_sign 102 1 (by decide +kernel), rfl, by decide⟩ ?_ ?_
  · refine ⟨_, 12, le_rfl, hs_steps' 90 12 ag3Pre (by decide) s hpc (by
        ev [ag3Pre.res, hl.r2, hl.r3]
        repeat' (first | constructor | exact ofNat_ne (by omega) (by omega) (by omega) | exact accN0 (by omega) (by omega))),
      by ev [ag3Pre.res],
      by ev [ag3Pre.res, hl.r3, ADDR_HBUF]; simp [a0],
      by ev [ag3Pre.res, hl.r3, ADDR_HBUF]; simp [a1],
      by ev [ag3Pre.res, hl.r3, ADDR_HBUF]; simp [b0],
      by ev [ag3Pre.res, hl.r3, ADDR_HBUF]; simp [b1],
      by ev [ag3Pre.res],
      by ev [ag3Pre.res, hl.r2, hl.r3]; simpa using hl.tree 3 (by decide),
      by ev [ag3Pre.res, hl.r2, hl.r3]; simpa using hl.lf 3 (by decide),
      SymState.regsPreserved rfl s _,
      memOne (by decide) fun a ha => by ev [ag3Pre.res, hl.r3]; rw [if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega))]⟩
  · intro u pu u3
    exact ⟨_, hs_steps 103 4 ag3Set (by decide) u pu trivial, by ev [ag3Set.res],
      by ev [ag3Set.res, u3], by ev [ag3Set.res], by ev [ag3Set.res, u3]; decide,
      SymState.regsPreserved rfl u _, SymState.memEq_of_nil rfl u _⟩
  · exact mk_cp_loop ag3Cp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) fun u j hj pu u5 u6 u7 =>
      ⟨_, hs_steps 107 5 ag3Cp (by decide) u pu (by ev [ag3Cp.res, u5, u6]; exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩),
       by ev [ag3Cp.res, u5, u7]; by_cases h : j + 1 < htL 3 <;> [rw [if_pos h, if_pos (by simp only [BitVec.ult, bv_ofNat_toNat_of_lt (show 4704 + 8 * j + 8 < 2 ^ 64 by omega), bv_ofNat_toNat_of_lt (show 4704 + 8 * htL 3 < 2 ^ 64 by omega), decide_eq_true_eq]; omega)]; rw [if_neg h, if_neg (by simp only [BitVec.ult, bv_ofNat_toNat_of_lt (show 4704 + 8 * j + 8 < 2 ^ 64 by omega), bv_ofNat_toNat_of_lt (show 4704 + 8 * htL 3 < 2 ^ 64 by omega), decide_eq_true_eq]; omega)]],
       by ev [ag3Cp.res, u5]; exact congrArg (BitVec.ofNat 64) (by omega),
       by ev [ag3Cp.res, u6]; exact congrArg (BitVec.ofNat 64) (by omega),
       by ev [ag3Cp.res, u5, u6]; simp,
       SymState.regsPreserved rfl u _,
       memOne (by omega) fun a ha => by ev [ag3Cp.res, u6]; rw [if_neg (ha _ (by omega) (by omega))]⟩

theorem againCopy2 {s : MachineState} {F : Nat} {a b : Node} {ds : List Nat} {p : HTPos}
    (hF8 : F % 8 = 0) (hFlo : MS_TAB_END ≤ F) (hFhi : F + 256 ≤ RO_R0) (hpc : s.pc = hsP 180)
    (hl : HsLocals F s p) (ha : NodeAt s (ADDR_HT_HEAP_2757 + 64#64) a) (hb : NodeAt s (ADDR_HT_HEAP_2757 + 96#64) b)
    (ka : InMerkle a) (kb : InMerkle b) (hwd : WDigs s ds (htL 2)) :
    SimRun signImage s (hQuery (wireHWots 2 (htTree 2 p.nat) (p.leafAt 2) 0 a b)) 200 (fun t _ cst =>
      t.pc = hsP 202 ∧ DsAt t ADDR_DS2 ds (htL 2) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x20, .x21, .x22, .x28] s t ∧
      MemEqOutside [(0x1000, 0x1060), (ADDR_DS2, ADDR_DS2 + 8 * htL 2)] s t ∧ Cost cst 200 1) := by
  have hS : RO_R0 = 0xffe4f0 := rfl
  have hTE : MS_TAB_END = 0xe10000 := rfl
  have hD : ADDR_DS2 = 0x4b00 := rfl
  have hL : htL 2 = 21 := rfl
  obtain ⟨a0, a1, _⟩ := ha; obtain ⟨b0, b1, _⟩ := hb
  simp only [ADDR_HT_HEAP_2757, bv_ofNat_add] at a0 a1 b0 b1
  refine hs_again_copy_core (L := 2) (callIdx := 192) (dsDst := ADDR_DS2) (by decide) (by decide) (by decide) (by decide) (by decide) hl ka kb hwd ?_
    ⟨0x619000ef#32, _, CodeAt.sub codeAt_SG_ht_sign 192 1 (by decide +kernel), rfl, by decide⟩ ?_ ?_
  · refine ⟨_, 12, le_rfl, hs_steps' 180 12 ag2Pre (by decide) s hpc (by
        ev [ag2Pre.res, hl.r2, hl.r3]
        repeat' (first | constructor | exact ofNat_ne (by omega) (by omega) (by omega) | exact accN0 (by omega) (by omega))),
      by ev [ag2Pre.res],
      by ev [ag2Pre.res, hl.r3, ADDR_HBUF]; simp [a0],
      by ev [ag2Pre.res, hl.r3, ADDR_HBUF]; simp [a1],
      by ev [ag2Pre.res, hl.r3, ADDR_HBUF]; simp [b0],
      by ev [ag2Pre.res, hl.r3, ADDR_HBUF]; simp [b1],
      by ev [ag2Pre.res],
      by ev [ag2Pre.res, hl.r2, hl.r3]; simpa using hl.tree 2 (by decide),
      by ev [ag2Pre.res, hl.r2, hl.r3]; simpa using hl.lf 2 (by decide),
      SymState.regsPreserved rfl s _,
      memOne (by decide) fun a ha => by ev [ag2Pre.res, hl.r3]; rw [if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega))]⟩
  · intro u pu u3
    exact ⟨_, hs_steps 193 4 ag2Set (by decide) u pu trivial, by ev [ag2Set.res],
      by ev [ag2Set.res, u3], by ev [ag2Set.res], by ev [ag2Set.res, u3]; decide,
      SymState.regsPreserved rfl u _, SymState.memEq_of_nil rfl u _⟩
  · exact mk_cp_loop ag2Cp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) fun u j hj pu u5 u6 u7 =>
      ⟨_, hs_steps 197 5 ag2Cp (by decide) u pu (by ev [ag2Cp.res, u5, u6]; exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩),
       by ev [ag2Cp.res, u5, u7]; by_cases h : j + 1 < htL 2 <;> [rw [if_pos h, if_pos (by simp only [BitVec.ult, bv_ofNat_toNat_of_lt (show 4704 + 8 * j + 8 < 2 ^ 64 by omega), bv_ofNat_toNat_of_lt (show 4704 + 8 * htL 2 < 2 ^ 64 by omega), decide_eq_true_eq]; omega)]; rw [if_neg h, if_neg (by simp only [BitVec.ult, bv_ofNat_toNat_of_lt (show 4704 + 8 * j + 8 < 2 ^ 64 by omega), bv_ofNat_toNat_of_lt (show 4704 + 8 * htL 2 < 2 ^ 64 by omega), decide_eq_true_eq]; omega)]],
       by ev [ag2Cp.res, u5]; exact congrArg (BitVec.ofNat 64) (by omega),
       by ev [ag2Cp.res, u6]; exact congrArg (BitVec.ofNat 64) (by omega),
       by ev [ag2Cp.res, u5, u6]; simp,
       SymState.regsPreserved rfl u _,
       memOne (by omega) fun a ha => by ev [ag2Cp.res, u6]; rw [if_neg (ha _ (by omega) (by omega))]⟩

theorem againCopy1 {s : MachineState} {F : Nat} {a b : Node} {ds : List Nat} {p : HTPos}
    (hF8 : F % 8 = 0) (hFlo : MS_TAB_END ≤ F) (hFhi : F + 256 ≤ RO_R0) (hpc : s.pc = hsP 247)
    (hl : HsLocals F s p) (ha : NodeAt s (ADDR_HT_HEAP_2757 + 64#64) a) (hb : NodeAt s (ADDR_HT_HEAP_2757 + 96#64) b)
    (ka : InMerkle a) (kb : InMerkle b) (hwd : WDigs s ds (htL 1)) :
    SimRun signImage s (hQuery (wireHWots 1 (htTree 1 p.nat) (p.leafAt 1) 0 a b)) 200 (fun t _ cst =>
      t.pc = hsP 269 ∧ DsAt t ADDR_DS1 ds (htL 1) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x20, .x21, .x22, .x28] s t ∧
      MemEqOutside [(0x1000, 0x1060), (ADDR_DS1, ADDR_DS1 + 8 * htL 1)] s t ∧ Cost cst 200 1) := by
  have hS : RO_R0 = 0xffe4f0 := rfl
  have hTE : MS_TAB_END = 0xe10000 := rfl
  have hD : ADDR_DS1 = 0x4c00 := rfl
  have hL : htL 1 = 22 := rfl
  obtain ⟨a0, a1, _⟩ := ha; obtain ⟨b0, b1, _⟩ := hb
  simp only [ADDR_HT_HEAP_2757, bv_ofNat_add] at a0 a1 b0 b1
  refine hs_again_copy_core (L := 1) (callIdx := 259) (dsDst := ADDR_DS1) (by decide) (by decide) (by decide) (by decide) (by decide) hl ka kb hwd ?_
    ⟨0x50d000ef#32, _, CodeAt.sub codeAt_SG_ht_sign 259 1 (by decide +kernel), rfl, by decide⟩ ?_ ?_
  · refine ⟨_, 12, le_rfl, hs_steps' 247 12 ag1Pre (by decide) s hpc (by
        ev [ag1Pre.res, hl.r2, hl.r3]
        repeat' (first | constructor | exact ofNat_ne (by omega) (by omega) (by omega) | exact accN0 (by omega) (by omega))),
      by ev [ag1Pre.res],
      by ev [ag1Pre.res, hl.r3, ADDR_HBUF]; simp [a0],
      by ev [ag1Pre.res, hl.r3, ADDR_HBUF]; simp [a1],
      by ev [ag1Pre.res, hl.r3, ADDR_HBUF]; simp [b0],
      by ev [ag1Pre.res, hl.r3, ADDR_HBUF]; simp [b1],
      by ev [ag1Pre.res],
      by ev [ag1Pre.res, hl.r2, hl.r3]; simpa using hl.tree 1 (by decide),
      by ev [ag1Pre.res, hl.r2, hl.r3]; simpa using hl.lf 1 (by decide),
      SymState.regsPreserved rfl s _,
      memOne (by decide) fun a ha => by ev [ag1Pre.res, hl.r3]; rw [if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega))]⟩
  · intro u pu u3
    exact ⟨_, hs_steps 260 4 ag1Set (by decide) u pu trivial, by ev [ag1Set.res],
      by ev [ag1Set.res, u3], by ev [ag1Set.res], by ev [ag1Set.res, u3]; decide,
      SymState.regsPreserved rfl u _, SymState.memEq_of_nil rfl u _⟩
  · exact mk_cp_loop ag1Cp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) fun u j hj pu u5 u6 u7 =>
      ⟨_, hs_steps 264 5 ag1Cp (by decide) u pu (by ev [ag1Cp.res, u5, u6]; exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩),
       by ev [ag1Cp.res, u5, u7]; by_cases h : j + 1 < htL 1 <;> [rw [if_pos h, if_pos (by simp only [BitVec.ult, bv_ofNat_toNat_of_lt (show 4704 + 8 * j + 8 < 2 ^ 64 by omega), bv_ofNat_toNat_of_lt (show 4704 + 8 * htL 1 < 2 ^ 64 by omega), decide_eq_true_eq]; omega)]; rw [if_neg h, if_neg (by simp only [BitVec.ult, bv_ofNat_toNat_of_lt (show 4704 + 8 * j + 8 < 2 ^ 64 by omega), bv_ofNat_toNat_of_lt (show 4704 + 8 * htL 1 < 2 ^ 64 by omega), decide_eq_true_eq]; omega)]],
       by ev [ag1Cp.res, u5]; exact congrArg (BitVec.ofNat 64) (by omega),
       by ev [ag1Cp.res, u6]; exact congrArg (BitVec.ofNat 64) (by omega),
       by ev [ag1Cp.res, u5, u6]; simp,
       SymState.regsPreserved rfl u _,
       memOne (by omega) fun a ha => by ev [ag1Cp.res, u6]; rw [if_neg (ha _ (by omega) (by omega))]⟩

theorem againCopy0 {s : MachineState} {F : Nat} {a b : Node} {ds : List Nat} {p : HTPos}
    (hF8 : F % 8 = 0) (hFlo : MS_TAB_END ≤ F) (hFhi : F + 256 ≤ RO_R0) (hpc : s.pc = hsP 287)
    (hl : HsLocals F s p) (ha : NodeRegs s .x10 .x11 .x12 a) (hb : NodeRegs s .x13 .x14 .x15 b)
    (ka : InMerkle a) (kb : InMerkle b) (hwd : WDigs s ds (htL 0)) :
    SimRun signImage s (hQuery (wireHWots 0 (htTree 0 p.nat) (p.leafAt 0) 0 a b)) 200 (fun t _ cst =>
      t.pc = hsP 304 ∧ DsAt t ADDR_DS0 ds (htL 0) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x20, .x21, .x22, .x28] s t ∧
      MemEqOutside [(0x1000, 0x1060), (ADDR_DS0, ADDR_DS0 + 8 * htL 0)] s t ∧ Cost cst 200 1) := by
  have hS : RO_R0 = 0xffe4f0 := rfl
  have hTE : MS_TAB_END = 0xe10000 := rfl
  have hD : ADDR_DS0 = 0x4d00 := rfl
  have hL : htL 0 = 21 := rfl
  refine hs_again_copy_core (L := 0) (callIdx := 294) (dsDst := ADDR_DS0) (by decide) (by decide) (by decide) (by decide) (by decide) hl ka kb hwd ?_
    ⟨0x481000ef#32, _, CodeAt.sub codeAt_SG_ht_sign 294 1 (by decide +kernel), rfl, by decide⟩ ?_ ?_
  · refine ⟨_, 7, by decide, hs_steps' 287 7 ag0Pre (by decide) s hpc (by
        ev [ag0Pre.res, hl.r2, hl.r3]
        repeat' (first | constructor | exact ofNat_ne (by omega) (by omega) (by omega) | exact accN0 (by omega) (by omega))),
      by ev [ag0Pre.res],
      by ev [ag0Pre.res, hl.r3, ADDR_HBUF, ha.1]; simp,
      by ev [ag0Pre.res, hl.r3, ADDR_HBUF, ha.2.1]; simp,
      by ev [ag0Pre.res, hl.r3, ADDR_HBUF, hb.1]; simp,
      by ev [ag0Pre.res, hl.r3, ADDR_HBUF, hb.2.1]; simp,
      by ev [ag0Pre.res],
      by ev [ag0Pre.res, hl.r2, hl.r3]; simpa using hl.tree 0 (by decide),
      by ev [ag0Pre.res, hl.r2, hl.r3]; simpa using hl.lf 0 (by decide),
      SymState.regsPreserved rfl s _,
      memOne (by decide) fun a ha => by ev [ag0Pre.res, hl.r3]; rw [if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega))]⟩
  · intro u pu u3
    exact ⟨_, hs_steps 295 4 ag0Set (by decide) u pu trivial, by ev [ag0Set.res],
      by ev [ag0Set.res, u3], by ev [ag0Set.res], by ev [ag0Set.res, u3]; decide,
      SymState.regsPreserved rfl u _, SymState.memEq_of_nil rfl u _⟩
  · exact mk_cp_loop ag0Cp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) fun u j hj pu u5 u6 u7 =>
      ⟨_, hs_steps 299 5 ag0Cp (by decide) u pu (by ev [ag0Cp.res, u5, u6]; exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩),
       by ev [ag0Cp.res, u5, u7]; by_cases h : j + 1 < htL 0 <;> [rw [if_pos h, if_pos (by simp only [BitVec.ult, bv_ofNat_toNat_of_lt (show 4704 + 8 * j + 8 < 2 ^ 64 by omega), bv_ofNat_toNat_of_lt (show 4704 + 8 * htL 0 < 2 ^ 64 by omega), decide_eq_true_eq]; omega)]; rw [if_neg h, if_neg (by simp only [BitVec.ult, bv_ofNat_toNat_of_lt (show 4704 + 8 * j + 8 < 2 ^ 64 by omega), bv_ofNat_toNat_of_lt (show 4704 + 8 * htL 0 < 2 ^ 64 by omega), decide_eq_true_eq]; omega)]],
       by ev [ag0Cp.res, u5]; exact congrArg (BitVec.ofNat 64) (by omega),
       by ev [ag0Cp.res, u6]; exact congrArg (BitVec.ofNat 64) (by omega),
       by ev [ag0Cp.res, u5, u6]; simp,
       SymState.regsPreserved rfl u _,
       memOne (by omega) fun a ha => by ev [ag0Cp.res, u6]; rw [if_neg (ha _ (by omega) (by omega))]⟩

/-! ### `extract_mids` (`SavedAt` -> chain slots, for layers 2, 1, 0) -/

shrincs_block em2Pre := symRun {} (hsC 338 8) (hsP 338) 60
shrincs_block em2Lp  := symRun { noAlias := true } (hsC 346 17) (hsP 346) 60
shrincs_block em1Pre := symRun {} (hsC 393 8) (hsP 393) 60
shrincs_block em1Lp  := symRun { noAlias := true } (hsC 401 17) (hsP 401) 60
shrincs_block em0Pre := symRun {} (hsC 446 8) (hsP 446) 60
shrincs_block em0Lp  := symRun { noAlias := true } (hsC 454 17) (hsP 454) 60

private theorem ext_mids_loop {L idx saveBuf dsSrc dstSlot : Nat} {sv : List (List Node)} {ds : List Nat}
    (hL : L < 3) (hS8 : saveBuf % 8 = 0) (hSlo : 0x70000 ≤ saveBuf) (hShi : saveBuf + 32 * htL L * htW L ≤ 0x90000)
    (hD8 : dsSrc % 8 = 0) (hDlo : 0x4a00 ≤ dsSrc) (hDhi : dsSrc + 8 * htL L ≤ 0x4e00)
    (hDst : dstSlot = slotA (1 + htChainOff L))
    (hstep : ∀ (s : MachineState) (c : Nat), c < htL L → s.pc = hsP idx →
      SavedAt s (BitVec.ofNat 64 saveBuf) L sv → DsAt s dsSrc ds (htL L) → (∀ j < htL L, ds.getD j 0 < htW L) →
      s.getReg .x5 = BitVec.ofNat 64 saveBuf → s.getReg .x6 = BitVec.ofNat 64 (dsSrc + 8 * c) →
      s.getReg .x7 = BitVec.ofNat 64 (dstSlot + 32 * c) → s.getReg .x28 = BitVec.ofNat 64 c →
      s.getReg .x29 = BitVec.ofNat 64 (htL L) → s.getReg .x30 = BitVec.ofNat 64 (htW L) →
      ∃ u, Steps signImage s 17 20 u ∧ u.pc = (if c + 1 < htL L then hsP idx else hsP (idx + 17)) ∧
        NodeAt u (BitVec.ofNat 64 (dstSlot + 32 * c)) ((sv.getD c []).getD (htW L - 1 - ds.getD c 0) 0) ∧
        u.getReg .x6 = BitVec.ofNat 64 (dsSrc + 8 * (c + 1)) ∧ u.getReg .x7 = BitVec.ofNat 64 (dstSlot + 32 * (c + 1)) ∧
        u.getReg .x28 = BitVec.ofNat 64 (c + 1) ∧
        RegsPreserved [.x6, .x7, .x10, .x11, .x12, .x13, .x28] s u ∧
        MemEqOutside [(dstSlot + 32 * c, dstSlot + 32 * c + 24)] s u) :
    ∀ k c (s : MachineState), c + k = htL L → 1 ≤ k → s.pc = hsP idx →
      SavedAt s (BitVec.ofNat 64 saveBuf) L sv → DsAt s dsSrc ds (htL L) → (∀ j < htL L, ds.getD j 0 < htW L) →
      s.getReg .x5 = BitVec.ofNat 64 saveBuf → s.getReg .x6 = BitVec.ofNat 64 (dsSrc + 8 * c) →
      s.getReg .x7 = BitVec.ofNat 64 (dstSlot + 32 * c) → s.getReg .x28 = BitVec.ofNat 64 c →
      s.getReg .x29 = BitVec.ofNat 64 (htL L) → s.getReg .x30 = BitVec.ofNat 64 (htW L) →
      ∃ t, Steps signImage s (17 * k) (20 * k) t ∧ t.pc = hsP (idx + 17) ∧
        (∀ j, c ≤ j → j < htL L → NodeAt t (BitVec.ofNat 64 (dstSlot + 32 * j)) ((sv.getD j []).getD (htW L - 1 - ds.getD j 0) 0)) ∧
        RegsPreserved [.x6, .x7, .x10, .x11, .x12, .x13, .x28] s t ∧
        MemEqOutside [(dstSlot + 32 * c, dstSlot + 32 * htL L)] s t := by
  have hoff := off_nums (l := L) (by omega)
  intro k
  induction k with
  | zero => intro _ _ _ h; omega
  | succ k ih =>
    intro c s hck _ hpc hsv hds hdsb h5 h6 h7 h28 h29 h30
    obtain ⟨u, su, pu, wnd, u6, u7, u28, ru, mu⟩ := hstep s c (by omega) hpc hsv hds hdsb h5 h6 h7 h28 h29 h30
    cases k with
    | zero =>
      rw [if_neg (by omega)] at pu
      refine ⟨u, su.of_eq (by omega) (by omega), pu, fun j h1 h2 => ?_, ru, mu.mono fun a ha => by rngat ha; rng; omega⟩
      obtain rfl : j = c := by omega
      exact wnd
    | succ k' =>
      rw [if_pos (by omega)] at pu
      have hsv' : SavedAt u (BitVec.ofNat 64 saveBuf) L sv := SavedAt.frame (by omega) mu hsv (by omega) (by rng; omega)
      have hds' : DsAt u dsSrc ds (htL L) := hds.frame mu (by omega) (by rng; omega)
      obtain ⟨t, st, pt, wt, rt, mt⟩ := ih (c + 1) u (by omega) (by omega) pu hsv' hds' hdsb
        ((ru .x5 (by decide)).trans h5) u6 u7 u28 ((ru .x29 (by decide)).trans h29) ((ru .x30 (by decide)).trans h30)
      refine ⟨t, (su.trans st).of_eq (by omega) (by omega), pt, fun j h1 h2 => ?_,
        ru.trans rt (fun _ h => h) (fun _ h => h), fun a ha => ?_⟩
      · by_cases hjc : j = c
        · subst hjc; exact node_frame mt wnd (by omega) (by rng; omega)
        · exact wt j (by omega) h2
      · rngat ha; rw [mt a (by rng; omega), mu a (by rng; omega)]

private theorem ext_mids_step {L idx saveBuf dsSrc dstSlot : Nat} {r : Result} {sv : List (List Node)} {ds : List Nat}
    (hL : L < 3) (_hin : idx + 17 ≤ CODE_ht_sign.length) (_hblk : symRun { noAlias := true } (hsC idx 17) (hsP idx) 60 = some r)
    (hS8 : saveBuf % 8 = 0) (hSlo : 0x70000 ≤ saveBuf) (hShi : saveBuf + 32 * htL L * htW L ≤ 0x90000)
    (hD8 : dsSrc % 8 = 0) (hDlo : 0x4a00 ≤ dsSrc) (hDhi : dsSrc + 8 * htL L ≤ 0x4e00)
    (hDst : dstSlot = slotA (1 + htChainOff L))
    (hs_run : ∀ (s : MachineState) (c : Nat), c < htL L → s.pc = hsP idx →
      SavedAt s (BitVec.ofNat 64 saveBuf) L sv → DsAt s dsSrc ds (htL L) → (∀ j < htL L, ds.getD j 0 < htW L) →
      s.getReg .x5 = BitVec.ofNat 64 saveBuf → s.getReg .x6 = BitVec.ofNat 64 (dsSrc + 8 * c) →
      s.getReg .x7 = BitVec.ofNat 64 (dstSlot + 32 * c) → s.getReg .x28 = BitVec.ofNat 64 c →
      s.getReg .x29 = BitVec.ofNat 64 (htL L) → s.getReg .x30 = BitVec.ofNat 64 (htW L) →
      ∃ u, Steps signImage s 17 20 u ∧ u.pc = (if c + 1 < htL L then hsP idx else hsP (idx + 17)) ∧
        NodeAt u (BitVec.ofNat 64 (dstSlot + 32 * c)) ((sv.getD c []).getD (htW L - 1 - ds.getD c 0) 0) ∧
        u.getReg .x6 = BitVec.ofNat 64 (dsSrc + 8 * (c + 1)) ∧ u.getReg .x7 = BitVec.ofNat 64 (dstSlot + 32 * (c + 1)) ∧
        u.getReg .x28 = BitVec.ofNat 64 (c + 1) ∧
        RegsPreserved [.x6, .x7, .x10, .x11, .x12, .x13, .x28] s u ∧
        MemEqOutside [(dstSlot + 32 * c, dstSlot + 32 * c + 24)] s u)
    (s : MachineState) (hpc : s.pc = hsP idx)
    (hsv : SavedAt s (BitVec.ofNat 64 saveBuf) L sv) (hds : DsAt s dsSrc ds (htL L)) (hdsb : ∀ j < htL L, ds.getD j 0 < htW L)
    (h5 : s.getReg .x5 = BitVec.ofNat 64 saveBuf) (h6 : s.getReg .x6 = BitVec.ofNat 64 dsSrc)
    (h7 : s.getReg .x7 = BitVec.ofNat 64 dstSlot) (h28 : s.getReg .x28 = 0#64)
    (h29 : s.getReg .x29 = BitVec.ofNat 64 (htL L)) (h30 : s.getReg .x30 = BitVec.ofNat 64 (htW L)) :
    ∃ t, Steps signImage s (17 * htL L) (20 * htL L) t ∧ t.pc = hsP (idx + 17) ∧
      (∀ c < htL L, NodeAt t (BitVec.ofNat 64 (dstSlot + 32 * c)) ((extractMids L sv ds).getD c 0)) ∧
      RegsPreserved [.x6, .x7, .x10, .x11, .x12, .x13, .x28] s t ∧
      MemEqOutside [(dstSlot, dstSlot + 32 * htL L)] s t := by
  have hL1 : 1 ≤ htL L := by interval_cases L <;> decide
  obtain ⟨t, st, pt, wt, rt, mt⟩ := ext_mids_loop hL hS8 hSlo hShi hD8 hDlo hDhi hDst hs_run (htL L) 0 s (by omega) hL1 hpc hsv hds hdsb
    h5 (by simpa using h6) (by simpa using h7) h28 h29 h30
  refine ⟨t, st, pt, fun c hc => ?_, rt, by simpa using mt⟩
  have heq : (extractMids L sv ds).getD c 0 = (sv.getD c []).getD (htW L - 1 - ds.getD c 0) 0 := by
    simp [extractMids, List.getD_eq_getElem?_getD, hc]
  rw [heq]; exact wt c (Nat.zero_le _) hc

theorem extMids2 {s : MachineState} {sv : List (List Node)} {ds : List Nat}
    (hpc : s.pc = hsP 338) (hsv : SavedAt s (BitVec.ofNat 64 ADDR_SAVED2) 2 sv)
    (hds : DsAt s ADDR_DS2 ds (htL 2)) (hdsb : ∀ j < htL 2, ds.getD j 0 < htW 2) :
    ∃ t, Steps signImage s 365 428 t ∧ t.pc = hsP 363 ∧
      (∀ c < htL 2, NodeAt t (BitVec.ofNat 64 (slotA (1 + htChainOff 2 + c))) ((extractMids 2 sv ds).getD c 0)) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29, .x30] s t ∧
      MemEqOutside [(slotA (1 + htChainOff 2), slotA (1 + htChainOff 2) + 32 * htL 2)] s t := by
  have hSV : ADDR_SAVED2 = 0x81000 := rfl
  have hDS : ADDR_DS2 = 0x4b00 := rfl
  have hL : htL 2 = 21 := rfl
  have hW : htW 2 = 54 := rfl
  have s0 := hs_steps 338 8 em2Pre (by decide) s hpc trivial
  set u0 := em2Pre.res.toState s
  have r0 : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30] s u0 := SymState.regsPreserved rfl s _
  have m0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hsv0 : SavedAt u0 (BitVec.ofNat 64 ADDR_SAVED2) 2 sv := SavedAt.frame (by decide) (rs := []) (fun a _ => m0 a) hsv (by decide) (by simp)
  have hds0 : DsAt u0 ADDR_DS2 ds (htL 2) := hds.frame (rs := []) (fun a _ => m0 a) (by decide) (by simp)
  obtain ⟨t, s1, pt, wt, r1, m1⟩ := ext_mids_step (L := 2) (idx := 346) (saveBuf := ADDR_SAVED2) (dsSrc := ADDR_DS2)
    (dstSlot := slotA (1 + htChainOff 2)) (by decide) (by decide) em2Lp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
    (fun u c hc pu hsvu hdsu hdsbu u5 u6 u7 u28 u29 u30 => by
      have hdc : u.getMem (BitVec.ofNat 64 (ADDR_DS2 + 8 * c)) = BitVec.ofNat 64 (ds.getD c 0) := hdsu c hc
      have hdv : ds.getD c 0 < 54 := hdsbu c hc
      have hst : 53 - ds.getD c 0 < 54 := by omega
      have hsub : (53#64 : Word) - BitVec.ofNat 64 (ds.getD c 0) = BitVec.ofNat 64 (53 - ds.getD c 0) := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; simp only [BitVec.toNat_ofNat]; omega
      have hmul : BitVec.ofNat 64 c * BitVec.ofNat 64 (htW 2) = BitVec.ofNat 64 (c * 54) := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_mul, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; rw [hW]; omega
      have esh := shlN (a := c * 54 + (53 - ds.getD c 0)) (k := 5) (by decide) (by omega)
      have aoff : ADDR_SAVED2 + (c * 54 + (53 - ds.getD c 0)) * 2 ^ 5 = ADDR_SAVED2 + 32 * (54 * c + (53 - ds.getD c 0)) := by omega
      have hnd := hsvu c hc (53 - ds.getD c 0) hst
      obtain ⟨n0, n1, n2⟩ := hnd
      simp only [bv_ofNat_add, hW] at n0 n1 n2
      have hdstV : slotA (1 + htChainOff 2) = 0x2b40 := rfl
      have hstep := hs_steps' 346 17 em2Lp (by decide) u pu (by
        ev [em2Lp.res, u5, u6, u7, u28, u29, u30, hdc, hsub, hmul, sh5, esh, aoff, hdstV]
        repeat' (first | constructor | exact ofNat_ne (by omega) (by omega) (by omega) | exact accN0 (by omega) (by omega)))
      refine ⟨_, hstep.of_eq (by simp only [em2Lp.res]) (by simp only [em2Lp.res]), ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_,
        SymState.regsPreserved rfl u _, memOne (by omega) fun a ha => ?_⟩
      · ev [em2Lp.res, u28, u29]
        by_cases h : c + 1 < htL 2
        · rw [if_pos h, if_pos (by simp only [BitVec.ult, bv_ofNat_toNat_of_lt (show c + 1 < 2 ^ 64 by omega), bv_ofNat_toNat_of_lt (show htL 2 < 2 ^ 64 by decide), decide_eq_true_eq]; exact h)]
        · rw [if_neg h, if_neg (by simp only [BitVec.ult, bv_ofNat_toNat_of_lt (show c + 1 < 2 ^ 64 by omega), bv_ofNat_toNat_of_lt (show htL 2 < 2 ^ 64 by decide), decide_eq_true_eq]; exact h)]
      · ev [em2Lp.res, u5, u6, u7, u28, u30, hdc, hsub, hmul, sh5, esh, aoff, hdstV]
        rw [if_neg (ofNat_ne (by omega) (by omega) (by omega)), if_neg (ofNat_ne (by omega) (by omega) (by omega)), if_pos trivial, n0]; rw [hW]
      · ev [em2Lp.res, u5, u6, u7, u28, u30, hdc, hsub, hmul, sh5, esh, aoff, hdstV]
        rw [if_neg (ofNat_ne (by omega) (by omega) (by omega)), if_pos trivial, n1]; rw [hW]
      · ev [em2Lp.res, u5, u6, u7, u28, u30, hdc, hsub, hmul, sh5, esh, aoff, hdstV]
        rw [if_pos trivial, n2]; rw [hW]
      · ev [em2Lp.res, u6]; exact congrArg (BitVec.ofNat 64) (by omega)
      · ev [em2Lp.res, u7]; exact congrArg (BitVec.ofNat 64) (by omega)
      · ev [em2Lp.res, u28]
      · ev [em2Lp.res, u7]
        rw [if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega))])
    u0 (by dsimp only [u0]; ev [em2Pre.res]) hsv0 hds0 hdsb
    (by dsimp only [u0]; ev [em2Pre.res]) (by dsimp only [u0]; ev [em2Pre.res])
    (by dsimp only [u0]; ev [em2Pre.res]; decide) (by dsimp only [u0]; ev [em2Pre.res])
    (by dsimp only [u0]; ev [em2Pre.res]; decide) (by dsimp only [u0]; ev [em2Pre.res]; decide)
  refine ⟨t, (s0.trans s1).of_eq (by simp only [em2Pre.res]; decide) (by simp only [em2Pre.res]; decide), pt, fun c hc => ?_,
    r0.trans r1 (by decide) (by decide), fun a ha => (m1 a ha).trans (m0 a)⟩
  have hslot : slotA (1 + htChainOff 2) + 32 * c = slotA (1 + htChainOff 2 + c) := by unfold slotA; omega
  rw [← hslot]; exact wt c hc

theorem extMids1 {s : MachineState} {sv : List (List Node)} {ds : List Nat}
    (hpc : s.pc = hsP 393) (hsv : SavedAt s (BitVec.ofNat 64 ADDR_SAVED1) 1 sv)
    (hds : DsAt s ADDR_DS1 ds (htL 1)) (hdsb : ∀ j < htL 1, ds.getD j 0 < htW 1) :
    ∃ t, Steps signImage s 382 448 t ∧ t.pc = hsP 418 ∧
      (∀ c < htL 1, NodeAt t (BitVec.ofNat 64 (slotA (1 + htChainOff 1 + c))) ((extractMids 1 sv ds).getD c 0)) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29, .x30] s t ∧
      MemEqOutside [(slotA (1 + htChainOff 1), slotA (1 + htChainOff 1) + 32 * htL 1)] s t := by
  have hSV : ADDR_SAVED1 = 0x79000 := rfl
  have hDS : ADDR_DS1 = 0x4c00 := rfl
  have hL : htL 1 = 22 := rfl
  have hW : htW 1 = 43 := rfl
  have s0 := hs_steps 393 8 em1Pre (by decide) s hpc trivial
  set u0 := em1Pre.res.toState s
  have r0 : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30] s u0 := SymState.regsPreserved rfl s _
  have m0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hsv0 : SavedAt u0 (BitVec.ofNat 64 ADDR_SAVED1) 1 sv := SavedAt.frame (by decide) (rs := []) (fun a _ => m0 a) hsv (by decide) (by simp)
  have hds0 : DsAt u0 ADDR_DS1 ds (htL 1) := hds.frame (rs := []) (fun a _ => m0 a) (by decide) (by simp)
  obtain ⟨t, s1, pt, wt, r1, m1⟩ := ext_mids_step (L := 1) (idx := 401) (saveBuf := ADDR_SAVED1) (dsSrc := ADDR_DS1)
    (dstSlot := slotA (1 + htChainOff 1)) (by decide) (by decide) em1Lp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
    (fun u c hc pu hsvu hdsu hdsbu u5 u6 u7 u28 u29 u30 => by
      have hdc : u.getMem (BitVec.ofNat 64 (ADDR_DS1 + 8 * c)) = BitVec.ofNat 64 (ds.getD c 0) := hdsu c hc
      have hdv : ds.getD c 0 < 43 := hdsbu c hc
      have hst : 42 - ds.getD c 0 < 43 := by omega
      have hsub : (42#64 : Word) - BitVec.ofNat 64 (ds.getD c 0) = BitVec.ofNat 64 (42 - ds.getD c 0) := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; simp only [BitVec.toNat_ofNat]; omega
      have hmul : BitVec.ofNat 64 c * BitVec.ofNat 64 (htW 1) = BitVec.ofNat 64 (c * 43) := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_mul, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; rw [hW]; omega
      have esh := shlN (a := c * 43 + (42 - ds.getD c 0)) (k := 5) (by decide) (by omega)
      have aoff : ADDR_SAVED1 + (c * 43 + (42 - ds.getD c 0)) * 2 ^ 5 = ADDR_SAVED1 + 32 * (43 * c + (42 - ds.getD c 0)) := by omega
      have hnd := hsvu c hc (42 - ds.getD c 0) hst
      obtain ⟨n0, n1, n2⟩ := hnd
      simp only [bv_ofNat_add, hW] at n0 n1 n2
      have hdstV : slotA (1 + htChainOff 1) = 0x2880 := rfl
      have hstep := hs_steps' 401 17 em1Lp (by decide) u pu (by
        ev [em1Lp.res, u5, u6, u7, u28, u29, u30, hdc, hsub, hmul, sh5, esh, aoff, hdstV]
        repeat' (first | constructor | exact ofNat_ne (by omega) (by omega) (by omega) | exact accN0 (by omega) (by omega)))
      refine ⟨_, hstep.of_eq (by simp only [em1Lp.res]) (by simp only [em1Lp.res]), ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_,
        SymState.regsPreserved rfl u _, memOne (by omega) fun a ha => ?_⟩
      · ev [em1Lp.res, u28, u29]
        by_cases h : c + 1 < htL 1
        · rw [if_pos h, if_pos (by simp only [BitVec.ult, bv_ofNat_toNat_of_lt (show c + 1 < 2 ^ 64 by omega), bv_ofNat_toNat_of_lt (show htL 1 < 2 ^ 64 by decide), decide_eq_true_eq]; exact h)]
        · rw [if_neg h, if_neg (by simp only [BitVec.ult, bv_ofNat_toNat_of_lt (show c + 1 < 2 ^ 64 by omega), bv_ofNat_toNat_of_lt (show htL 1 < 2 ^ 64 by decide), decide_eq_true_eq]; exact h)]
      · ev [em1Lp.res, u5, u6, u7, u28, u30, hdc, hsub, hmul, sh5, esh, aoff, hdstV]
        rw [if_neg (ofNat_ne (by omega) (by omega) (by omega)), if_neg (ofNat_ne (by omega) (by omega) (by omega)), if_pos trivial, n0]; rw [hW]
      · ev [em1Lp.res, u5, u6, u7, u28, u30, hdc, hsub, hmul, sh5, esh, aoff, hdstV]
        rw [if_neg (ofNat_ne (by omega) (by omega) (by omega)), if_pos trivial, n1]; rw [hW]
      · ev [em1Lp.res, u5, u6, u7, u28, u30, hdc, hsub, hmul, sh5, esh, aoff, hdstV]
        rw [if_pos trivial, n2]; rw [hW]
      · ev [em1Lp.res, u6]; exact congrArg (BitVec.ofNat 64) (by omega)
      · ev [em1Lp.res, u7]; exact congrArg (BitVec.ofNat 64) (by omega)
      · ev [em1Lp.res, u28]
      · ev [em1Lp.res, u7]
        rw [if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega))])
    u0 (by dsimp only [u0]; ev [em1Pre.res]) hsv0 hds0 hdsb
    (by dsimp only [u0]; ev [em1Pre.res]) (by dsimp only [u0]; ev [em1Pre.res])
    (by dsimp only [u0]; ev [em1Pre.res]; decide) (by dsimp only [u0]; ev [em1Pre.res])
    (by dsimp only [u0]; ev [em1Pre.res]; decide) (by dsimp only [u0]; ev [em1Pre.res]; decide)
  refine ⟨t, (s0.trans s1).of_eq (by simp only [em1Pre.res]; decide) (by simp only [em1Pre.res]; decide), pt, fun c hc => ?_,
    r0.trans r1 (by decide) (by decide), fun a ha => (m1 a ha).trans (m0 a)⟩
  have hslot : slotA (1 + htChainOff 1) + 32 * c = slotA (1 + htChainOff 1 + c) := by unfold slotA; omega
  rw [← hslot]; exact wt c hc

theorem extMids0 {s : MachineState} {sv : List (List Node)} {ds : List Nat}
    (hpc : s.pc = hsP 446) (hsv : SavedAt s (BitVec.ofNat 64 ADDR_SAVED0) 0 sv)
    (hds : DsAt s ADDR_DS0 ds (htL 0)) (hdsb : ∀ j < htL 0, ds.getD j 0 < htW 0) :
    ∃ t, Steps signImage s 365 428 t ∧ t.pc = hsP 471 ∧
      (∀ c < htL 0, NodeAt t (BitVec.ofNat 64 (slotA (1 + htChainOff 0 + c))) ((extractMids 0 sv ds).getD c 0)) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29, .x30] s t ∧
      MemEqOutside [(slotA (1 + htChainOff 0), slotA (1 + htChainOff 0) + 32 * htL 0)] s t := by
  have hSV : ADDR_SAVED0 = 0x70000 := rfl
  have hDS : ADDR_DS0 = 0x4d00 := rfl
  have hL : htL 0 = 21 := rfl
  have hW : htW 0 = 54 := rfl
  have s0 := hs_steps 446 8 em0Pre (by decide) s hpc trivial
  set u0 := em0Pre.res.toState s
  have r0 : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30] s u0 := SymState.regsPreserved rfl s _
  have m0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hsv0 : SavedAt u0 (BitVec.ofNat 64 ADDR_SAVED0) 0 sv := SavedAt.frame (by decide) (rs := []) (fun a _ => m0 a) hsv (by decide) (by simp)
  have hds0 : DsAt u0 ADDR_DS0 ds (htL 0) := hds.frame (rs := []) (fun a _ => m0 a) (by decide) (by simp)
  obtain ⟨t, s1, pt, wt, r1, m1⟩ := ext_mids_step (L := 0) (idx := 454) (saveBuf := ADDR_SAVED0) (dsSrc := ADDR_DS0)
    (dstSlot := slotA (1 + htChainOff 0)) (by decide) (by decide) em0Lp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
    (fun u c hc pu hsvu hdsu hdsbu u5 u6 u7 u28 u29 u30 => by
      have hdc : u.getMem (BitVec.ofNat 64 (ADDR_DS0 + 8 * c)) = BitVec.ofNat 64 (ds.getD c 0) := hdsu c hc
      have hdv : ds.getD c 0 < 54 := hdsbu c hc
      have hst : 53 - ds.getD c 0 < 54 := by omega
      have hsub : (53#64 : Word) - BitVec.ofNat 64 (ds.getD c 0) = BitVec.ofNat 64 (53 - ds.getD c 0) := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; simp only [BitVec.toNat_ofNat]; omega
      have hmul : BitVec.ofNat 64 c * BitVec.ofNat 64 (htW 0) = BitVec.ofNat 64 (c * 54) := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_mul, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; rw [hW]; omega
      have esh := shlN (a := c * 54 + (53 - ds.getD c 0)) (k := 5) (by decide) (by omega)
      have aoff : ADDR_SAVED0 + (c * 54 + (53 - ds.getD c 0)) * 2 ^ 5 = ADDR_SAVED0 + 32 * (54 * c + (53 - ds.getD c 0)) := by omega
      have hnd := hsvu c hc (53 - ds.getD c 0) hst
      obtain ⟨n0, n1, n2⟩ := hnd
      simp only [bv_ofNat_add, hW] at n0 n1 n2
      have hdstV : slotA (1 + htChainOff 0) = 0x25e0 := rfl
      have hstep := hs_steps' 454 17 em0Lp (by decide) u pu (by
        ev [em0Lp.res, u5, u6, u7, u28, u29, u30, hdc, hsub, hmul, sh5, esh, aoff, hdstV]
        repeat' (first | constructor | exact ofNat_ne (by omega) (by omega) (by omega) | exact accN0 (by omega) (by omega)))
      refine ⟨_, hstep.of_eq (by simp only [em0Lp.res]) (by simp only [em0Lp.res]), ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_,
        SymState.regsPreserved rfl u _, memOne (by omega) fun a ha => ?_⟩
      · ev [em0Lp.res, u28, u29]
        by_cases h : c + 1 < htL 0
        · rw [if_pos h, if_pos (by simp only [BitVec.ult, bv_ofNat_toNat_of_lt (show c + 1 < 2 ^ 64 by omega), bv_ofNat_toNat_of_lt (show htL 0 < 2 ^ 64 by decide), decide_eq_true_eq]; exact h)]
        · rw [if_neg h, if_neg (by simp only [BitVec.ult, bv_ofNat_toNat_of_lt (show c + 1 < 2 ^ 64 by omega), bv_ofNat_toNat_of_lt (show htL 0 < 2 ^ 64 by decide), decide_eq_true_eq]; exact h)]
      · ev [em0Lp.res, u5, u6, u7, u28, u30, hdc, hsub, hmul, sh5, esh, aoff, hdstV]
        rw [if_neg (ofNat_ne (by omega) (by omega) (by omega)), if_neg (ofNat_ne (by omega) (by omega) (by omega)), if_pos trivial, n0]; rw [hW]
      · ev [em0Lp.res, u5, u6, u7, u28, u30, hdc, hsub, hmul, sh5, esh, aoff, hdstV]
        rw [if_neg (ofNat_ne (by omega) (by omega) (by omega)), if_pos trivial, n1]; rw [hW]
      · ev [em0Lp.res, u5, u6, u7, u28, u30, hdc, hsub, hmul, sh5, esh, aoff, hdstV]
        rw [if_pos trivial, n2]; rw [hW]
      · ev [em0Lp.res, u6]; exact congrArg (BitVec.ofNat 64) (by omega)
      · ev [em0Lp.res, u7]; exact congrArg (BitVec.ofNat 64) (by omega)
      · ev [em0Lp.res, u28]
      · ev [em0Lp.res, u7]
        rw [if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega))])
    u0 (by dsimp only [u0]; ev [em0Pre.res]) hsv0 hds0 hdsb
    (by dsimp only [u0]; ev [em0Pre.res]) (by dsimp only [u0]; ev [em0Pre.res])
    (by dsimp only [u0]; ev [em0Pre.res]; decide) (by dsimp only [u0]; ev [em0Pre.res])
    (by dsimp only [u0]; ev [em0Pre.res]; decide) (by dsimp only [u0]; ev [em0Pre.res]; decide)
  refine ⟨t, (s0.trans s1).of_eq (by simp only [em0Pre.res]; decide) (by simp only [em0Pre.res]; decide), pt, fun c hc => ?_,
    r0.trans r1 (by decide) (by decide), fun a ha => (m1 a ha).trans (m0 a)⟩
  have hslot : slotA (1 + htChainOff 0) + 32 * c = slotA (1 + htChainOff 0 + c) := by unfold slotA; omega
  rw [← hslot]; exact wt c hc

/-! ### `reopen_layer` (`ld_ds` + `CODE_coefs` + `CODE_SG_ht_leaf_open`, for layers 3, 2, 1) -/

shrincs_block ro3Set := symRun {} (hsC 304 4) (hsP 304) 60
shrincs_block ro3Ld  := symRun {} (hsC 308 5) (hsP 308) 60
shrincs_block ro3Cf  := symRun {} (hsC 313 7) (hsP 313) 60
shrincs_block ro3Op  := symRun {} (hsC 321 9) (hsP 321) 60

shrincs_block ro2Set := symRun {} (hsC 364 4) (hsP 364) 60
shrincs_block ro2Ld  := symRun {} (hsC 368 5) (hsP 368) 60
shrincs_block ro2Cf  := symRun {} (hsC 373 7) (hsP 373) 60
shrincs_block ro2Op  := symRun {} (hsC 381 9) (hsP 381) 60

shrincs_block ro1Set := symRun {} (hsC 419 4) (hsP 419) 60
shrincs_block ro1Ld  := symRun {} (hsC 423 5) (hsP 423) 60
shrincs_block ro1Cf  := symRun {} (hsC 428 7) (hsP 428) 60
shrincs_block ro1Op  := symRun {} (hsC 436 9) (hsP 436) 60

private theorem hs_reopen_core {s : MachineState} {F L baseIdx dsSrc : Nat} {ds : List Nat} {seed : BitVec 128} {t3 : Scheme.Top} {gd : GoodDigest}
    (hL : L < 4) (hidx : baseIdx + 27 ≤ CODE_ht_sign.length)
    (hF8 : F % 8 = 0) (hFlo : MS_TAB_END ≤ F) (hFhi : F + 256 ≤ RO_R0)
    (hD8 : dsSrc % 8 = 0) (hDlo : 0x4a00 ≤ dsSrc) (hDhi : dsSrc + 8 * htL L ≤ 0x4e00)
    (hl : HsLocals F s gd.pos) (henv : Env s seed t3 gd)
    (hds : DsAt s dsSrc ds (htL L)) (hdsb : ∀ j, ds.getD j 0 < htW L)
    (hld : ∃ u, Steps signImage s (4 + 5 * htL L) (4 + 5 * htL L) u ∧ u.pc = hsP (baseIdx + 9) ∧
      WDigs u ds (htL L) ∧ RegsPreserved [.x5, .x6, .x7, .x28] s u ∧ MemEqOutside [(0x1260, 0x1260 + 8 * htL L)] s u)
    (hcfSet : ∀ u : MachineState, u.pc = hsP (baseIdx + 9) → u.getReg .x2 = BitVec.ofNat 64 F →
      u.getMem (BitVec.ofNat 64 (F + 152 + 8 * L)) = BitVec.ofNat 64 (htTree L gd.pos.nat) →
      u.getMem (BitVec.ofNat 64 (F + 216 + 8 * L)) = BitVec.ofNat 64 (gd.pos.leafAt L) →
      ∃ v, Steps signImage u 7 7 v ∧ v.pc = hsP (baseIdx + 16) ∧
        v.getReg .x10 = BitVec.ofNat 64 L ∧ v.getReg .x11 = BitVec.ofNat 64 (htTree L gd.pos.nat) ∧
        v.getReg .x12 = BitVec.ofNat 64 (gd.pos.leafAt L / 4) ∧ v.getReg .x13 = BitVec.ofNat 64 (htN L) ∧
        v.getReg .x14 = ADDR_COEF_A ∧ RegsPreserved [.x10, .x11, .x12, .x13, .x14] u v ∧ ∀ a, v.getMem a = u.getMem a)
    (hcallC : CallAt signImage (hsP (baseIdx + 16)) SG_PC_coefs)
    (hopSet : ∀ u : MachineState, u.pc = hsP (baseIdx + 17) → u.getReg .x2 = BitVec.ofNat 64 F →
      u.getMem (BitVec.ofNat 64 (F + 152 + 8 * L)) = BitVec.ofNat 64 (htTree L gd.pos.nat) →
      u.getMem (BitVec.ofNat 64 (F + 216 + 8 * L)) = BitVec.ofNat 64 (gd.pos.leafAt L) →
      ∃ v, Steps signImage u 9 9 v ∧ v.pc = hsP (baseIdx + 26) ∧
        v.getReg .x10 = BitVec.ofNat 64 L ∧ v.getReg .x11 = BitVec.ofNat 64 (htTree L gd.pos.nat) ∧
        v.getReg .x12 = BitVec.ofNat 64 (gd.pos.leafAt L) ∧
        v.getReg .x13 = BitVec.ofNat 64 (slotA (1 + htChainOff L)) ∧
        v.getReg .x14 = BitVec.ofNat 64 (htL L) ∧ v.getReg .x15 = BitVec.ofNat 64 (htW L - 1) ∧
        v.getReg .x16 = ADDR_COEF_A ∧ RegsPreserved [.x10, .x11, .x12, .x13, .x14, .x15, .x16] u v ∧ ∀ a, v.getMem a = u.getMem a)
    (hcallO : CallAt signImage (hsP (baseIdx + 26)) SG_PC_ht_leaf_open) :
    SimRun signImage s
      (do let co ← coefsM seed L (htTree L gd.pos.nat) (gd.pos.leafAt L / 4)
          htLeafOpenM L (htTree L gd.pos.nat) (gd.pos.leafAt L) co ds) 76000 (fun t chains cst =>
      t.pc = hsP (baseIdx + 27) ∧
      (∀ c < htL L, NodeAt t (BitVec.ofNat 64 (slotA (1 + htChainOff L + c))) (chains.getD c 0)) ∧
      RegsPreserved callerClob s t ∧
      MemEqOutside [(0x1000, 0x1060), (0x1260, 0x1310), (0x1600, 0x1780), (0x3600, 0x38d0),
        (slotA (1 + htChainOff L), slotA (1 + htChainOff L) + 32 * htL L),
        (0x4000, 0x40a0), (0x4100, 0x4228), (F - 160, F)] s t ∧
      Cost cst 82000 (htL L * (htW L - 1) + 5)) := by
  have hS : RO_R0 = 0xffe4f0 := rfl
  have hTE : MS_TAB_END = 0xe10000 := rfl
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hLbd : 21 ≤ htL L ∧ htL L ≤ 22 := by interval_cases L <;> decide
  have hlfLt : gd.pos.leafAt L < htN L := (pos_nums gd.pos hL).1
  have hgLt : gd.pos.leafAt L / 4 < nGrps L := by
    have : htN L = 4 * nGrps L := by interval_cases L <;> decide
    omega
  have hoff := off_nums hL
  obtain ⟨u0, s0, p0, wd0, r0, m0⟩ := hld
  obtain ⟨u1, s1, p1, v10, v11, v12, v13, v14, r1, m1⟩ := hcfSet u0 p0
    ((r0 .x2 (by decide)).trans hl.r2) ((fr m0 (by omega) (by rng; omega)).trans (hl.tree L hL))
    ((fr m0 (by omega) (by rng; omega)).trans (hl.lf L hL))
  obtain ⟨u2, s2, p2, ra2, r2, m2⟩ := call_step hcallC u1 p1
  have R02 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x28] s u2 :=
    (r0.trans (c := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x28]) r1 (by decide) (by decide)).trans r2 (by decide) (by decide)
  have m02 : MemEqOutside [(0x1260, 0x1260 + 8 * htL L)] s u2 := fun a ha => (m2 a).trans ((m1 a).trans (m0 a ha))
  have runC := coefs_spec fieldSG u2 p2 seed L (htTree L gd.pos.nat) (gd.pos.leafAt L / 4) ADDR_COEF_A hL hgLt (Or.inl rfl)
    ⟨by rw [R02 .x2 (by decide), hl.r2, bv_ofNat_toNat_of_lt (by omega)]; exact hF8,
     by rw [R02 .x2 (by decide), hl.r2, bv_ofNat_toNat_of_lt (by omega)]; omega,
     by rw [R02 .x2 (by decide), hl.r2, bv_ofNat_toNat_of_lt (by omega)]; omega⟩
    ((R02 .x3 (by decide)).trans hl.r3)
    (henv.frame m02 (by rng; unfold Free; simp only; omega)).seed
    ((r2 .x10 (by decide)).trans v10) ((r2 .x11 (by decide)).trans v11) ((r2 .x12 (by decide)).trans v12)
    ((r2 .x13 (by decide)).trans v13) ((r2 .x14 (by decide)).trans v14)
  refine srun (m := 75500) ((s0.trans s1).trans s2) ?_ (by omega)
  refine (SimRun.bind_flat (m₂ := 41200) runC fun u3 co kC ⟨retC, hco3, hkC⟩ _ => ?_).conseq (by omega) (fun _ _ _ h _ => h)
  have p3 : u3.pc = hsP (baseIdx + 17) := by
    rw [retC.1, ra2]; unfold hsP; rw [BitVec.add_assoc, show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add]; congr 2
  have u3_2 : u3.getReg .x2 = BitVec.ofNat 64 F := (retC.2.1 .x2 (by decide)).trans ((R02 .x2 (by decide)).trans hl.r2)
  have u3_3 : u3.getReg .x3 = 0x1000#64 := (retC.2.1 .x3 (by decide)).trans ((R02 .x3 (by decide)).trans hl.r3)
  have hsp2 : (u2.getReg .x2).toNat = F := by rw [R02 .x2 (by decide), hl.r2, bv_ofNat_toNat_of_lt (by omega)]
  have mC : MemEqOutside [(0x1000, 0x1040), (0x4000, 0x40a0), (0x4100, 0x4228), (F - 80, F)] u2 u3 := by
    simpa [stk, hsp2, ADDR_COEF_A] using retC.2.2
  obtain ⟨u4, s4, p4, w10, w11, w12, w13, w14, w15, w16, r4, m4⟩ := hopSet u3 p3 u3_2
    ((fr mC (by omega) (by rng; omega)).trans ((fr m02 (by omega) (by rng; omega)).trans (hl.tree L hL)))
    ((fr mC (by omega) (by rng; omega)).trans ((fr m02 (by omega) (by rng; omega)).trans (hl.lf L hL)))
  obtain ⟨u5, s5, p5, ra5, r5, m5⟩ := call_step hcallO u4 p4
  have R35 : RegsPreserved [.x1, .x10, .x11, .x12, .x13, .x14, .x15, .x16] u3 u5 := r4.trans r5 (by decide) (by decide)
  have m35 : ∀ a, u5.getMem a = u3.getMem a := fun a => (m5 a).trans (m4 a)
  have wd5 : WDigs u5 ds (htL L) := wdigs_frame (rs := [(0x1000, 0x1040), (0x4000, 0x40a0), (0x4100, 0x4228), (F - 80, F)])
    (fun a ha => (m35 a).trans (mC a ha)) (wdigs_frame (rs := []) (fun a _ => (m2 a).trans (m1 a)) wd0 (by omega) (by simp)) (by omega) (by rng; omega)
  have hco5 : CoefAt u5 ADDR_COEF_A co := TreeT.coef_keep (rs := []) (fun a _ => m35 a) hco3 (Or.inl rfl) (by simp)
  have runO := sg_htLeafOpen_spec u5 p5 L (htTree L gd.pos.nat) (gd.pos.leafAt L) (slotA (1 + htChainOff L)) co ds ADDR_COEF_A hL hlfLt
    (by unfold slotA; omega) (by omega) (by omega) (Or.inl rfl) hco5 hdsb wd5
    ⟨by rw [R35 .x2 (by decide), u3_2, bv_ofNat_toNat_of_lt (by omega)]; exact hF8,
     by rw [R35 .x2 (by decide), u3_2, bv_ofNat_toNat_of_lt (by omega)]; omega,
     by rw [R35 .x2 (by decide), u3_2, bv_ofNat_toNat_of_lt (by omega)]; omega⟩
    ((R35 .x3 (by decide)).trans u3_3)
    ((r5 .x10 (by decide)).trans w10) ((r5 .x11 (by decide)).trans w11) ((r5 .x12 (by decide)).trans w12)
    ((r5 .x13 (by decide)).trans w13) ((r5 .x14 (by decide)).trans w14) ((r5 .x15 (by decide)).trans w15)
    ((r5 .x16 (by decide)).trans w16)
  refine srun (m := 41100) (s4.trans s5) ?_ (by omega)
  refine runO.conseq le_rfl ?_
  rintro u6 chains kO ⟨retO, hch6, hkO⟩ _
  have hsp5 : (u5.getReg .x2).toNat = F := by rw [R35 .x2 (by decide), u3_2, bv_ofNat_toNat_of_lt (by omega)]
  have mO : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0),
      (slotA (1 + htChainOff L), slotA (1 + htChainOff L) + 32 * htL L), (F - 160, F)] u5 u6 := by
    simpa [stk, hsp5] using retO.2.2
  refine ⟨by rw [retO.1, ra5]; unfold hsP; rw [BitVec.add_assoc, show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add]; congr 2, fun c hc => ?_,
    ((R02.trans (c := callerClob) retC.2.1 (by decide) (fun _ h => h)).trans (c := callerClob) R35 (fun _ h => h) (by decide)).trans retO.2.1 (fun _ h => h) (fun _ h => h),
    fun a ha => ?_, ?_⟩
  · have hslot : slotA (1 + htChainOff L) + 32 * c = slotA (1 + htChainOff L + c) := by unfold slotA; omega
    have := hch6 c hc; rwa [hslot] at this
  · rngat ha
    rw [mO a (by rng; omega), m35, mC a (by rng; omega), m02 a (by rng; omega)]
  · exact cost_mono (cost_pre (cost_add hkC.2 (cost_pre hkO))) (by omega) (by omega)

private theorem mk_ro_ld {idx dsSrc N : Nat} {r : Result}
    (_hblk : symRun {} (hsC idx 5) (hsP idx) 60 = some r)
    (_hin : idx + 5 ≤ CODE_ht_sign.length) (hN : 1 ≤ N) (hN22 : N ≤ 22)
    (hD8 : dsSrc % 8 = 0) (hDlo : 0x4a00 ≤ dsSrc) (hDhi : dsSrc + 8 * N ≤ 0x4e00)
    {ds : List Nat}
    (hr : ∀ (s : MachineState) (j : Nat), j < N → s.pc = hsP idx →
      s.getReg .x5 = BitVec.ofNat 64 (dsSrc + 8 * j) → s.getReg .x6 = BitVec.ofNat 64 (0x1260 + 8 * j) →
      s.getReg .x7 = BitVec.ofNat 64 (0x1260 + 8 * N) →
      ∃ u, Steps signImage s 5 5 u ∧ u.pc = (if j + 1 < N then hsP idx else hsP (idx + 5)) ∧
        u.getReg .x5 = BitVec.ofNat 64 (dsSrc + 8 * (j + 1)) ∧
        u.getReg .x6 = BitVec.ofNat 64 (0x1260 + 8 * (j + 1)) ∧
        u.getMem (BitVec.ofNat 64 (0x1260 + 8 * j)) = s.getMem (BitVec.ofNat 64 (dsSrc + 8 * j)) ∧
        RegsPreserved [.x5, .x6, .x28] s u ∧ MemEqOutside [(0x1260 + 8 * j, 0x1260 + 8 * j + 8)] s u)
    {s : MachineState} (hpc : s.pc = hsP idx) (hds : DsAt s dsSrc ds N)
    (h5 : s.getReg .x5 = BitVec.ofNat 64 dsSrc) (h6 : s.getReg .x6 = BitVec.ofNat 64 0x1260)
    (h7 : s.getReg .x7 = BitVec.ofNat 64 (0x1260 + 8 * N)) :
    ∃ v, Steps signImage s (5 * N) (5 * N) v ∧ v.pc = hsP (idx + 5) ∧
      WDigs v ds N ∧ RegsPreserved [.x5, .x6, .x28] s v ∧ MemEqOutside [(0x1260, 0x1260 + 8 * N)] s v := by
  obtain ⟨v, sv, pv, wv, rv, mv⟩ := ld_words_loop hN hD8 (by decide) (by omega) (by omega) (Or.inr (by omega)) hr N 0 s (by omega) hN hpc
    (by simpa using h5) (by simpa using h6) h7
  refine ⟨v, sv, pv, fun c hc => ?_, rv, by simpa using mv⟩
  rw [ADDR_WOTS_DIGS, bv_ofNat_add]; exact (wv c (Nat.zero_le _) hc).trans (hds c hc)

theorem reopen3 {s : MachineState} {F : Nat} {ds : List Nat} {seed : BitVec 128} {t3 : Scheme.Top} {gd : GoodDigest}
    (hF8 : F % 8 = 0) (hFlo : MS_TAB_END ≤ F) (hFhi : F + 256 ≤ RO_R0) (hpc : s.pc = hsP 304)
    (hl : HsLocals F s gd.pos) (henv : Env s seed t3 gd)
    (hds : DsAt s ADDR_DS3 ds (htL 3)) (hdsb : ∀ j, ds.getD j 0 < htW 3) :
    SimRun signImage s
      (do let co ← coefsM seed 3 (htTree 3 gd.pos.nat) (gd.pos.leafAt 3 / 4)
          htLeafOpenM 3 (htTree 3 gd.pos.nat) (gd.pos.leafAt 3) co ds) 76000 (fun t chains cst =>
      t.pc = hsP 331 ∧
      (∀ c < htL 3, NodeAt t (BitVec.ofNat 64 (slotA (1 + htChainOff 3 + c))) (chains.getD c 0)) ∧
      RegsPreserved callerClob s t ∧
      MemEqOutside [(0x1000, 0x1060), (0x1260, 0x1310), (0x1600, 0x1780), (0x3600, 0x38d0),
        (slotA (1 + htChainOff 3), slotA (1 + htChainOff 3) + 32 * htL 3),
        (0x4000, 0x40a0), (0x4100, 0x4228), (F - 160, F)] s t ∧
      Cost cst 82000 (htL 3 * (htW 3 - 1) + 5)) := by
  have hS : RO_R0 = 0xffe4f0 := rfl
  have hD : ADDR_DS3 = 0x4a00 := rfl
  have hL : htL 3 = 22 := rfl
  have hN3 : htN 3 = 412 := rfl
  refine hs_reopen_core (L := 3) (baseIdx := 304) (dsSrc := ADDR_DS3) (by decide) (by decide) hF8 hFlo hFhi (by decide) (by decide) (by decide) hl henv hds hdsb ?_ ?_
    ⟨0xfd1fe0ef#32, _, CodeAt.sub codeAt_SG_ht_sign 320 1 (by decide +kernel), rfl, by decide⟩ ?_
    ⟨0x5a1000ef#32, _, CodeAt.sub codeAt_SG_ht_sign 330 1 (by decide +kernel), rfl, by decide⟩
  · have s0 := hs_steps 304 4 ro3Set (by decide) s hpc trivial
    set u0 := ro3Set.res.toState s
    have r0 : RegsPreserved [.x5, .x6, .x7] s u0 := SymState.regsPreserved rfl s _
    have m0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
    obtain ⟨v, s1, pv, wd, r1, m1⟩ := mk_ro_ld ro3Ld (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (fun u j hj pu u5 u6 u7 =>
        ⟨_, hs_steps 308 5 ro3Ld (by decide) u pu (by ev [ro3Ld.res, u5, u6]; exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩),
         by ev [ro3Ld.res, u6, u7]; by_cases h : j + 1 < htL 3 <;> [rw [if_pos h, if_pos (by simp only [BitVec.ult, bv_ofNat_toNat_of_lt (show 4704 + 8 * j + 8 < 2 ^ 64 by omega), bv_ofNat_toNat_of_lt (show 4704 + 8 * htL 3 < 2 ^ 64 by omega), decide_eq_true_eq]; omega)]; rw [if_neg h, if_neg (by simp only [BitVec.ult, bv_ofNat_toNat_of_lt (show 4704 + 8 * j + 8 < 2 ^ 64 by omega), bv_ofNat_toNat_of_lt (show 4704 + 8 * htL 3 < 2 ^ 64 by omega), decide_eq_true_eq]; omega)]],
         by ev [ro3Ld.res, u5]; exact congrArg (BitVec.ofNat 64) (by omega),
         by ev [ro3Ld.res, u6]; exact congrArg (BitVec.ofNat 64) (by omega),
         by ev [ro3Ld.res, u5, u6]; simp,
         SymState.regsPreserved rfl u _, memOne (by omega) fun a ha => by ev [ro3Ld.res, u6]; rw [if_neg (ha _ (by omega) (by omega))]⟩)
      (by dsimp only [u0]; ev [ro3Set.res]) (hds.frame (rs := []) (fun a _ => m0 a) (by decide) (by simp))
      (by dsimp only [u0]; ev [ro3Set.res]) (by dsimp only [u0]; ev [ro3Set.res, hl.r3]) (by dsimp only [u0]; ev [ro3Set.res, hl.r3]; decide)
    exact ⟨v, (s0.trans s1).of_eq (by simp only [ro3Set.res]) (by simp only [ro3Set.res]), pv, wd, r0.trans r1 (by decide) (by decide), fun a ha => (m1 a ha).trans (m0 a)⟩
  · intro u pu u2 utr ulf
    have esh2 : BitVec.ofNat 64 (gd.pos.leafAt 3) >>> 2 = BitVec.ofNat 64 (gd.pos.leafAt 3 / 4) := bv_shr_ofNat_eq _ 2 (by have := (pos_nums gd.pos (l := 3) (by decide)).1; omega)
    exact ⟨_, hs_steps 313 7 ro3Cf (by decide) u pu (by ev [ro3Cf.res, u2]; exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩),
      by ev [ro3Cf.res], by ev [ro3Cf.res], by ev [ro3Cf.res, u2]; simpa using utr,
      by ev [ro3Cf.res, u2, sh2]; rw [show BitVec.ofNat 64 (F + 240) = BitVec.ofNat 64 (F + 216 + 8 * 3) from rfl, ulf]; exact esh2,
      by ev [ro3Cf.res]; decide, by ev [ro3Cf.res], SymState.regsPreserved rfl u _, SymState.memEq_of_nil rfl u _⟩
  · intro u pu u2 utr ulf
    exact ⟨_, hs_steps 321 9 ro3Op (by decide) u pu (by ev [ro3Op.res, u2]; exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩),
      by ev [ro3Op.res], by ev [ro3Op.res], by ev [ro3Op.res, u2]; simpa using utr, by ev [ro3Op.res, u2]; simpa using ulf,
      by ev [ro3Op.res]; decide, by ev [ro3Op.res]; decide, by ev [ro3Op.res]; decide, by ev [ro3Op.res],
      SymState.regsPreserved rfl u _, SymState.memEq_of_nil rfl u _⟩

theorem reopen2 {s : MachineState} {F : Nat} {ds : List Nat} {seed : BitVec 128} {t3 : Scheme.Top} {gd : GoodDigest}
    (hF8 : F % 8 = 0) (hFlo : MS_TAB_END ≤ F) (hFhi : F + 256 ≤ RO_R0) (hpc : s.pc = hsP 364)
    (hl : HsLocals F s gd.pos) (henv : Env s seed t3 gd)
    (hds : DsAt s ADDR_DS2 ds (htL 2)) (hdsb : ∀ j, ds.getD j 0 < htW 2) :
    SimRun signImage s
      (do let co ← coefsM seed 2 (htTree 2 gd.pos.nat) (gd.pos.leafAt 2 / 4)
          htLeafOpenM 2 (htTree 2 gd.pos.nat) (gd.pos.leafAt 2) co ds) 76000 (fun t chains cst =>
      t.pc = hsP 391 ∧
      (∀ c < htL 2, NodeAt t (BitVec.ofNat 64 (slotA (1 + htChainOff 2 + c))) (chains.getD c 0)) ∧
      RegsPreserved callerClob s t ∧
      MemEqOutside [(0x1000, 0x1060), (0x1260, 0x1310), (0x1600, 0x1780), (0x3600, 0x38d0),
        (slotA (1 + htChainOff 2), slotA (1 + htChainOff 2) + 32 * htL 2),
        (0x4000, 0x40a0), (0x4100, 0x4228), (F - 160, F)] s t ∧
      Cost cst 82000 (htL 2 * (htW 2 - 1) + 5)) := by
  have hS : RO_R0 = 0xffe4f0 := rfl
  have hD : ADDR_DS2 = 0x4b00 := rfl
  have hL : htL 2 = 21 := rfl
  have hN2 : htN 2 = 512 := rfl
  refine hs_reopen_core (L := 2) (baseIdx := 364) (dsSrc := ADDR_DS2) (by decide) (by decide) hF8 hFlo hFhi (by decide) (by decide) (by decide) hl henv hds hdsb ?_ ?_
    ⟨0xee1fe0ef#32, _, CodeAt.sub codeAt_SG_ht_sign 380 1 (by decide +kernel), rfl, by decide⟩ ?_
    ⟨0x4b1000ef#32, _, CodeAt.sub codeAt_SG_ht_sign 390 1 (by decide +kernel), rfl, by decide⟩
  · have s0 := hs_steps 364 4 ro2Set (by decide) s hpc trivial
    set u0 := ro2Set.res.toState s
    have r0 : RegsPreserved [.x5, .x6, .x7] s u0 := SymState.regsPreserved rfl s _
    have m0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
    obtain ⟨v, s1, pv, wd, r1, m1⟩ := mk_ro_ld ro2Ld (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (fun u j hj pu u5 u6 u7 =>
        ⟨_, hs_steps 368 5 ro2Ld (by decide) u pu (by ev [ro2Ld.res, u5, u6]; exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩),
         by ev [ro2Ld.res, u6, u7]; by_cases h : j + 1 < htL 2 <;> [rw [if_pos h, if_pos (by simp only [BitVec.ult, bv_ofNat_toNat_of_lt (show 4704 + 8 * j + 8 < 2 ^ 64 by omega), bv_ofNat_toNat_of_lt (show 4704 + 8 * htL 2 < 2 ^ 64 by omega), decide_eq_true_eq]; omega)]; rw [if_neg h, if_neg (by simp only [BitVec.ult, bv_ofNat_toNat_of_lt (show 4704 + 8 * j + 8 < 2 ^ 64 by omega), bv_ofNat_toNat_of_lt (show 4704 + 8 * htL 2 < 2 ^ 64 by omega), decide_eq_true_eq]; omega)]],
         by ev [ro2Ld.res, u5]; exact congrArg (BitVec.ofNat 64) (by omega),
         by ev [ro2Ld.res, u6]; exact congrArg (BitVec.ofNat 64) (by omega),
         by ev [ro2Ld.res, u5, u6]; simp,
         SymState.regsPreserved rfl u _, memOne (by omega) fun a ha => by ev [ro2Ld.res, u6]; rw [if_neg (ha _ (by omega) (by omega))]⟩)
      (by dsimp only [u0]; ev [ro2Set.res]) (hds.frame (rs := []) (fun a _ => m0 a) (by decide) (by simp))
      (by dsimp only [u0]; ev [ro2Set.res]) (by dsimp only [u0]; ev [ro2Set.res, hl.r3]) (by dsimp only [u0]; ev [ro2Set.res, hl.r3]; decide)
    exact ⟨v, (s0.trans s1).of_eq (by simp only [ro2Set.res]) (by simp only [ro2Set.res]), pv, wd, r0.trans r1 (by decide) (by decide), fun a ha => (m1 a ha).trans (m0 a)⟩
  · intro u pu u2 utr ulf
    have esh2 : BitVec.ofNat 64 (gd.pos.leafAt 2) >>> 2 = BitVec.ofNat 64 (gd.pos.leafAt 2 / 4) := bv_shr_ofNat_eq _ 2 (by have := (pos_nums gd.pos (l := 2) (by decide)).1; omega)
    exact ⟨_, hs_steps 373 7 ro2Cf (by decide) u pu (by ev [ro2Cf.res, u2]; exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩),
      by ev [ro2Cf.res], by ev [ro2Cf.res], by ev [ro2Cf.res, u2]; simpa using utr,
      by ev [ro2Cf.res, u2, sh2]; rw [show BitVec.ofNat 64 (F + 232) = BitVec.ofNat 64 (F + 216 + 8 * 2) from rfl, ulf]; exact esh2,
      by ev [ro2Cf.res]; decide, by ev [ro2Cf.res], SymState.regsPreserved rfl u _, SymState.memEq_of_nil rfl u _⟩
  · intro u pu u2 utr ulf
    exact ⟨_, hs_steps 381 9 ro2Op (by decide) u pu (by ev [ro2Op.res, u2]; exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩),
      by ev [ro2Op.res], by ev [ro2Op.res], by ev [ro2Op.res, u2]; simpa using utr, by ev [ro2Op.res, u2]; simpa using ulf,
      by ev [ro2Op.res]; decide, by ev [ro2Op.res]; decide, by ev [ro2Op.res]; decide, by ev [ro2Op.res],
      SymState.regsPreserved rfl u _, SymState.memEq_of_nil rfl u _⟩

theorem reopen1 {s : MachineState} {F : Nat} {ds : List Nat} {seed : BitVec 128} {t3 : Scheme.Top} {gd : GoodDigest}
    (hF8 : F % 8 = 0) (hFlo : MS_TAB_END ≤ F) (hFhi : F + 256 ≤ RO_R0) (hpc : s.pc = hsP 419)
    (hl : HsLocals F s gd.pos) (henv : Env s seed t3 gd)
    (hds : DsAt s ADDR_DS1 ds (htL 1)) (hdsb : ∀ j, ds.getD j 0 < htW 1) :
    SimRun signImage s
      (do let co ← coefsM seed 1 (htTree 1 gd.pos.nat) (gd.pos.leafAt 1 / 4)
          htLeafOpenM 1 (htTree 1 gd.pos.nat) (gd.pos.leafAt 1) co ds) 76000 (fun t chains cst =>
      t.pc = hsP 446 ∧
      (∀ c < htL 1, NodeAt t (BitVec.ofNat 64 (slotA (1 + htChainOff 1 + c))) (chains.getD c 0)) ∧
      RegsPreserved callerClob s t ∧
      MemEqOutside [(0x1000, 0x1060), (0x1260, 0x1310), (0x1600, 0x1780), (0x3600, 0x38d0),
        (slotA (1 + htChainOff 1), slotA (1 + htChainOff 1) + 32 * htL 1),
        (0x4000, 0x40a0), (0x4100, 0x4228), (F - 160, F)] s t ∧
      Cost cst 82000 (htL 1 * (htW 1 - 1) + 5)) := by
  have hS : RO_R0 = 0xffe4f0 := rfl
  have hD : ADDR_DS1 = 0x4c00 := rfl
  have hL : htL 1 = 22 := rfl
  have hN1 : htN 1 = 992 := rfl
  refine hs_reopen_core (L := 1) (baseIdx := 419) (dsSrc := ADDR_DS1) (by decide) (by decide) hF8 hFlo hFhi (by decide) (by decide) (by decide) hl henv hds hdsb ?_ ?_
    ⟨0xe05fe0ef#32, _, CodeAt.sub codeAt_SG_ht_sign 435 1 (by decide +kernel), rfl, by decide⟩ ?_
    ⟨0x3d5000ef#32, _, CodeAt.sub codeAt_SG_ht_sign 445 1 (by decide +kernel), rfl, by decide⟩
  · have s0 := hs_steps 419 4 ro1Set (by decide) s hpc trivial
    set u0 := ro1Set.res.toState s
    have r0 : RegsPreserved [.x5, .x6, .x7] s u0 := SymState.regsPreserved rfl s _
    have m0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
    obtain ⟨v, s1, pv, wd, r1, m1⟩ := mk_ro_ld ro1Ld (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (fun u j hj pu u5 u6 u7 =>
        ⟨_, hs_steps 423 5 ro1Ld (by decide) u pu (by ev [ro1Ld.res, u5, u6]; exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩),
         by ev [ro1Ld.res, u6, u7]; by_cases h : j + 1 < htL 1 <;> [rw [if_pos h, if_pos (by simp only [BitVec.ult, bv_ofNat_toNat_of_lt (show 4704 + 8 * j + 8 < 2 ^ 64 by omega), bv_ofNat_toNat_of_lt (show 4704 + 8 * htL 1 < 2 ^ 64 by omega), decide_eq_true_eq]; omega)]; rw [if_neg h, if_neg (by simp only [BitVec.ult, bv_ofNat_toNat_of_lt (show 4704 + 8 * j + 8 < 2 ^ 64 by omega), bv_ofNat_toNat_of_lt (show 4704 + 8 * htL 1 < 2 ^ 64 by omega), decide_eq_true_eq]; omega)]],
         by ev [ro1Ld.res, u5]; exact congrArg (BitVec.ofNat 64) (by omega),
         by ev [ro1Ld.res, u6]; exact congrArg (BitVec.ofNat 64) (by omega),
         by ev [ro1Ld.res, u5, u6]; simp,
         SymState.regsPreserved rfl u _, memOne (by omega) fun a ha => by ev [ro1Ld.res, u6]; rw [if_neg (ha _ (by omega) (by omega))]⟩)
      (by dsimp only [u0]; ev [ro1Set.res]) (hds.frame (rs := []) (fun a _ => m0 a) (by decide) (by simp))
      (by dsimp only [u0]; ev [ro1Set.res]) (by dsimp only [u0]; ev [ro1Set.res, hl.r3]) (by dsimp only [u0]; ev [ro1Set.res, hl.r3]; decide)
    exact ⟨v, (s0.trans s1).of_eq (by simp only [ro1Set.res]) (by simp only [ro1Set.res]), pv, wd, r0.trans r1 (by decide) (by decide), fun a ha => (m1 a ha).trans (m0 a)⟩
  · intro u pu u2 utr ulf
    have esh2 : BitVec.ofNat 64 (gd.pos.leafAt 1) >>> 2 = BitVec.ofNat 64 (gd.pos.leafAt 1 / 4) := bv_shr_ofNat_eq _ 2 (by have := (pos_nums gd.pos (l := 1) (by decide)).1; omega)
    exact ⟨_, hs_steps 428 7 ro1Cf (by decide) u pu (by ev [ro1Cf.res, u2]; exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩),
      by ev [ro1Cf.res], by ev [ro1Cf.res], by ev [ro1Cf.res, u2]; simpa using utr,
      by ev [ro1Cf.res, u2, sh2]; rw [show BitVec.ofNat 64 (F + 224) = BitVec.ofNat 64 (F + 216 + 8 * 1) from rfl, ulf]; exact esh2,
      by ev [ro1Cf.res]; decide, by ev [ro1Cf.res], SymState.regsPreserved rfl u _, SymState.memEq_of_nil rfl u _⟩
  · intro u pu u2 utr ulf
    exact ⟨_, hs_steps 436 9 ro1Op (by decide) u pu (by ev [ro1Op.res, u2]; exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩),
      by ev [ro1Op.res], by ev [ro1Op.res], by ev [ro1Op.res, u2]; simpa using utr, by ev [ro1Op.res, u2]; simpa using ulf,
      by ev [ro1Op.res]; decide, by ev [ro1Op.res]; decide, by ev [ro1Op.res]; decide, by ev [ro1Op.res],
      SymState.regsPreserved rfl u _, SymState.memEq_of_nil rfl u _⟩

end ShrincsGolfCandidate.S2769.Machine.HtS
