import ShrincsGolfCandidate.Match.Machine.HtSignStep
import ShrincsGolfCandidate.Match.Machine.HtSignPath

/-! # Top-down tree & FTS stages of `ht_sign`: `T2` (c2 cache), `T1` (c1 cache), `T0`, and `FTS` -/

namespace ShrincsGolfCandidate.S2769.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.TreeT (call_step)

set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

/-- Registers clobbered inside `CODE_ht_sign` (all caller-saved + callee-saved saved by `CODE_save`, preserving `x0, x2, x3, x4`). -/
def hsClob : List Reg := callerClob ++ [.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]

theorem pos_nat_lt (p : HTPos) : p.nat < 2 ^ 40 := by
  have h0 := p.lf0.isLt; have h1 := p.lf1.isLt; have h2 := p.lf2.isLt; have h3 := p.lf3.isLt
  simp only [htN] at h0 h1 h2 h3
  unfold HTPos.nat; omega

theorem htTree_lt (l : Nat) (p : HTPos) : htTree l p.nat < 2 ^ 64 :=
  lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans (pos_nat_lt p) (by decide))

/-! ### Framing for `UBAt`/`UBFAt` and equational lemmas for `againU`, `decodeHWotsTarget`, `PairAt` -/

theorem ub_frame {rs : List (Nat × Nat)} {s t : MachineState} {l tr lf cr : Nat} {m : Word}
    (hm : MemEqOutside rs s t) (h : UBAt s l tr lf cr m)
    (hr : ∀ rng ∈ rs, rng.2 ≤ ADDR_UB ∨ ADDR_UB + 0xb8 ≤ rng.1) : UBAt t l tr lf cr m := by
  have hU : ADDR_UB = 0x4900 := rfl
  have f : ∀ k, k < 0xb8 → t.getMem (ubA k) = s.getMem (ubA k) := fun k hk => by
    unfold ubA; exact fr hm (by omega) fun r hrm => by have := hr r hrm; omega
  exact ⟨(f 0 (by decide)).trans h.hdr, (f 8 (by decide)).trans h.tree, (f 48 (by decide)).trans h.z0,
    (f 56 (by decide)).trans h.z1, (f 96 (by decide)).trans h.carry, (f 104 (by decide)).trans h.row,
    (f 112 (by decide)).trans h.offers, (f 120 (by decide)).trans h.refused, (f 144 (by decide)).trans h.state⟩

theorem ubf_frame {rs : List (Nat × Nat)} {s t : MachineState} {tr lf cr : Nat} {m : Word}
    (hm : MemEqOutside rs s t) (h : UBFAt s tr lf cr m)
    (hr : ∀ rng ∈ rs, rng.2 ≤ ADDR_UB ∨ ADDR_UB + 0xb8 ≤ rng.1) : UBFAt t tr lf cr m := by
  have hU : ADDR_UB = 0x4900 := rfl
  have f : ∀ k, k < 0xb8 → t.getMem (ubA k) = s.getMem (ubA k) := fun k hk => by
    unfold ubA; exact fr hm (by omega) fun r hrm => by have := hr r hrm; omega
  exact ⟨(f 0 (by decide)).trans h.hdr, (f 8 (by decide)).trans h.tree, (f 48 (by decide)).trans h.z0,
    (f 56 (by decide)).trans h.z1, (f 96 (by decide)).trans h.carry, (f 104 (by decide)).trans h.row,
    (f 112 (by decide)).trans h.offers, (f 120 (by decide)).trans h.refused, (f 144 (by decide)).trans h.state⟩

theorem decodeHWotsTarget_lt {l cr : Nat} {a : BitVec 256} (hl : l < 4) (c : Nat) :
    ((decodeHWotsTarget l cr a).getD []).getD c 0 < htW l := by
  have hpos : 0 < htW l := by interval_cases l <;> decide
  have hNpos : 0 < N_HTX l := by interval_cases l <;> decide
  unfold decodeHWotsTarget decodeHWots
  dsimp only
  by_cases hlt : hWotsX a < K_HIT_144 * htCarryT l * N_HTX l
  · rw [if_pos hlt]
    dsimp only
    by_cases hcr : hWotsX a / N_HTX l % htCarryT l = cr
    · rw [if_pos hcr]
      simp only [Option.getD_some, List.getD_eq_getElem?_getD]
      have hok := unrankWots_ok hl (Nat.mod_lt (hWotsX a) hNpos)
      rcases lt_or_ge c (unrankWots l (hWotsX a % N_HTX l)).length with hc | hc
      · rw [List.getElem?_eq_getElem hc]; exact hok.2.1 _ (List.getElem_mem hc)
      · rw [List.getElem?_eq_none hc]; exact hpos
    · rw [if_neg hcr]; simp [List.getD_eq_getElem?_getD, hpos]
  · rw [if_neg hlt]; simp [List.getD_eq_getElem?_getD, hpos]

theorem pairAt_children {s : MachineState} {heap : Word} {l : Nat} {p : VT × VT} (hl : l < 4)
    (hp : PairAt s heap (htShape l) p) :
    NodeAt s (heap + 64#64) p.1.val ∧ NodeAt s (heap + 96#64) p.2.val ∧ InMerkle p.1.val ∧ InMerkle p.2.val := by
  interval_cases l <;>
    (obtain ⟨hf, h1, h2⟩ := hp; obtain ⟨hf1, hf2⟩ := hf
     exact ⟨vt_val h1, vt_val h2, fit_val hf1, fit_val hf2⟩)

theorem signTreeS_againU (seed : BitVec 128) (p : HTPos) (l : Nat) (auth0Up : Node) :
    signTreeS (againU fullUP) seed p l auth0Up =
      (do
        let cr := (auth0Strip (l + 1) auth0Up).2
        let t ← htTreeU fullUP seed l (htTree l p.nat) (p.leafAt l) (htTree (l + 1) p.nat) (p.leafAt (l + 1)) cr
        match t.top with
        | none => pure (.inl (l + 1))
        | some (q, a) => do
            let _ ← hQuery (wireHWots (l + 1) (htTree (l + 1) p.nat) (p.leafAt (l + 1)) 0 q.1.val q.2.val)
            pure (.inr ⟨q, some t.saved, (decodeHWotsTarget (l + 1) cr a).getD []⟩)) := by
  unfold signTreeS htTreeU againU
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun lv => bind_congr fun t => ?_
  cases t with
  | none => simp only [pure_bind]
  | some qa => rcases qa with ⟨q, a⟩; simp only [bind_assoc, pure_bind, upCtx, if_true]

theorem ftsOfferU_againU (seed : BitVec 128) (gd : GoodDigest) (sib : Node) :
    ftsOfferU (againU fullUP) seed gd sib =
      (do
        match ← ftsOfferU fullUP seed gd sib with
        | none => pure none
        | some (f, d0) => do
            let _ ← hQuery (wireHWots 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) 0 f.top.1 f.top.2)
            pure (some (f, d0))) := by
  unfold ftsOfferU againU
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun r => bind_congr fun t => ?_
  cases t with
  | none => simp only [Option.map_none, pure_bind]
  | some qa => rcases qa with ⟨q, a⟩; simp only [Option.map_some, bind_assoc, pure_bind, upCtx, if_true, nodesOf]

/-! ### Deduplicated RAM cache invariants `RamCache2` and `RamCache1` -/

private abbrev dfltTC : TreeCache := ⟨(.low 0 0, .low 0 0), []⟩

private theorem beq_false_ne {α : Type} [BEq α] [LawfulBEq α] {x y : α} (h : x ≠ y) : (x == y) = false := by
  cases hb : (x == y)
  · rfl
  · exact absurd (eq_of_beq hb) h

theorem lookup_eq_some_of_idx {α β : Type} [BEq α] [LawfulBEq α] (d : α × β) :
    ∀ (xs : List (α × β)) (idx : Nat) (k : α),
      idx < xs.length →
      (∀ j < idx, (xs.getD j d).1 ≠ k) →
      (xs.getD idx d).1 = k →
      xs.lookup k = some (xs.getD idx d).2
  | [], idx, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | (a, b) :: xs, 0, k, _, _, heq => by
      simp only [List.getD_cons_zero] at heq ⊢
      subst heq; simp [List.lookup]
  | (a, b) :: xs, idx + 1, k, h, hne, heq => by
      have h0 : a ≠ k := hne 0 (Nat.zero_lt_succ idx)
      simp only [List.lookup, beq_false_ne (Ne.symm h0)]
      exact lookup_eq_some_of_idx d xs idx k (Nat.lt_of_succ_lt_succ h)
        (fun j hj => hne (j + 1) (Nat.succ_lt_succ hj)) heq

theorem lookup_eq_none_of_all_ne {α β : Type} [BEq α] [LawfulBEq α] (d : α × β) :
    ∀ (xs : List (α × β)) (k : α),
      (∀ j < xs.length, (xs.getD j d).1 ≠ k) →
      xs.lookup k = none
  | [], _, _ => rfl
  | (a, b) :: xs, k, hne => by
      have h0 : a ≠ k := hne 0 (Nat.zero_lt_succ _)
      simp only [List.lookup, beq_false_ne (Ne.symm h0)]
      exact lookup_eq_none_of_all_ne d xs k (fun j hj => hne (j + 1) (Nat.succ_lt_succ hj))

theorem lookup_append_fresh {α β : Type} [DecidableEq α] [BEq α] [LawfulBEq α] :
    ∀ (xs : List (α × β)) (k : α) (v : β) (q : α),
      xs.lookup k = none →
      (xs ++ [(k, v)]).lookup q = ((k, v) :: xs).lookup q
  | [], _, _, _, _ => rfl
  | (a, b) :: xs, k, v, q, hnone => by
      have hka : k ≠ a := by intro heq; subst heq; simp [List.lookup] at hnone
      have hxs : xs.lookup k = none := by
        simpa [List.lookup, beq_false_ne hka] using hnone
      by_cases hqk : q = k
      · subst hqk
        simp only [List.cons_append, List.lookup, beq_self_eq_true, beq_false_ne hka]
        have := lookup_append_fresh xs q v q hxs
        simpa [List.lookup] using this
      · simp only [List.cons_append, List.lookup, beq_false_ne hqk]
        by_cases hqa : q = a
        · subst hqa; simp
        · simp only [beq_false_ne hqa]
          have := lookup_append_fresh xs k v q hxs
          simpa [List.lookup, beq_false_ne hqk] using this

theorem lookup_cons_hit {α β : Type} [DecidableEq α] [BEq α] [LawfulBEq α]
    (xs : List (α × β)) (k : α) (v : β) (hlk : xs.lookup k = some v) (q : α) :
    ((k, v) :: xs).lookup q = xs.lookup q := by
  by_cases hqk : q = k
  · subst hqk; simp [List.lookup, hlk]
  · simp [List.lookup, beq_false_ne hqk]

theorem key1_inj {a1 b1 a2 b2 : Nat} (hb1 : b1 < 512) (hb2 : b2 < 512)
    (h : a1 * 2 ^ 9 + b1 = a2 * 2 ^ 9 + b2) : a1 = a2 ∧ b1 = b2 := by omega

theorem key1_or {a b : Nat} (ha : a < 412) (hb : b < 512) :
    BitVec.ofNat 64 a <<< 9 ||| BitVec.ofNat 64 b = BitVec.ofNat 64 (a * 2 ^ 9 + b) := by
  rw [BitVec.or_comm, bv_or_shift_eq_add (by omega) (by decide) (by omega)]; congr 1; omega

/-- Deduplicated RAM cache of succeeded layer-2 trees (`ADDR_C2`, up to `cap ≤ REJ_CAP + 1 = 26` entries). -/
structure RamCache2 (s : MachineState) (cap : Nat) (ram c2 : List (Nat × TreeCache)) : Prop where
  len : ram.length ≤ cap
  cap26 : cap ≤ REJ_CAP + 1
  nodup : ∀ i j, i < ram.length → j < ram.length → i ≠ j →
    (ram.getD i (0, dfltTC)).1 ≠ (ram.getD j (0, dfltTC)).1
  lk : ∀ k, ram.lookup k = c2.lookup k
  cnt : s.getMem (BitVec.ofNat 64 ADDR_C2_CNT) = BitVec.ofNat 64 ram.length
  ent : ∀ idx < ram.length,
    let e := ram.getD idx (0, dfltTC)
    let base := ADDR_C2 + idx * C2_STRIDE
    e.1 < htN 3 ∧
    (∀ c, e.2.dsUp.getD c 0 < htW 3) ∧
    s.getMem (BitVec.ofNat 64 base) = BitVec.ofNat 64 e.1 ∧
    DsAt s (base + 8) e.2.dsUp (htL 3) ∧
    CompactPairAt s (BitVec.ofNat 64 base) 2 e.2.pair

/-- Deduplicated RAM cache of succeeded layer-1 trees (`ADDR_C1`, up to `cap ≤ REJ_CAP + 1 = 26` entries). -/
structure RamCache1 (s : MachineState) (cap : Nat) (ram c1 : List ((Nat × Nat) × TreeCache)) : Prop where
  len : ram.length ≤ cap
  cap26 : cap ≤ REJ_CAP + 1
  nodup : ∀ i j, i < ram.length → j < ram.length → i ≠ j →
    (ram.getD i ((0, 0), dfltTC)).1 ≠ (ram.getD j ((0, 0), dfltTC)).1
  lk : ∀ k, ram.lookup k = c1.lookup k
  cnt : s.getMem (BitVec.ofNat 64 ADDR_C1_CNT) = BitVec.ofNat 64 ram.length
  ent : ∀ idx < ram.length,
    let e := ram.getD idx ((0, 0), dfltTC)
    let base := ADDR_C1 + idx * C1_STRIDE
    e.1.1 < htN 3 ∧ e.1.2 < htN 2 ∧
    (∀ c, e.2.dsUp.getD c 0 < htW 2) ∧
    s.getMem (BitVec.ofNat 64 base) = BitVec.ofNat 64 (e.1.1 * 2 ^ 9 + e.1.2) ∧
    DsAt s (base + 8) e.2.dsUp (htL 2) ∧
    CompactPairAt s (BitVec.ofNat 64 base) 1 e.2.pair

theorem RamCache2.frame {rs : List (Nat × Nat)} {s t : MachineState} {cap : Nat} {ram c2 : List (Nat × TreeCache)}
    (hm : MemEqOutside rs s t) (h : RamCache2 s cap ram c2)
    (hcnt : ∀ rng ∈ rs, rng.2 ≤ ADDR_C2_CNT ∨ ADDR_C2_CNT + 8 ≤ rng.1)
    (harr : ∀ rng ∈ rs, rng.2 ≤ ADDR_C2 ∨ ADDR_C2 + 26 * C2_STRIDE ≤ rng.1) :
    RamCache2 t cap ram c2 := by
  have hlen : ram.length ≤ 26 := by have := h.len; have := h.cap26; unfold REJ_CAP at *; omega
  have hA : ADDR_C2 = 0xe11000 := rfl
  have hS : C2_STRIDE = 0x5100 := rfl
  have hT : tip0 2 = 512 := rfl
  have hL3 : htL 3 = 22 := rfl
  have hL : htL 3 = 22 := rfl
  refine ⟨h.len, h.cap26, h.nodup, h.lk,
    (fr hm (by decide) fun r hrm => by have := hcnt r hrm; unfold ADDR_C2_CNT at *; omega).trans h.cnt,
    fun idx hidx => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.ent idx hidx
  have hbase : ADDR_C2 + idx * C2_STRIDE + 256 + 40 * tip0 2 ≤ ADDR_C2 + 26 * C2_STRIDE := by
    have : (idx + 1) * C2_STRIDE ≤ 26 * C2_STRIDE := Nat.mul_le_mul_right C2_STRIDE (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hge : ADDR_C2 ≤ ADDR_C2 + idx * C2_STRIDE := Nat.le_add_right ..
  refine ⟨h1, h2,
    (fr hm (by omega) fun r hrm => by have := harr r hrm; omega).trans h3,
    h4.frame hm (by omega) fun r hrm => by have := harr r hrm; omega,
    h5.frame (by decide) (by omega) hm fun r hrm => by have := harr r hrm; omega⟩

theorem RamCache1.frame {rs : List (Nat × Nat)} {s t : MachineState} {cap : Nat} {ram c1 : List ((Nat × Nat) × TreeCache)}
    (hm : MemEqOutside rs s t) (h : RamCache1 s cap ram c1)
    (hcnt : ∀ rng ∈ rs, rng.2 ≤ ADDR_C1_CNT ∨ ADDR_C1_CNT + 8 ≤ rng.1)
    (harr : ∀ rng ∈ rs, rng.2 ≤ ADDR_C1 ∨ ADDR_C1 + 26 * C1_STRIDE ≤ rng.1) :
    RamCache1 t cap ram c1 := by
  have hlen : ram.length ≤ 26 := by have := h.len; have := h.cap26; unfold REJ_CAP at *; omega
  have hA : ADDR_C1 = 0xe95000 := rfl
  have hS : C1_STRIDE = 0xa100 := rfl
  have hT : tip0 1 = 992 := rfl
  have hL2 : htL 2 = 21 := rfl
  have hL : htL 2 = 21 := rfl
  refine ⟨h.len, h.cap26, h.nodup, h.lk,
    (fr hm (by decide) fun r hrm => by have := hcnt r hrm; unfold ADDR_C1_CNT at *; omega).trans h.cnt,
    fun idx hidx => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.ent idx hidx
  have hbase : ADDR_C1 + idx * C1_STRIDE + 256 + 40 * tip0 1 ≤ ADDR_C1 + 26 * C1_STRIDE := by
    have : (idx + 1) * C1_STRIDE ≤ 26 * C1_STRIDE := Nat.mul_le_mul_right C1_STRIDE (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hge : ADDR_C1 ≤ ADDR_C1 + idx * C1_STRIDE := Nat.le_add_right ..
  refine ⟨h1, h2, h3,
    (fr hm (by omega) fun r hrm => by have := harr r hrm; omega).trans h4,
    h5.frame hm (by omega) fun r hrm => by have := harr r hrm; omega,
    h6.frame (by decide) (by omega) hm fun r hrm => by have := harr r hrm; omega⟩

theorem RamCache2.cap_mono {s : MachineState} {cap cap' : Nat} {ram c2 : List (Nat × TreeCache)}
    (h : RamCache2 s cap ram c2) (hle : cap ≤ cap') (h26 : cap' ≤ REJ_CAP + 1) :
    RamCache2 s cap' ram c2 :=
  ⟨h.len.trans hle, h26, h.nodup, h.lk, h.cnt, h.ent⟩

theorem RamCache1.cap_mono {s : MachineState} {cap cap' : Nat} {ram c1 : List ((Nat × Nat) × TreeCache)}
    (h : RamCache1 s cap ram c1) (hle : cap ≤ cap') (h26 : cap' ≤ REJ_CAP + 1) :
    RamCache1 s cap' ram c1 :=
  ⟨h.len.trans hle, h26, h.nodup, h.lk, h.cnt, h.ent⟩

/-- Append one fresh entry `(k, tc)` to `RamCache2` after `cacheSave_run` writes slot `ram.length`. -/
theorem RamCache2.append {s t : MachineState} {rej k : Nat} {tc : TreeCache} {ram c2 : List (Nat × TreeCache)}
    (hrej : rej ≤ REJ_CAP) (h : RamCache2 s rej ram c2) (hk : k < htN 3) (hlu : ram.lookup k = none)
    (hdsb : ∀ c, tc.dsUp.getD c 0 < htW 3)
    (hm : MemEqOutside [(ADDR_C2_CNT, ADDR_C2_CNT + 8),
      (ADDR_C2 + ram.length * C2_STRIDE, ADDR_C2 + ram.length * C2_STRIDE + 256 + 40 * tip0 2)] s t)
    (hcnt : t.getMem (BitVec.ofNat 64 ADDR_C2_CNT) = BitVec.ofNat 64 (ram.length + 1))
    (hkey : t.getMem (BitVec.ofNat 64 (ADDR_C2 + ram.length * C2_STRIDE)) = BitVec.ofNat 64 k)
    (hds : DsAt t (ADDR_C2 + ram.length * C2_STRIDE + 8) tc.dsUp (htL 3))
    (hpair : CompactPairAt t (BitVec.ofNat 64 (ADDR_C2 + ram.length * C2_STRIDE)) 2 tc.pair) :
    RamCache2 t (rej + 1) (ram ++ [(k, tc)]) ((k, tc) :: c2) := by
  have hA : ADDR_C2 = 0xe11000 := rfl
  have hS : C2_STRIDE = 0x5100 := rfl
  have hT : tip0 2 = 512 := rfl
  have hL3 : htL 3 = 22 := rfl
  have hL : htL 3 = 22 := rfl
  have hlen25 : ram.length ≤ 25 := by have := h.len; unfold REJ_CAP at *; omega
  have hne_old : ∀ idx < ram.length, (ram.getD idx (0, dfltTC)).1 ≠ k := by
    intro idx hidx heq
    have hmem : ram.getD idx (0, dfltTC) ∈ ram := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hne := List.lookup_eq_none_iff.1 hlu _ hmem
    simp [List.getD_eq_getElem?_getD] at heq; simp [heq] at hne
  refine ⟨by simp; have := h.len; omega, by unfold REJ_CAP at *; omega, ?_, ?_, by simp [hcnt], ?_⟩
  · intro i j hi hj hij
    simp only [List.length_append, List.length_singleton] at hi hj
    simp only [List.getD_eq_getElem?_getD]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hi) with hi' | rfl <;>
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hj) with hj' | rfl
    · rw [List.getElem?_append_left hi', List.getElem?_append_left hj']
      have := h.nodup i j hi' hj' hij; simpa only [List.getD_eq_getElem?_getD] using this
    · rw [List.getElem?_append_left hi', List.getElem?_append_right le_rfl]
      simpa only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, List.getD_eq_getElem?_getD] using hne_old i hi'
    · rw [List.getElem?_append_right le_rfl, List.getElem?_append_left hj']
      simpa only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, List.getD_eq_getElem?_getD] using (hne_old j hj').symm
    · exact absurd rfl hij
  · intro q
    rw [lookup_append_fresh ram k tc q hlu]
    by_cases hqk : q = k
    · subst hqk; simp [List.lookup]
    · simp [List.lookup, beq_false_ne hqk, h.lk q]
  · intro idx hidx
    simp only [List.length_append, List.length_singleton] at hidx
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hidx) with hlt | rfl
    · have hget : (ram ++ [(k, tc)]).getD idx (0, dfltTC) = ram.getD idx (0, dfltTC) := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
      rw [hget]
      have hdisj : ADDR_C2 + idx * C2_STRIDE + 256 + 40 * tip0 2 ≤ ADDR_C2 + ram.length * C2_STRIDE := by
        have : (idx + 1) * C2_STRIDE ≤ ram.length * C2_STRIDE := Nat.mul_le_mul_right C2_STRIDE (by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      have hhi : ADDR_C2 + ram.length * C2_STRIDE + 256 + 40 * tip0 2 < 2 ^ 64 := by
        have : ram.length * C2_STRIDE ≤ 25 * C2_STRIDE := Nat.mul_le_mul_right C2_STRIDE hlen25; omega
      have hge : ADDR_C2 ≤ ADDR_C2 + idx * C2_STRIDE := Nat.le_add_right ..
      obtain ⟨e1, e2, e3, e4, e5⟩ := h.ent idx hlt
      refine ⟨e1, e2,
        (fr hm (by omega) (by unfold ADDR_C2_CNT; rng <;> omega)).trans e3,
        e4.frame hm (by omega) (by unfold ADDR_C2_CNT; rng <;> omega),
        CompactPairAt.frame (entry := ADDR_C2 + idx * C2_STRIDE) (l := 2) (by decide)
          (Nat.lt_of_le_of_lt hdisj (Nat.lt_of_le_of_lt (Nat.le_add_right _ 256) (Nat.lt_of_le_of_lt (Nat.le_add_right _ (40 * tip0 2)) hhi))) hm e5
          (by clear * - hA hS hT hdisj hge; unfold ADDR_C2_CNT; rng <;> omega)⟩
    · have hget : (ram ++ [(k, tc)]).getD ram.length (0, dfltTC) = (k, tc) := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      rw [hget]; exact ⟨hk, hdsb, hkey, hds, hpair⟩

/-- Append one fresh entry `(k1, tc)` to `RamCache1` after `cacheSave_run` writes slot `ram.length`. -/
theorem RamCache1.append {s t : MachineState} {rej : Nat} {k1 : Nat × Nat} {tc : TreeCache}
    {ram c1 : List ((Nat × Nat) × TreeCache)}
    (hrej : rej ≤ REJ_CAP) (h : RamCache1 s rej ram c1) (hk1 : k1.1 < htN 3) (hk2 : k1.2 < htN 2)
    (hlu : ram.lookup k1 = none) (hdsb : ∀ c, tc.dsUp.getD c 0 < htW 2)
    (hm : MemEqOutside [(ADDR_C1_CNT, ADDR_C1_CNT + 8),
      (ADDR_C1 + ram.length * C1_STRIDE, ADDR_C1 + ram.length * C1_STRIDE + 256 + 40 * tip0 1)] s t)
    (hcnt : t.getMem (BitVec.ofNat 64 ADDR_C1_CNT) = BitVec.ofNat 64 (ram.length + 1))
    (hkey : t.getMem (BitVec.ofNat 64 (ADDR_C1 + ram.length * C1_STRIDE)) = BitVec.ofNat 64 (k1.1 * 2 ^ 9 + k1.2))
    (hds : DsAt t (ADDR_C1 + ram.length * C1_STRIDE + 8) tc.dsUp (htL 2))
    (hpair : CompactPairAt t (BitVec.ofNat 64 (ADDR_C1 + ram.length * C1_STRIDE)) 1 tc.pair) :
    RamCache1 t (rej + 1) (ram ++ [(k1, tc)]) ((k1, tc) :: c1) := by
  have hA : ADDR_C1 = 0xe95000 := rfl
  have hS : C1_STRIDE = 0xa100 := rfl
  have hT : tip0 1 = 992 := rfl
  have hL2 : htL 2 = 21 := rfl
  have hL : htL 2 = 21 := rfl
  have hlen25 : ram.length ≤ 25 := by have := h.len; unfold REJ_CAP at *; omega
  have hne_old : ∀ idx < ram.length, (ram.getD idx ((0, 0), dfltTC)).1 ≠ k1 := by
    intro idx hidx heq
    have hmem : ram.getD idx ((0, 0), dfltTC) ∈ ram := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hne := List.lookup_eq_none_iff.1 hlu _ hmem
    simp [List.getD_eq_getElem?_getD] at heq; simp [heq] at hne
  refine ⟨by simp; have := h.len; omega, by unfold REJ_CAP at *; omega, ?_, ?_, by simp [hcnt], ?_⟩
  · intro i j hi hj hij
    simp only [List.length_append, List.length_singleton] at hi hj
    simp only [List.getD_eq_getElem?_getD]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hi) with hi' | rfl <;>
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hj) with hj' | rfl
    · rw [List.getElem?_append_left hi', List.getElem?_append_left hj']
      have := h.nodup i j hi' hj' hij; simpa only [List.getD_eq_getElem?_getD] using this
    · rw [List.getElem?_append_left hi', List.getElem?_append_right le_rfl]
      simpa only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, List.getD_eq_getElem?_getD] using hne_old i hi'
    · rw [List.getElem?_append_right le_rfl, List.getElem?_append_left hj']
      simpa only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, List.getD_eq_getElem?_getD] using (hne_old j hj').symm
    · exact absurd rfl hij
  · intro q
    rw [lookup_append_fresh ram k1 tc q hlu]
    by_cases hqk : q = k1
    · subst hqk; simp [List.lookup]
    · simp [List.lookup, beq_false_ne hqk, h.lk q]
  · intro idx hidx
    simp only [List.length_append, List.length_singleton] at hidx
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hidx) with hlt | rfl
    · have hget : (ram ++ [(k1, tc)]).getD idx ((0, 0), dfltTC) = ram.getD idx ((0, 0), dfltTC) := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
      rw [hget]
      have hdisj : ADDR_C1 + idx * C1_STRIDE + 256 + 40 * tip0 1 ≤ ADDR_C1 + ram.length * C1_STRIDE := by
        have : (idx + 1) * C1_STRIDE ≤ ram.length * C1_STRIDE := Nat.mul_le_mul_right C1_STRIDE (by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      have hhi : ADDR_C1 + ram.length * C1_STRIDE + 256 + 40 * tip0 1 < 2 ^ 64 := by
        have : ram.length * C1_STRIDE ≤ 25 * C1_STRIDE := Nat.mul_le_mul_right C1_STRIDE hlen25; omega
      have hge : ADDR_C1 ≤ ADDR_C1 + idx * C1_STRIDE := Nat.le_add_right ..
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := h.ent idx hlt
      refine ⟨e1, e2, e3,
        (fr hm (by omega) (by unfold ADDR_C1_CNT; rng <;> omega)).trans e4,
        e5.frame hm (by omega) (by unfold ADDR_C1_CNT; rng <;> omega),
        CompactPairAt.frame (entry := ADDR_C1 + idx * C1_STRIDE) (l := 1) (by decide)
          (Nat.lt_of_le_of_lt hdisj (Nat.lt_of_le_of_lt (Nat.le_add_right _ 256) (Nat.lt_of_le_of_lt (Nat.le_add_right _ (40 * tip0 1)) hhi))) hm e6
          (by clear * - hA hS hT hdisj hge; unfold ADDR_C1_CNT; rng <;> omega)⟩
    · have hget : (ram ++ [(k1, tc)]).getD ram.length ((0, 0), dfltTC) = (k1, tc) := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      rw [hget]; exact ⟨hk1, hk2, hdsb, hkey, hds, hpair⟩

theorem mk_hs_call {idx : Nat} {w : BitVec 32} {imm : BitVec 21} {tgt : Word}
    (hin : idx + 1 ≤ CODE_ht_sign.length)
    (hw : (CODE_ht_sign.drop idx).take 1 = [w])
    (hdec : decodeInstruction w = some (.base (.JAL .x1 imm)))
    (htgt : hsP idx + signExtend21 imm = tgt) :
    CallAt signImage (hsP idx) tgt :=
  ⟨w, imm, hw ▸ CodeAt.sub codeAt_SG_ht_sign idx 1 hin, hdec, htgt⟩

/-! ### Stage 1: `hs_get_t2_run` (`hsP 55..141` or `hsP 476`, `x10 = 3`) -/

shrincs_block t2Pre := symRun {} (hsC 55 7) (hsP 55) 60
shrincs_block c2Bge := symRun {} (hsC 62 1) (hsP 62) 60
shrincs_block c2Cmp := symRun {} (hsC 63 2) (hsP 63) 60
shrincs_block c2Inc := symRun {} (hsC 65 3) (hsP 65) 60
shrincs_block t2HitPre := symRun {} (hsC 68 6) (hsP 68) 60
shrincs_block t2HitJmp := symRun {} (hsC 75 1) (hsP 75) 60
shrincs_block t2MissPre := symRun { noAlias := true } (hsC 76 10) (hsP 76) 60
shrincs_block t2Chk := symRun {} (hsC 87 1) (hsP 87) 60
shrincs_block t2Fail := symRun {} (hsC 88 2) (hsP 88) 60
shrincs_block t2SvPre := symRun { noAlias := true } (hsC 112 14) (hsP 112) 60
shrincs_block t2PathPre := symRun {} (hsC 127 4) (hsP 127) 60

private theorem c2_scan_loop {ram c2 : List (Nat × TreeCache)} {cap key : Nat}
    (hkey : key < htN 3) :
    ∀ rem idx (s : MachineState),
      idx + rem = ram.length →
      RamCache2 s cap ram c2 →
      (∀ j < idx, (ram.getD j (0, dfltTC)).1 ≠ key) →
      s.pc = hsP 62 →
      s.getReg .x18 = BitVec.ofNat 64 key →
      s.getReg .x19 = BitVec.ofNat 64 ram.length →
      s.getReg .x23 = BitVec.ofNat 64 (ADDR_C2 + idx * C2_STRIDE) →
      s.getReg .x24 = BitVec.ofNat 64 idx →
      s.getReg .x25 = BitVec.ofNat 64 C2_STRIDE →
      ∃ t k, k ≤ 6 * rem + 3 ∧ Steps signImage s k k t ∧
        RegsPreserved [.x5, .x23, .x24] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
        match ram.lookup key with
        | none => t.pc = hsP 76
        | some tc => ∃ idx' < ram.length, (ram.getD idx' (0, dfltTC)).2 = tc ∧
            t.pc = hsP 68 ∧ t.getReg .x23 = BitVec.ofNat 64 (ADDR_C2 + idx' * C2_STRIDE)
  | 0, idx, s, heq, hrc, hne, hpc, _, h19, _, h24, _ => by
      have hlen : idx = ram.length := by omega
      have h26 : ram.length ≤ 26 := by have := hrc.len; have := hrc.cap26; unfold REJ_CAP at *; omega
      have s1 := hs_steps 62 1 c2Bge (by decide) s hpc trivial
      set t1 := c2Bge.res.toState s
      have p1 : t1.pc = hsP 76 := by
        dsimp only [t1]; ev [c2Bge.res, h24, h19]
        have hlt : (BitVec.ofNat 64 idx).ult (BitVec.ofNat 64 ram.length) = false := by
          rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; simp [hlen]
        rw [hlt]; rfl
      have hlk : ram.lookup key = none := lookup_eq_none_of_all_ne (0, dfltTC) ram key (fun j hj => hne j (by omega))
      rw [hlk]
      exact ⟨t1, 1, by omega, s1, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, p1⟩
  | rem + 1, idx, s, heq, hrc, hne, hpc, h18, h19, h23, h24, h25 => by
      have hidx : idx < ram.length := by omega
      have h26 : ram.length ≤ 26 := by have := hrc.len; have := hrc.cap26; unfold REJ_CAP at *; omega
      have hA : ADDR_C2 = 0xe11000 := rfl
      have hS : C2_STRIDE = 0x5100 := rfl
      have hbase_bd : ADDR_C2 + idx * C2_STRIDE + 8 ≤ 2 ^ 24 := by
        have : idx * C2_STRIDE ≤ 26 * C2_STRIDE := Nat.mul_le_mul_right C2_STRIDE (by omega); omega
      have hbase8 : (ADDR_C2 + idx * C2_STRIDE) % 8 = 0 := by rw [hA, hS]; omega
      have s1 := hs_steps 62 1 c2Bge (by decide) s hpc trivial
      set t1 := c2Bge.res.toState s
      have p1 : t1.pc = hsP 63 := by
        dsimp only [t1]; ev [c2Bge.res, h24, h19]
        have hlt : (BitVec.ofNat 64 idx).ult (BitVec.ofNat 64 ram.length) = true := by
          rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
          exact decide_eq_true hidx
        rw [hlt]; rfl
      have r1 : RegsPreserved [] s t1 := SymState.regsPreserved rfl s _
      have m1 : ∀ a, t1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
      obtain ⟨he1, _, hmem, _, _⟩ := hrc.ent idx hidx
      have s2 := hs_steps 63 2 c2Cmp (by decide) t1 p1 (by
        ev [c2Cmp.res, r1 .x23 (by decide), h23]; exact accN0 hbase8 hbase_bd)
      set t2 := c2Cmp.res.toState t1
      have r2 : RegsPreserved [.x5] t1 t2 := SymState.regsPreserved rfl t1 _
      have m2 : ∀ a, t2.getMem a = t1.getMem a := SymState.memEq_of_nil rfl t1 _
      by_cases hhit : (ram.getD idx (0, dfltTC)).1 = key
      · have p2 : t2.pc = hsP 68 := by
          dsimp only [t2]; ev [c2Cmp.res, r1 .x23 (by decide), r1 .x18 (by decide), h23, h18, m1, hmem, hhit]
          simp only [beq_self_eq_true, ite_true]
        have hlk : ram.lookup key = some (ram.getD idx (0, dfltTC)).2 :=
          lookup_eq_some_of_idx (0, dfltTC) ram idx key hidx hne hhit
        rw [hlk]
        exact ⟨t2, 3, by omega, s1.trans s2,
          r1.trans (c := [.x5, .x23, .x24]) r2 (by decide) (by decide),
          fun a => (m2 a).trans (m1 a), idx, hidx, rfl, p2,
          (r2 .x23 (by decide)).trans ((r1 .x23 (by decide)).trans h23)⟩
      · have p2 : t2.pc = hsP 65 := by
          dsimp only [t2]; ev [c2Cmp.res, r1 .x23 (by decide), r1 .x18 (by decide), h23, h18, m1, hmem]
          have hne_bv : (BitVec.ofNat 64 (ram.getD idx (0, dfltTC)).1 == BitVec.ofNat 64 key) = false :=
            beq_false_ne (ofNat_ne (lt_trans he1 (by decide)) (lt_trans hkey (by decide)) hhit)
          rw [hne_bv]; simp only [Bool.false_eq_true, ite_false]
        have s3 := hs_steps 65 3 c2Inc (by decide) t2 p2 trivial
        set t3 := c2Inc.res.toState t2
        have p3 : t3.pc = hsP 62 := by dsimp only [t3]; ev [c2Inc.res]
        have r3 : RegsPreserved [.x23, .x24] t2 t3 := SymState.regsPreserved rfl t2 _
        have m3 : ∀ a, t3.getMem a = t2.getMem a := SymState.memEq_of_nil rfl t2 _
        have R03 : RegsPreserved [.x5, .x23, .x24] s t3 :=
          (r1.trans (c := [.x5, .x23, .x24]) r2 (by decide) (by decide)).trans r3 (fun _ h => h) (by decide)
        have M03 : ∀ a, t3.getMem a = s.getMem a := fun a => (m3 a).trans ((m2 a).trans (m1 a))
        have t3_23 : t3.getReg .x23 = BitVec.ofNat 64 (ADDR_C2 + (idx + 1) * C2_STRIDE) := by
          dsimp only [t3]; ev [c2Inc.res, r2 .x23 (by decide), r1 .x23 (by decide), r2 .x25 (by decide), r1 .x25 (by decide), h23, h25]
          congr 1; rw [Nat.add_mul, Nat.one_mul]; omega
        have t3_24 : t3.getReg .x24 = BitVec.ofNat 64 (idx + 1) := by
          dsimp only [t3]; ev [c2Inc.res, r2 .x24 (by decide), r1 .x24 (by decide), h24]
        obtain ⟨u, ku, hku, su, ru, mu, hres⟩ := c2_scan_loop hkey rem (idx + 1) t3 (by omega)
          (hrc.frame (rs := []) (fun a _ => M03 a) (by simp) (by simp))
          (fun j hj => by
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hj) with hj' | rfl
            · exact hne j hj'
            · exact hhit)
          p3 ((R03 .x18 (by decide)).trans h18) ((R03 .x19 (by decide)).trans h19) t3_23 t3_24 ((R03 .x25 (by decide)).trans h25)
        exact ⟨u, 6 + ku, by omega, ((s1.trans s2).trans s3).trans su,
          R03.trans ru (fun _ h => h) (fun _ h => h), fun a => (mu a).trans (M03 a), hres⟩

/-- Memory ranges written by `hs_get_t2_run`. -/
def t2Mem (F : Nat) (p : HTPos) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x10c0, 0x10d0), (0x1240, 0x1310), (0x1600, 0x1780), (0x1a30, 0x1a38),
   (mnodeA (laySlot p 2), mnodeA (laySlot p 2) + 32 * nP p 2),
   (0x3600, 0x38d0), (0x4000, 0x40a0), (0x4100, 0x4228), (ADDR_UB, ADDR_UB + 0xb8),
   (ADDR_DS3, ADDR_DS3 + 8 * htL 3),
   (ADDR_SAVED2, ADDR_SAVED2 + 32 * htL 2 * htW 2),
   (ADDR_HT_HEAP_2757.toNat + 64, ADDR_HT_HEAP_2757.toNat + 128 * tip0 2),
   (MS_STATE, MS_TAB_END), (ADDR_C2_CNT, ADDR_C2_CNT + 8),
   (ADDR_C2, ADDR_C2 + 26 * C2_STRIDE), (F - 304, F), (F + 104, F + 112)]

theorem t2Mem_free {F : Nat} {p : HTPos} (hFlo : 0xfa0000 ≤ F) (hFhi : F + 256 ≤ RO_R0) :
    ∀ r ∈ t2Mem F p, Free r := by
  have hR : RO_R0 = 0xffe4f0 := rfl
  have hH : ADDR_HT_HEAP_2757.toNat = 0xd0000 := rfl
  have hT2 : tip0 2 = 512 := rfl
  obtain ⟨_, _, _, _, hpe, _, _, _, _, _⟩ := pos_nums p (l := 2) (by decide)
  have hmn : 0x30a0 ≤ mnodeA (laySlot p 2) ∧ mnodeA (laySlot p 2) + 32 * nP p 2 ≤ 0x3540 := by
    unfold mnodeA pEnd at *; omega
  unfold t2Mem Free ADDR_UB ADDR_DS3 ADDR_SAVED2 MS_STATE MS_TAB_END ADDR_C2_CNT ADDR_C2 C2_STRIDE htL htW
  rw [hH, hT2]; rng <;> omega

private theorem t2_tail {v : MachineState} {F : Nat} {seed : BitVec 128} {t3 : Scheme.Top} {gd : GoodDigest} {p2 : VT × VT}
    (hF8 : F % 8 = 0) (hFlo : 0xfa0000 ≤ F) (hFhi : F + 256 ≤ RO_R0)
    (pvp : v.pc = hsP 127) (vhl : HsLocals F v gd.pos) (venv : Env v seed t3 gd)
    (vpair : PairAt v ADDR_HT_HEAP_2757 (htShape 2) p2) :
    ∃ w k cyc, k ≤ 1200 ∧ cyc ≤ 1200 ∧ Steps signImage v k cyc w ∧ w.pc = hsP 141 ∧
      let o2 := authPath 2 (gd.pos.leafAt 2) p2
      let a2 := o2.1.getD 0 0
      NonceAt w 2 o2.2 ∧
      W2At w (ADDR_CARRY + BitVec.ofNat 64 (16 * 3)) (auth0Strip 2 a2).1 ∧
      (∀ j < nP gd.pos 2, NodeAt w (BitVec.ofNat 64 (mnodeA (laySlot gd.pos 2 + j))) (o2.1.getD (j + 1) 0)) ∧
      UBAt w 1 (htTree 2 gd.pos.nat) (gd.pos.leafAt 2) (auth0Strip 2 a2).2 (BitVec.ofNat 64 (RODATA_LO + 128 * 2)) ∧
      RegsPreserved hsClob v w ∧
      MemEqOutside [(0x10c0, 0x10d0), (0x1a30, 0x1a38), (mnodeA (laySlot gd.pos 2), mnodeA (laySlot gd.pos 2) + 32 * nP gd.pos 2), (ADDR_UB, ADDR_UB + 0xb8)] v w := by
  have hRO : RO_R0 = 0xffe4f0 := rfl
  have hFms : MS_TAB_END ≤ F := by unfold MS_TAB_END; omega
  have hlf2 : gd.pos.leafAt 2 < htN 2 := (pos_nums gd.pos (l := 2) (by decide)).1
  have sp0 := hs_steps 127 4 t2PathPre (by decide) v pvp (by
    ev [t2PathPre.res, vhl.r2]
    exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩)
  set v1 := t2PathPre.res.toState v
  have vp1 : v1.pc = hsP 131 := by dsimp only [v1]; ev [t2PathPre.res]
  have vr1 : RegsPreserved [.x10, .x11, .x12, .x13] v v1 := SymState.regsPreserved rfl v _
  have vm1 : ∀ a, v1.getMem a = v.getMem a := SymState.memEq_of_nil rfl v _
  obtain ⟨v2, sp2, vp2, vra2, vr2, vm2⟩ := call_step
    (mk_hs_call (idx := 131) (w := 0x56c000ef#32) (tgt := SG_PC_hs_path) (by decide +kernel) (by decide +kernel) rfl (by decide)) v1 vp1
  have vr12 : RegsPreserved [.x1, .x10, .x11, .x12, .x13] v v2 := vr1.trans vr2 (by decide) (by decide)
  have vm12 : ∀ a, v2.getMem a = v.getMem a := fun a => (vm2 a).trans (vm1 a)
  obtain ⟨olen, omer, ha2_mk, hmerD, olenDrop, ha0, hsib, hnon⟩ := path_of_pair (H := ADDR_HT_HEAP_2757.toNat) (by decide) hlf2
    (pair_frame (by decide) (by simp [ADDR_HT_HEAP_2757, htHeight]) vpair (rs := []) (fun a _ => vm12 a) (by simp))
  obtain ⟨_, _, _, _, hpe2, _, hnp9, _, _, _⟩ := pos_nums gd.pos (l := 2) (by decide)
  obtain ⟨_, _, _, hlfN2, hdiv2, hpl1⟩ := route_ok 2 (by decide) (gd.pos.leafAt 2) hlf2
  have hD2 : mnodeA (laySlot gd.pos 2) + 32 * nP gd.pos 2 ≤ 0x4000 := by unfold mnodeA pEnd at *; omega
  have hN2 : lfN 2 (gd.pos.leafAt 2) / 2 ^ (nP gd.pos 2 + 1) = 1 := by
    have : nP gd.pos 2 + 1 = pathLen 2 (gd.pos.leafAt 2) := by unfold nP; omega
    rwa [this]
  have olenDrop' : ((authPath 2 (gd.pos.leafAt 2) p2).1.drop 1).length = nP gd.pos 2 := olenDrop
  obtain ⟨v3, sp3, vp3, v3_10, v3_11, v3_non, v3_nd, vr3, vm3⟩ := pathHT_run
    (l := 2) (H := ADDR_HT_HEAP_2757.toNat) (D := mnodeA (laySlot gd.pos 2)) (e := lfN 2 (gd.pos.leafAt 2))
    (N := nP gd.pos 2) (a0 := (authPath 2 (gd.pos.leafAt 2) p2).1.getD 0 0)
    (hiSibs := (authPath 2 (gd.pos.leafAt 2) p2).1.drop 1) (v := BitVec.ofNat 64 (authPath 2 (gd.pos.leafAt 2) p2).2)
    (by decide) (by decide) (by decide) (by decide) (by unfold mnodeA; omega) (by unfold mnodeA; omega) hD2 hlfN2 hN2 hmerD olenDrop' vp2
    (by rw [vr2 .x10 (by decide)]; dsimp only [v1]; ev [t2PathPre.res])
    (by rw [vr2 .x11 (by decide)]; dsimp only [v1]; ev [t2PathPre.res]; decide)
    (by rw [vr2 .x12 (by decide)]; dsimp only [v1]; ev [t2PathPre.res, vhl.r2]; exact vhl.heapIdx 2 (by decide))
    (by rw [vr2 .x13 (by decide)]; dsimp only [v1]; ev [t2PathPre.res, vhl.r2]; exact vhl.slotBase 2 (by decide))
    hnon ha0 hsib
  have vp3' : v3.pc = hsP 132 := by rw [vp3, vra2]; decide
  have vm3' : MemEqOutside [(0x1a30, 0x1a38), (mnodeA (laySlot gd.pos 2), mnodeA (laySlot gd.pos 2) + 32 * nP gd.pos 2)] v v3 :=
    fun a ha => (vm3 a (by rngat ha; rng <;> omega)).trans (vm12 a)
  have vr13 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x28, .x29] v v3 :=
    vr12.trans vr3 (by decide) (by decide)
  have v3hl : HsLocals F v3 gd.pos := vhl.frame (by omega) (vr13 .x2 (by decide)) (vr13 .x3 (by decide)) (vr13 .x4 (by decide))
    vm3' (by unfold mnodeA pEnd at *; rng <;> omega)
  have v3env : Env v3 seed t3 gd := venv.frame vm3' (by
    have hmn : 0x30a0 ≤ mnodeA (laySlot gd.pos 2) ∧ mnodeA (laySlot gd.pos 2) + 32 * nP gd.pos 2 ≤ 0x3540 := by
      unfold mnodeA pEnd at *; omega
    unfold Free; rng <;> omega)
  obtain ⟨w, kw, cw, hkw, hcw, sw, pw, wrem, wub, wr, wm⟩ := stripUb2 hF8 hFms hFhi vp3' v3hl v3env v3_10 v3_11 ha2_mk
  refine ⟨w, 4 + 1 + (19 + 12 * nP gd.pos 2) + kw, 4 + 1 + (19 + 12 * nP gd.pos 2) + cw,
    by omega, by omega, ((sp0.trans sp2).trans sp3).trans sw, pw, ?_, wrem, ?_, wub,
    vr13.trans wr (by decide) (by decide), fun a ha => ?_⟩
  · unfold NonceAt
    rw [show ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (4 + 2)) = BitVec.ofNat 64 (0x1a20 + 8 * 2) from rfl]
    exact (fr wm (by decide) (by unfold ADDR_UB; rng <;> omega)).trans v3_non
  · intro j hj
    have hmn : mnodeA (laySlot gd.pos 2 + j) = mnodeA (laySlot gd.pos 2) + 32 * j := by unfold mnodeA; omega
    have hmn_j : mnodeA (laySlot gd.pos 2 + j) + 24 < 2 ^ 64 := by unfold mnodeA pEnd at *; omega
    have hnd := v3_nd j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_drop, show 1 + j = j + 1 from by omega, ← List.getD_eq_getElem?_getD, ← hmn] at hnd
    exact node_frame wm hnd hmn_j (by unfold ADDR_UB mnodeA pEnd at *; rng <;> omega)
  · rngat ha
    rw [wm a (by unfold ADDR_UB at *; rng <;> omega), vm3' a (by rng <;> omega)]

private theorem t2_save_tail {u6 : MachineState} {F rej : Nat} {seed : BitVec 128} {t3 : Scheme.Top} {gd : GoodDigest}
    {q : VT × VT} {ds3 : List Nat} {ram2 c2 : List (Nat × TreeCache)}
    (hF8 : F % 8 = 0) (hFlo : 0xfa0000 ≤ F) (hFhi : F + 256 ≤ RO_R0) (hrej : rej ≤ REJ_CAP)
    (p6 : u6.pc = hsP 112) (hl6 : HsLocals F u6 gd.pos) (env6 : Env u6 seed t3 gd)
    (hrc2_6 : RamCache2 u6 rej ram2 c2) (hlu : ram2.lookup (gd.pos.leafAt 3) = none)
    (hpair6 : PairAt u6 ADDR_HT_HEAP_2757 (htShape 2) q)
    (hds6 : DsAt u6 ADDR_DS3 ds3 (htL 3)) (hds3b : ∀ c, ds3.getD c 0 < htW 3) :
    ∃ u10 k10 c10, k10 ≤ 16000 ∧ c10 ≤ 16000 ∧ Steps signImage u6 k10 c10 u10 ∧ u10.pc = hsP 141 ∧
      let lf3 := gd.pos.leafAt 3
      let tc2 : TreeCache := ⟨q, ds3⟩
      let o2 := authPath 2 (gd.pos.leafAt 2) q
      let a2 := o2.1.getD 0 0
      RamCache2 u10 (rej + 1) (ram2 ++ [(lf3, tc2)]) ((lf3, tc2) :: c2) ∧
      NonceAt u10 2 o2.2 ∧
      W2At u10 (ADDR_CARRY + BitVec.ofNat 64 (16 * 3)) (auth0Strip 2 a2).1 ∧
      (∀ j < nP gd.pos 2, NodeAt u10 (BitVec.ofNat 64 (mnodeA (laySlot gd.pos 2 + j))) (o2.1.getD (j + 1) 0)) ∧
      UBAt u10 1 (htTree 2 gd.pos.nat) (gd.pos.leafAt 2) (auth0Strip 2 a2).2 (BitVec.ofNat 64 (RODATA_LO + 128 * 2)) ∧
      RegsPreserved hsClob u6 u10 ∧
      MemEqOutside [(0x10c0, 0x10d0), (0x1a30, 0x1a38), (mnodeA (laySlot gd.pos 2), mnodeA (laySlot gd.pos 2) + 32 * nP gd.pos 2),
        (ADDR_UB, ADDR_UB + 0xb8), (ADDR_C2_CNT, ADDR_C2_CNT + 8), (ADDR_C2, ADDR_C2 + 26 * C2_STRIDE)] u6 u10 := by
  have hRO : RO_R0 = 0xffe4f0 := rfl
  have hH : ADDR_HT_HEAP_2757.toNat = 0xd0000 := rfl
  have hA : ADDR_C2 = 0xe11000 := rfl
  have hS : C2_STRIDE = 0x5100 := rfl
  have hT : tip0 2 = 512 := rfl
  have hL3 : htL 3 = 22 := rfl
  have hlf3 : gd.pos.leafAt 3 < htN 3 := (pos_nums gd.pos (l := 3) (by decide)).1
  have hlen25 : ram2.length ≤ 25 := by have := hrc2_6.len; unfold REJ_CAP at *; omega
  obtain ⟨_, _, _, _, hpe2, _, _, _, _, _⟩ := pos_nums gd.pos (l := 2) (by decide)
  have hmn2 : 0x30a0 ≤ mnodeA (laySlot gd.pos 2) ∧ mnodeA (laySlot gd.pos 2) + 32 * nP gd.pos 2 ≤ 0x3540 := by
    unfold mnodeA pEnd at *; omega
  have s7 := hs_steps' 112 14 t2SvPre (by decide) u6 p6 (by
    ev [t2SvPre.res, hl6.r2]
    repeat' (first | constructor | exact ofNat_ne (by omega) (by omega) (by omega) | exact accN0 (by omega) (by omega)))
  set u7 := t2SvPre.res.toState u6
  have p7 : u7.pc = hsP 126 := by dsimp only [u7]; ev [t2SvPre.res]
  have r7 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14] u6 u7 := SymState.regsPreserved rfl u6 _
  have m7 : MemEqOutside [(ADDR_C2_CNT, ADDR_C2_CNT + 8)] u6 u7 := SymState.memEqOutside u6 _ fun kv hkv a ha => by
    simp only [t2SvPre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl; rintro rfl; have := ha _ List.mem_cons_self
    simp only [Addr.eval, E.eval, BinOp.eval, RegFile.get, bv_ofNat_add, BitVec.add_zero] at this
    rw [bv_ofNat_toNat_of_lt (by decide)] at this; unfold ADDR_C2_CNT at this; omega
  have u7_cnt : u7.getMem (BitVec.ofNat 64 ADDR_C2_CNT) = BitVec.ofNat 64 (ram2.length + 1) := by
    dsimp only [u7]; ev [t2SvPre.res, hrc2_6.cnt]; rfl
  have hEnew_hi : ADDR_C2 + ram2.length * C2_STRIDE + 256 + 40 * tip0 2 ≤ 2 ^ 24 := by
    have : ram2.length * C2_STRIDE ≤ 25 * C2_STRIDE := Nat.mul_le_mul_right C2_STRIDE hlen25; omega
  have hEnew_in : ADDR_C2 + ram2.length * C2_STRIDE + 256 + 40 * tip0 2 ≤ ADDR_C2 + 26 * C2_STRIDE := by
    have : (ram2.length + 1) * C2_STRIDE ≤ 26 * C2_STRIDE := Nat.mul_le_mul_right C2_STRIDE (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have u7_10 : u7.getReg .x10 = BitVec.ofNat 64 (ADDR_C2 + ram2.length * C2_STRIDE) := by
    dsimp only [u7]; ev [t2SvPre.res, hrc2_6.cnt]
    have hmul : BitVec.ofNat 64 ram2.length * 20736#64 = BitVec.ofNat 64 (ram2.length * C2_STRIDE) := by
      rw [show (20736#64 : Word) = BitVec.ofNat 64 C2_STRIDE from rfl, BitVec.ofNat_mul]
    rw [hmul, show (14749696#64 : Word) = BitVec.ofNat 64 ADDR_C2 from rfl, BitVec.add_comm, bv_ofNat_add]
  obtain ⟨u8, s8, p8, ra8, r8, m8⟩ := call_step
    (mk_hs_call (idx := 126) (w := 0x1bc010ef#32) (tgt := SG_PC_cache_io) (by decide +kernel) (by decide +kernel) rfl (by decide)) u7 p7
  have m68 : MemEqOutside [(ADDR_C2_CNT, ADDR_C2_CNT + 8)] u6 u8 := fun a ha => (m8 a).trans (m7 a ha)
  have hpair8 : PairAt u8 ADDR_HT_HEAP_2757 (htShape 2) q :=
    pair_frame (by decide) (by simp [ADDR_HT_HEAP_2757, htHeight]) hpair6 m68
      (by unfold ADDR_C2_CNT htHeight; rng; omega)
  obtain ⟨u9, s9, p9, u9_key, u9_ds, u9_pair, r9, m9⟩ := cacheSave_run (l := 2)
    (entry := ADDR_C2 + ram2.length * C2_STRIDE) (heap := ADDR_HT_HEAP_2757.toNat) (dsSrc := ADDR_DS3)
    (key := BitVec.ofNat 64 (gd.pos.leafAt 3)) (p := q)
    (by decide) p8 (by rw [hA, hS]; omega) (by decide) (by decide) hEnew_hi (by decide) (by decide)
    (by unfold ADDR_DS3; omega) (by rw [hH]; omega)
    (by rw [r8 .x10 (by decide)]; exact u7_10)
    (by rw [r8 .x11 (by decide)]; dsimp only [u7]; ev [t2SvPre.res]; decide)
    (by rw [r8 .x12 (by decide)]; dsimp only [u7]; ev [t2SvPre.res, hT])
    (by rw [r8 .x13 (by decide)]; dsimp only [u7]; ev [t2SvPre.res])
    (by rw [r8 .x14 (by decide)]; dsimp only [u7]; ev [t2SvPre.res, hl6.r2]; exact hl6.lf 3 (by decide))
    hpair8
  have p9' : u9.pc = hsP 127 := by rw [p9, ra8]; decide
  have R69 : RegsPreserved hsClob u6 u9 :=
    (r7.trans (c := hsClob) r8 (by decide) (by decide)).trans r9 (fun _ h => h) (by decide)
  have m69 : MemEqOutside [(ADDR_C2_CNT, ADDR_C2_CNT + 8),
      (ADDR_C2 + ram2.length * C2_STRIDE, ADDR_C2 + ram2.length * C2_STRIDE + 256 + 40 * tip0 2)] u6 u9 :=
    fun a ha => by rngat ha; rw [m9 a (by rng; omega), m68 a (by rng; omega)]
  have hl9 : HsLocals F u9 gd.pos := hl6.frame (by omega) (R69 .x2 (by decide)) (R69 .x3 (by decide)) (R69 .x4 (by decide))
    m69 (by unfold ADDR_C2_CNT; rng <;> omega)
  have env9 : Env u9 seed t3 gd := env6.frame m69 (by unfold Free ADDR_C2_CNT; rng <;> omega)
  have hpair9 : PairAt u9 ADDR_HT_HEAP_2757 (htShape 2) q :=
    pair_frame (by decide) (by simp [ADDR_HT_HEAP_2757, htHeight]) hpair8 m9
      (by simp only [htHeight]; rng; omega)
  have hrc2_9 : RamCache2 u9 (rej + 1) (ram2 ++ [(gd.pos.leafAt 3, ⟨q, ds3⟩)]) ((gd.pos.leafAt 3, ⟨q, ds3⟩) :: c2) :=
    hrc2_6.append hrej hlf3 hlu hds3b m69
      ((fr m9 (by decide) (by unfold ADDR_C2_CNT; rng; omega)).trans ((m8 _).trans u7_cnt))
      u9_key
      (fun c hc => by
        rw [u9_ds c (by omega),
          fr m68 (by unfold ADDR_DS3; omega) (by unfold ADDR_C2_CNT ADDR_DS3; rng; omega),
          hds6 c hc])
      u9_pair
  obtain ⟨u10, k10, c10, hk10, hc10, s10, p10, wnon, wrem, wpath, wub, r10, m10⟩ :=
    t2_tail hF8 hFlo hFhi p9' hl9 env9 hpair9
  have hrc2_10 : RamCache2 u10 (rej + 1) (ram2 ++ [(gd.pos.leafAt 3, ⟨q, ds3⟩)]) ((gd.pos.leafAt 3, ⟨q, ds3⟩) :: c2) :=
    hrc2_9.frame m10 (by unfold ADDR_C2_CNT ADDR_UB; rng <;> omega) (by unfold ADDR_UB; rng <;> omega)
  refine ⟨u10, 14 + 1 + (122 + 27 * tip0 2) + k10, 17 + 1 + (122 + 27 * tip0 2) + c10,
    by omega, by omega, ((s7.trans s8).trans s9).trans s10, p10, hrc2_10, wnon, wrem, wpath, wub,
    R69.trans r10 (fun _ h => h) (fun _ h => h), fun a ha => ?_⟩
  rngat ha; rw [m10 a (by rng <;> omega), m69 a (by rng <;> omega)]

set_option maxHeartbeats 400000 in
theorem hs_get_t2_run (hTree : HtTreeUSpec)
    {s : MachineState} {F rej : Nat} {seed : BitVec 128} {t3 : Scheme.Top} {gd : GoodDigest}
    {a3 : Node} {ram2 c2 : List (Nat × TreeCache)}
    (hF8 : F % 8 = 0) (hFlo : 0xfa0000 ≤ F) (hFhi : F + 256 ≤ RO_R0) (hrej : rej ≤ REJ_CAP)
    (hpc : s.pc = hsP 55) (hl : HsLocals F s gd.pos) (henv : Env s seed t3 gd)
    (hrc2 : RamCache2 s rej ram2 c2)
    (hub : UBAt s 2 (htTree 3 gd.pos.nat) (gd.pos.leafAt 3) (auth0Strip 3 a3).2 (BitVec.ofNat 64 (RODATA_LO + 128 * 3))) :
    SimRun signImage s (getTreeS (againU fullUP) seed gd.pos 2 a3 (c2.lookup (gd.pos.leafAt 3)))
      (trCyc 2 + msCyc 2 + PC * mTop 2 + trBl 2 + mTop 2 + 40000) (fun t r cst =>
      RegsPreserved hsClob s t ∧ MemEqOutside (t2Mem F gd.pos) s t ∧
      Cost cst (trCyc 2 + msCyc 2 + PC * mTop 2 + 40000) (trBl 2 + mTop 2 + 1) ∧
      match r with
      | .inl c => c = 3 ∧ t.pc = hsP 476 ∧ t.getReg .x10 = 3#64 ∧ RamCache2 t rej ram2 c2
      | .inr t2 => t.pc = hsP 141 ∧
          let lf3 := gd.pos.leafAt 3
          let tc2 : TreeCache := ⟨t2.pair, t2.dsUp⟩
          let o2 := authPath 2 (gd.pos.leafAt 2) t2.pair
          let a2 := o2.1.getD 0 0
          (∃ ram2', RamCache2 t (rej + 1) ram2' ((lf3, tc2) :: c2)) ∧
          DsAt t ADDR_DS3 t2.dsUp (htL 3) ∧ (∀ c, t2.dsUp.getD c 0 < htW 3) ∧
          NonceAt t 2 o2.2 ∧
          W2At t (ADDR_CARRY + BitVec.ofNat 64 (16 * 3)) (auth0Strip 2 a2).1 ∧
          (∀ j < nP gd.pos 2, NodeAt t (BitVec.ofNat 64 (mnodeA (laySlot gd.pos 2 + j))) (o2.1.getD (j + 1) 0)) ∧
          UBAt t 1 (htTree 2 gd.pos.nat) (gd.pos.leafAt 2) (auth0Strip 2 a2).2 (BitVec.ofNat 64 (RODATA_LO + 128 * 2)) ∧
          match t2.saved with
          | none => t.getMem (BitVec.ofNat 64 (F + 104)) = 0#64
          | some sv => t.getMem (BitVec.ofNat 64 (F + 104)) = 1#64 ∧ SavedAt t (BitVec.ofNat 64 ADDR_SAVED2) 2 sv) := by
  have hRO : RO_R0 = 0xffe4f0 := rfl
  have hH : ADDR_HT_HEAP_2757.toNat = 0xd0000 := rfl
  have hA : ADDR_C2 = 0xe11000 := rfl
  have hS : C2_STRIDE = 0x5100 := rfl
  have hT : tip0 2 = 512 := rfl
  have hL3 : htL 3 = 22 := rfl
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hlf3 : gd.pos.leafAt 3 < htN 3 := (pos_nums gd.pos (l := 3) (by decide)).1
  have hlf2 : gd.pos.leafAt 2 < htN 2 := (pos_nums gd.pos (l := 2) (by decide)).1
  have h26 : ram2.length ≤ 26 := by have := hrc2.len; have := hrc2.cap26; unfold REJ_CAP at *; omega
  have hFms : MS_TAB_END ≤ F := by unfold MS_TAB_END; omega
  obtain ⟨_, _, _, _, hpe2, _, _, _, _, _⟩ := pos_nums gd.pos (l := 2) (by decide)
  have hmn2 : 0x30a0 ≤ mnodeA (laySlot gd.pos 2) ∧ mnodeA (laySlot gd.pos 2) + 32 * nP gd.pos 2 ≤ 0x3540 := by
    unfold mnodeA pEnd at *; omega
  have s0 := hs_steps 55 7 t2Pre (by decide) s hpc (by
    ev [t2Pre.res, hl.r2]; exact accN0 (by omega) (by omega))
  set u0 := t2Pre.res.toState s
  have p0 : u0.pc = hsP 62 := by dsimp only [u0]; ev [t2Pre.res]
  have r0 : RegsPreserved [.x5, .x18, .x19, .x23, .x24, .x25] s u0 := SymState.regsPreserved rfl s _
  have m0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  obtain ⟨u1, k1, hk1, s1, r1, m1, hsc⟩ := c2_scan_loop hlf3 ram2.length 0 u0 (by omega)
    (hrc2.frame (rs := []) (fun a _ => m0 a) (by simp) (by simp))
    (fun j hj => absurd hj (Nat.not_lt_zero _)) p0
    (by dsimp only [u0]; ev [t2Pre.res, hl.r2]; exact hl.lf 3 (by decide))
    (by dsimp only [u0]; ev [t2Pre.res]; exact hrc2.cnt)
    (by dsimp only [u0]; ev [t2Pre.res]; decide)
    (by dsimp only [u0]; ev [t2Pre.res])
    (by dsimp only [u0]; ev [t2Pre.res])
  have R01 : RegsPreserved [.x5, .x18, .x19, .x23, .x24, .x25] s u1 := r0.trans r1 (fun _ h => h) (by decide)
  have M01 : ∀ a, u1.getMem a = s.getMem a := fun a => (m1 a).trans (m0 a)
  have hlk := hrc2.lk (gd.pos.leafAt 3)
  rw [← hlk]
  cases hlu : ram2.lookup (gd.pos.leafAt 3) with
  | some tc2 =>
      rw [hlu] at hsc
      obtain ⟨idx, hidx, htc, p1, u1_23⟩ := hsc
      obtain ⟨_, hedsb, _, heds, hepair⟩ := hrc2.ent idx hidx
      rw [htc] at hedsb heds hepair
      have hL3 : htL 3 = 22 := rfl
      have hE_hi : ADDR_C2 + idx * C2_STRIDE + 256 + 40 * tip0 2 ≤ 2 ^ 24 := by
        have : idx * C2_STRIDE ≤ 25 * C2_STRIDE := Nat.mul_le_mul_right C2_STRIDE (by omega); omega
      have hE_in : ADDR_C2 + idx * C2_STRIDE + 256 + 40 * tip0 2 ≤ ADDR_C2 + 26 * C2_STRIDE := by
        have : (idx + 1) * C2_STRIDE ≤ 26 * C2_STRIDE := Nat.mul_le_mul_right C2_STRIDE (by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      have s2 := hs_steps 68 6 t2HitPre (by decide) u1 p1 (by
        ev [t2HitPre.res, R01 .x2 (by decide), hl.r2]; exact accN0 (by omega) (by omega))
      set u2 := t2HitPre.res.toState u1
      have p2 : u2.pc = hsP 74 := by dsimp only [u2]; ev [t2HitPre.res]
      have r2 : RegsPreserved [.x10, .x11, .x12, .x13] u1 u2 := SymState.regsPreserved rfl u1 _
      have m2 : MemEqOutside [(F + 104, F + 112)] u1 u2 := SymState.memEqOutside u1 _ fun kv hkv a ha => by
        simp only [t2HitPre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl; rintro rfl; have := ha _ List.mem_cons_self
        simp only [Addr.eval, E.eval, BinOp.eval, RegFile.get, R01 .x2 (by decide), hl.r2, bv_ofNat_add] at this
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
      have u2_flag : u2.getMem (BitVec.ofNat 64 (F + 104)) = 0#64 := by
        dsimp only [u2]; ev [t2HitPre.res, R01 .x2 (by decide), hl.r2]; rfl
      obtain ⟨u3, s3, p3, ra3, r3, m3⟩ := call_step
        (mk_hs_call (idx := 74) (w := 0x310010ef#32) (tgt := cioP 33) (by decide +kernel) (by decide +kernel) rfl (by decide)) u2 p2
      have m13 : MemEqOutside [(F + 104, F + 112)] s u3 := fun a ha => (m3 a).trans ((m2 a ha).trans (M01 a))
      obtain ⟨u4, s4, p4, u4_ds, u4_pair, r4, m4⟩ := cacheLoad_run (l := 2)
        (entry := ADDR_C2 + idx * C2_STRIDE) (heap := ADDR_HT_HEAP_2757.toNat) (dsDst := ADDR_DS3) (p := tc2.pair)
        (by decide) p3 (by rw [hA, hS]; omega) (by decide) (by decide) hE_hi (by decide) (by decide)
        (by unfold ADDR_DS3; omega) (by omega) (by unfold ADDR_DS3; omega)
        (by rw [r3 .x10 (by decide)]; dsimp only [u2]; ev [t2HitPre.res, u1_23])
        (by rw [r3 .x11 (by decide)]; dsimp only [u2]; ev [t2HitPre.res]; decide)
        (by rw [r3 .x12 (by decide)]; dsimp only [u2]; ev [t2HitPre.res, hT])
        (by rw [r3 .x13 (by decide)]; dsimp only [u2]; ev [t2HitPre.res])
        (CompactPairAt.frame (by decide) (by omega) m13 hepair (by rng; omega))
      have p4' : u4.pc = hsP 75 := by rw [p4, ra3]; decide
      have s5 := hs_steps 75 1 t2HitJmp (by decide) u4 p4' trivial
      set u5 := t2HitJmp.res.toState u4
      have p5 : u5.pc = hsP 127 := by dsimp only [u5]; ev [t2HitJmp.res]
      have r5 : RegsPreserved [] u4 u5 := SymState.regsPreserved rfl u4 _
      have m5 : ∀ a, u5.getMem a = u4.getMem a := SymState.memEq_of_nil rfl u4 _
      have R05 : RegsPreserved hsClob s u5 :=
        (((R01.trans (c := hsClob) r2 (by decide) (by decide)).trans (c := hsClob) r3 (fun _ h => h) (by decide)).trans
          (c := hsClob) r4 (fun _ h => h) (by decide)).trans r5 (fun _ h => h) (by decide)
      have m15 : MemEqOutside [(ADDR_DS3, ADDR_DS3 + 176), (ADDR_HT_HEAP_2757.toNat + 64, ADDR_HT_HEAP_2757.toNat + 64 * tip0 2), (F + 104, F + 112)] s u5 :=
        fun a ha => by rngat ha; rw [m5, m4 a (by rng <;> omega), m13 a (by rng <;> omega)]
      have hl5 : HsLocals F u5 gd.pos := hl.frame (by omega) (R05 .x2 (by decide)) (R05 .x3 (by decide)) (R05 .x4 (by decide))
        m15 (by unfold ADDR_DS3; rng <;> omega)
      have env5 : Env u5 seed t3 gd := henv.frame m15 (by unfold Free ADDR_DS3; rng <;> omega)
      obtain ⟨u6, k6, c6, hk6, hc6, s6, p6, wnon, wrem, wpath, wub, r6, m6⟩ :=
        t2_tail hF8 hFlo hFhi p5 hl5 env5 (pair_frame (by decide) (by simp [ADDR_HT_HEAP_2757, htHeight]) u4_pair (rs := []) (fun a _ => m5 a) (by simp))
      have m06 : MemEqOutside (t2Mem F gd.pos) s u6 := fun a ha => by
        unfold t2Mem at ha; rngat ha
        rw [m6 a (by rng <;> omega), m15 a (by unfold ADDR_DS3 at *; rng <;> omega)]
      have hrc2_6 : RamCache2 u6 (rej + 1) ram2 ((gd.pos.leafAt 3, tc2) :: c2) := by
        have hfr := hrc2.frame (rs := [(0x10c0, 0x10d0), (0x1a30, 0x1a38), (mnodeA (laySlot gd.pos 2), mnodeA (laySlot gd.pos 2) + 32 * nP gd.pos 2),
              (ADDR_UB, ADDR_UB + 0xb8), (ADDR_DS3, ADDR_DS3 + 176), (ADDR_HT_HEAP_2757.toNat + 64, ADDR_HT_HEAP_2757.toNat + 64 * tip0 2),
              (F + 104, F + 112)])
            (fun a ha => by rngat ha; rw [m6 a (by rng <;> omega), m15 a (by rng <;> omega)])
            (by unfold ADDR_C2_CNT ADDR_UB ADDR_DS3; rng <;> omega)
            (by unfold ADDR_UB ADDR_DS3; rng <;> omega)
        exact ⟨by have := hrc2.len; omega, by unfold REJ_CAP at *; omega, hrc2.nodup,
          fun k => (hrc2.lk k).trans (lookup_cons_hit c2 (gd.pos.leafAt 3) tc2 (hlk.symm.trans hlu) k).symm,
          hfr.cnt, hfr.ent⟩
      have hds6 : DsAt u6 ADDR_DS3 tc2.dsUp (htL 3) := fun c hc => by
        rw [fr m6 (by unfold ADDR_DS3; omega) (by unfold ADDR_DS3 ADDR_UB; rng <;> omega), m5,
          u4_ds c (by omega),
          fr m13 (by omega) (by rng; omega)]
        exact heds c hc
      have hfl6 : u6.getMem (BitVec.ofNat 64 (F + 104)) = 0#64 :=
        (fr m6 (by omega) (by unfold ADDR_UB; rng <;> omega)).trans
          ((m5 _).trans ((fr m4 (by omega) (by unfold ADDR_DS3; rng <;> omega)).trans ((m3 _).trans u2_flag)))
      simp only [getTreeS]
      refine sdone (((((s0.trans s1).trans s2).trans s3).trans s4).trans s5 |>.trans s6)
        ⟨R05.trans r6 (fun _ h => h) (fun _ h => h), m06, ⟨by simp only [t2Pre.res, t2HitPre.res, t2HitJmp.res]; omega, by simp⟩, p6, ⟨ram2, hrc2_6⟩, hds6, hedsb, wnon, wrem, wpath, wub, hfl6⟩ (by simp only [t2Pre.res, t2HitPre.res, t2HitJmp.res]; omega)
  | none =>
      rw [hlu] at hsc
      simp only [getTreeS, signTreeS_againU]
      have s2 := hs_steps' 76 10 t2MissPre (by decide) u1 hsc (by
        ev [t2MissPre.res, R01 .x2 (by decide), R01 .x4 (by decide), hl.r2, hl.r4]
        repeat' (first | constructor | exact ofNat_ne (by omega) (by omega) (by omega) | exact accN0 (by omega) (by omega)))
      set u2 := t2MissPre.res.toState u1
      have p2 : u2.pc = hsP 86 := by dsimp only [u2]; ev [t2MissPre.res]
      have r2 : RegsPreserved [.x5, .x10, .x11, .x12, .x13, .x14, .x15, .x16] u1 u2 := SymState.regsPreserved rfl u1 _
      have m2 : MemEqOutside [(F + 104, F + 112)] u1 u2 := SymState.memEqOutside u1 _ fun kv hkv a ha => by
        simp only [t2MissPre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl; rintro rfl; have := ha _ List.mem_cons_self
        simp only [Addr.eval, E.eval, BinOp.eval, RegFile.get, R01 .x2 (by decide), hl.r2, bv_ofNat_add] at this
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
      have u2_flag : u2.getMem (BitVec.ofNat 64 (F + 104)) = 1#64 := by
        dsimp only [u2]; ev [t2MissPre.res, R01 .x2 (by decide), hl.r2]; rfl
      obtain ⟨u3, s3, p3, ra3, r3, m3⟩ := call_step
        (mk_hs_call (idx := 86) (w := 0xca0ff0ef#32) (tgt := SG_PC_ht_tree) (by decide +kernel) (by decide +kernel) rfl (by decide)) u2 p2
      have R03 : RegsPreserved hsClob s u3 :=
        (R01.trans (c := hsClob) r2 (by decide) (by decide)).trans r3 (fun _ h => h) (by decide)
      have m03 : MemEqOutside [(F + 104, F + 112)] s u3 := fun a ha => (m3 a).trans ((m2 a ha).trans (M01 a))
      have env3 : Env u3 seed t3 gd := henv.frame m03 (by unfold Free; rng; omega)
      have hsp3 : (u3.getReg .x2).toNat = F := by rw [R03 .x2 (by decide), hl.r2, bv_ofNat_toNat_of_lt (by omega)]
      have hL2 : htL 2 = 21 := rfl
      have hW2 : htW 2 = 54 := rfl
      have hL3 : htL 3 = 22 := rfl
      have runT := hTree u3 seed 2 (htTree 2 gd.pos.nat) (gd.pos.leafAt 2) (htTree 3 gd.pos.nat) (gd.pos.leafAt 3)
        (auth0Strip 3 a3).2 (BitVec.ofNat 64 ADDR_SAVED2) (BitVec.ofNat 64 (RODATA_LO + 128 * 2))
        (BitVec.ofNat 64 (RODATA_LO + 128 * 3)) (BitVec.ofNat 64 (RO_MS + msByteOff 2)) p3 ((R03 .x3 (by decide)).trans hl.r3) (by decide) (htTree_lt 2 gd.pos) hlf2 (htTree_lt 3 gd.pos) hlf3 (Nat.mod_lt _ (by decide))
        (ub_frame m03 hub (by unfold ADDR_UB; rng; omega)) (env3.upAt (by decide) (by omega))
        (env3.ro.meta (l := 2) (by decide)) (by decide) (by rw [hsp3]; simp [RODATA_LO]; omega) (by decide)
        (env3.ms 2 (by decide)) (by decide) (by rw [hsp3]; simp [RO_MS, msByteOff, msRowOff]; omega) (by decide) env3.seed
        (by decide) (by decide) (by decide) ⟨by rw [hsp3]; exact hF8, by rw [hsp3]; unfold MS_TAB_END; omega, by rw [hsp3]; omega⟩
        (by rw [r3 .x10 (by decide)]; dsimp only [u2]; ev [t2MissPre.res])
        (by rw [r3 .x11 (by decide)]; dsimp only [u2]; ev [t2MissPre.res, R01 .x2 (by decide), hl.r2, M01]; exact hl.tree 2 (by decide))
        (by rw [r3 .x12 (by decide)]; dsimp only [u2]; ev [t2MissPre.res])
        (by rw [r3 .x13 (by decide)]; dsimp only [u2]; ev [t2MissPre.res, R01 .x2 (by decide), hl.r2, M01]; exact hl.lf 2 (by decide))
        (by rw [r3 .x14 (by decide)]; dsimp only [u2]; ev [t2MissPre.res])
        (by rw [r3 .x15 (by decide)]; dsimp only [u2]; ev [t2MissPre.res, R01 .x4 (by decide), hl.r4]; decide)
        (by rw [r3 .x16 (by decide)]; dsimp only [u2]; ev [t2MissPre.res]; decide)
      generalize trCyc 2 = C_tr, msCyc 2 = C_ms, PC = C_pc, mTop 2 = M_top, trBl 2 = B_tr at runT ⊢
      refine srun (m := C_tr + C_ms + C_pc * M_top + B_tr + M_top + 39000) (((s0.trans s1).trans s2).trans s3) ?_
        (by clear * - hk1 h26; simp only [t2Pre.res, t2MissPre.res]; omega)
      refine (SimRun.bind_flat (m₂ := 38000) runT fun u4 tu kT ⟨retT, hkT, hsv4, htop⟩ _ => ?_).conseq
        (by clear * -; omega) (fun _ _ _ h _ => h)
      have p4 : u4.pc = hsP 87 := by rw [retT.1, ra3]; decide
      have R04 : RegsPreserved hsClob s u4 := R03.trans retT.2.1 (fun _ h => h) (by decide)
      have mT : MemEqOutside (uMem ++ [(0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x40a0), (0x4100, 0x4228),
          (ADDR_SAVED2, ADDR_SAVED2 + 32 * htL 2 * htW 2), (ADDR_HT_HEAP_2757.toNat + 64, ADDR_HT_HEAP_2757.toNat + 128 * tip0 2),
          (MS_STATE, MS_TAB_END), (F - 304, F)]) u3 u4 := by
        simpa [stk, hsp3, ADDR_SAVED2] using retT.2.2
      have m04 : MemEqOutside (t2Mem F gd.pos) s u4 := fun a ha => by
        unfold t2Mem at ha; rngat ha
        rw [mT a (by unfold uMem ADDR_UB ADDR_SAVED2 MS_STATE MS_TAB_END at *; simp only [List.cons_append, List.nil_append]; rw [hH, hT, hL2, hW2] at *; rng <;> omega), m03 a (by rng; omega)]
      have s5 := hs_steps 87 1 t2Chk (by decide) u4 p4 trivial
      set u5 := t2Chk.res.toState u4
      have r5 : RegsPreserved [] u4 u5 := SymState.regsPreserved rfl u4 _
      have m5 : ∀ a, u5.getMem a = u4.getMem a := SymState.memEq_of_nil rfl u4 _
      cases htu : tu.top with
      | none =>
          rw [htu] at htop
          have p5 : u5.pc = hsP 88 := by dsimp only [u5]; ev [t2Chk.res, htop]; simp
          have s6 := hs_steps 88 2 t2Fail (by decide) u5 p5 trivial
          set u6 := t2Fail.res.toState u5
          have p6 : u6.pc = hsP 476 := by dsimp only [u6]; ev [t2Fail.res]
          have u6_10 : u6.getReg .x10 = 3#64 := by dsimp only [u6]; ev [t2Fail.res]
          have r6 : RegsPreserved [.x10] u5 u6 := SymState.regsPreserved rfl u5 _
          have m6 : ∀ a, u6.getMem a = u5.getMem a := SymState.memEq_of_nil rfl u5 _
          have m06_rc : MemEqOutside ((F + 104, F + 112) :: (uMem ++ [(0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x40a0), (0x4100, 0x4228),
              (ADDR_SAVED2, ADDR_SAVED2 + 32 * htL 2 * htW 2), (ADDR_HT_HEAP_2757.toNat + 64, ADDR_HT_HEAP_2757.toNat + 128 * tip0 2),
              (MS_STATE, MS_TAB_END), (F - 304, F)])) s u6 := fun a ha => by
            rw [m6, m5, mT a (fun r hr => ha r (List.mem_cons_of_mem _ hr)),
              m03 a (fun r hr => ha r (by rcases List.mem_singleton.1 hr with rfl; exact List.mem_cons_self))]
          have hrc2_6 : RamCache2 u6 rej ram2 c2 := hrc2.frame m06_rc
            (by unfold uMem ADDR_UB ADDR_SAVED2 MS_STATE MS_TAB_END ADDR_C2_CNT; simp only [List.cons_append, List.nil_append]; rw [hH, hT, hL2, hW2]; rng <;> omega)
            (by unfold uMem ADDR_UB ADDR_SAVED2 MS_STATE MS_TAB_END; simp only [List.cons_append, List.nil_append]; rw [hH, hT, hL2, hW2]; rng <;> omega)
          refine sdone (s5.trans s6) ⟨(R04.trans (c := hsClob) r5 (fun _ h => h) (by decide)).trans r6 (fun _ h => h) (by decide),
            fun a ha => (m6 a).trans ((m5 a).trans (m04 a ha)),
            cost_mono (cost_pre (cost_add hkT (show Cost ⟨3, 3, 0, 0⟩ 3 0 from ⟨by simp, by simp⟩)))
              (by clear * - hk1 h26; simp only [t2Pre.res, t2MissPre.res]; omega)
              (by clear * -; omega),
            rfl, p6, u6_10, hrc2_6⟩ (by simp only [t2Chk.res, t2Fail.res]; omega)
      | some qa =>
          rcases qa with ⟨q, ans⟩
          rw [htu] at htop
          obtain ⟨u4_10, u4_pair, u4_wd⟩ := htop
          have p5 : u5.pc = hsP 90 := by dsimp only [u5]; ev [t2Chk.res, u4_10]; simp
          have R05 : RegsPreserved hsClob s u5 := R04.trans r5 (fun _ h => h) (by decide)
          have hl5 : HsLocals F u5 gd.pos := hl.frame (by omega) (R05 .x2 (by decide)) (R05 .x3 (by decide)) (R05 .x4 (by decide))
            (fun a ha => (m5 a).trans (m04 a ha)) (by unfold t2Mem ADDR_UB ADDR_DS3 ADDR_SAVED2 MS_STATE MS_TAB_END ADDR_C2_CNT; rw [hH, hT, hL2, hW2, hL3]; rng <;> omega)
          obtain ⟨ha0, hb0, ka, kb⟩ := pairAt_children (by decide) (pair_frame (by decide) (by simp [ADDR_HT_HEAP_2757, htHeight]) u4_pair (rs := []) (fun a _ => m5 a) (by simp))
          have runA := againCopy3 hF8 hFms hFhi p5 hl5 ha0 hb0 ka kb (wdigs_frame (rs := []) (fun a _ => m5 a) u4_wd (by decide) (by simp))
          refine srun (m := 37000) s5 ?_ (by simp only [t2Chk.res]; omega)
          refine (SimRun.bind_flat (m₂ := 36500) runA fun u6 _ kA ⟨p6, hds6, r6, m6, hkA⟩ _ => ?_).conseq (by clear * -; omega) (fun _ _ _ h _ => h)
          have R06 : RegsPreserved hsClob s u6 := R05.trans r6 (fun _ h => h) (by decide)
          have hl6 : HsLocals F u6 gd.pos := hl5.frame (by omega) (r6 .x2 (by decide)) (r6 .x3 (by decide)) (r6 .x4 (by decide))
            m6 (by unfold ADDR_DS3; rw [hL3]; rng <;> omega)
          have m06_noc2 : MemEqOutside ((F + 104, F + 112) :: (ADDR_DS3, ADDR_DS3 + 8 * htL 3) :: (uMem ++ [(0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x40a0), (0x4100, 0x4228),
              (ADDR_SAVED2, ADDR_SAVED2 + 32 * htL 2 * htW 2), (ADDR_HT_HEAP_2757.toNat + 64, ADDR_HT_HEAP_2757.toNat + 128 * tip0 2),
              (MS_STATE, MS_TAB_END), (F - 304, F)])) s u6 := fun a ha => by
            have h6' : ∀ r ∈ [(0x1000, 0x1060), (ADDR_DS3, ADDR_DS3 + 8 * htL 3)], a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
              intro r hr
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl
              · exact ha _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (by simp [uMem]))))
              · exact ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
            rw [m6 a h6', m5,
              mT a (fun r hr => ha r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))),
              m03 a (fun r hr => ha r (by rcases List.mem_singleton.1 hr with rfl; exact List.mem_cons_self))]
          have env6 : Env u6 seed t3 gd := henv.frame m06_noc2
            (by unfold Free uMem ADDR_UB ADDR_DS3 ADDR_SAVED2 MS_STATE MS_TAB_END; simp only [List.cons_append, List.nil_append]; rw [hH, hT, hL2, hW2, hL3]; rng <;> omega)
          have hrc2_6 : RamCache2 u6 rej ram2 c2 := hrc2.frame m06_noc2
            (by unfold uMem ADDR_UB ADDR_DS3 ADDR_SAVED2 MS_STATE MS_TAB_END ADDR_C2_CNT; simp only [List.cons_append, List.nil_append]; rw [hH, hT, hL2, hW2, hL3]; rng <;> omega)
            (by unfold uMem ADDR_UB ADDR_DS3 ADDR_SAVED2 MS_STATE MS_TAB_END; simp only [List.cons_append, List.nil_append]; rw [hH, hT, hL2, hW2, hL3]; rng <;> omega)
          have hpair6 : PairAt u6 ADDR_HT_HEAP_2757 (htShape 2) q :=
            pair_frame (by decide) (by simp [ADDR_HT_HEAP_2757, htHeight]) u4_pair
              (rs := [(0x1000, 0x1060), (ADDR_DS3, ADDR_DS3 + 8 * htL 3)])
              (fun a ha => (m6 a ha).trans (m5 a))
              (by unfold ADDR_DS3; rw [hL3]; rng <;> omega)
          obtain ⟨u10, k10, c10, hk10, hc10, s10, p10, hrc2_new, wnon, wrem, wpath, wub, r10, m10⟩ :=
            t2_save_tail hF8 hFlo hFhi hrej p6 hl6 env6 hrc2_6 hlu hpair6 hds6 (decodeHWotsTarget_lt (by decide))
          have hds10 : DsAt u10 ADDR_DS3 ((decodeHWotsTarget 3 (auth0Strip 3 a3).2 ans).getD []) (htL 3) :=
            hds6.frame m10 (by unfold ADDR_DS3; rw [hL3]; omega) (by unfold ADDR_UB ADDR_C2_CNT ADDR_DS3; rw [hL3]; rng <;> omega)
          have hfl10 : u10.getMem (BitVec.ofNat 64 (F + 104)) = 1#64 :=
            (fr m10 (by omega) (by unfold ADDR_UB ADDR_C2_CNT; rng <;> omega)).trans
              ((fr m6 (by omega) (by unfold ADDR_DS3; rw [hL3]; rng <;> omega)).trans
                ((m5 _).trans ((fr mT (by omega) (by unfold uMem ADDR_UB ADDR_SAVED2 MS_STATE MS_TAB_END; simp only [List.cons_append, List.nil_append]; rw [hH, hT, hL2, hW2]; rng <;> omega)).trans ((m3 _).trans u2_flag))))
          have hsv10 : SavedAt u10 (BitVec.ofNat 64 ADDR_SAVED2) 2 tu.saved :=
            SavedAt.frame (by decide) m10
              (SavedAt.frame (by decide) m6 (SavedAt.frame (by decide) (rs := []) (fun a _ => m5 a) hsv4 (by decide) (by simp))
                (by decide) (by unfold ADDR_DS3 ADDR_SAVED2; rw [hL2, hW2, hL3]; rng <;> omega))
              (by decide) (by unfold ADDR_UB ADDR_C2_CNT ADDR_SAVED2; rw [hL2, hW2]; rng <;> omega)
          refine sdone s10 ⟨R06.trans r10 (fun _ h => h) (fun _ h => h), fun a ha => ?_, ?_,
            p10, ⟨_, hrc2_new⟩, hds10, decodeHWotsTarget_lt (by decide), wnon, wrem, wpath, wub, hfl10, hsv10⟩ (by clear * - hk10; omega)
          · unfold t2Mem at ha; rngat ha
            rw [m10 a (by rng <;> omega), m06_noc2 a (by unfold uMem ADDR_UB ADDR_DS3 ADDR_SAVED2 MS_STATE MS_TAB_END at *; simp only [List.cons_append, List.nil_append]; rw [hH, hT, hL2, hW2, hL3] at *; rng <;> omega)]
          · exact cost_mono (cost_pre (cost_add hkT (cost_pre (cost_add hkA (show Cost ⟨k10, c10, 0, 0⟩ c10 0 from ⟨by simp, by simp⟩)))))
              (by clear * - hk1 h26 hc10; simp only [t2Pre.res, t2MissPre.res, t2Chk.res]; omega)
              (by clear * -; omega)

/-! ### Stage 2: `hs_get_t1_run` (`hsP 141..235` or `hsP 476`, `x10 = 2`) -/

shrincs_block t1Pre := symRun {} (hsC 141 11) (hsP 141) 60
shrincs_block c1Bge := symRun {} (hsC 152 1) (hsP 152) 60
shrincs_block c1Cmp := symRun {} (hsC 153 2) (hsP 153) 60
shrincs_block c1Inc := symRun {} (hsC 155 3) (hsP 155) 60
shrincs_block t1HitPre := symRun {} (hsC 158 6) (hsP 158) 60
shrincs_block t1HitJmp := symRun {} (hsC 165 1) (hsP 165) 60
shrincs_block t1MissPre := symRun { noAlias := true } (hsC 166 10) (hsP 166) 60
shrincs_block t1Chk := symRun {} (hsC 177 1) (hsP 177) 60
shrincs_block t1Fail := symRun {} (hsC 178 2) (hsP 178) 60
shrincs_block t1SvPre := symRun { noAlias := true } (hsC 202 18) (hsP 202) 60
shrincs_block t1PathPre := symRun {} (hsC 221 4) (hsP 221) 60

private theorem c1_scan_loop {ram c1 : List ((Nat × Nat) × TreeCache)} {cap k3 k2 : Nat}
    (hk3 : k3 < htN 3) (hk2 : k2 < htN 2) :
    ∀ rem idx (s : MachineState),
      idx + rem = ram.length →
      RamCache1 s cap ram c1 →
      (∀ j < idx, (ram.getD j ((0, 0), dfltTC)).1 ≠ (k3, k2)) →
      s.pc = hsP 152 →
      s.getReg .x18 = BitVec.ofNat 64 (k3 * 2 ^ 9 + k2) →
      s.getReg .x19 = BitVec.ofNat 64 ram.length →
      s.getReg .x23 = BitVec.ofNat 64 (ADDR_C1 + idx * C1_STRIDE) →
      s.getReg .x24 = BitVec.ofNat 64 idx →
      s.getReg .x25 = BitVec.ofNat 64 C1_STRIDE →
      ∃ t k, k ≤ 6 * rem + 3 ∧ Steps signImage s k k t ∧
        RegsPreserved [.x5, .x23, .x24] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
        match ram.lookup (k3, k2) with
        | none => t.pc = hsP 166
        | some tc => ∃ idx' < ram.length, (ram.getD idx' ((0, 0), dfltTC)).2 = tc ∧
            t.pc = hsP 158 ∧ t.getReg .x23 = BitVec.ofNat 64 (ADDR_C1 + idx' * C1_STRIDE)
  | 0, idx, s, heq, hrc, hne, hpc, _, h19, _, h24, _ => by
      have hlen : idx = ram.length := by omega
      have h26 : ram.length ≤ 26 := by have := hrc.len; have := hrc.cap26; unfold REJ_CAP at *; omega
      have s1 := hs_steps 152 1 c1Bge (by decide) s hpc trivial
      set t1 := c1Bge.res.toState s
      have p1 : t1.pc = hsP 166 := by
        dsimp only [t1]; ev [c1Bge.res, h24, h19]
        have hlt : (BitVec.ofNat 64 idx).ult (BitVec.ofNat 64 ram.length) = false := by
          rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; simp [hlen]
        rw [hlt]; rfl
      have hlk : ram.lookup (k3, k2) = none := lookup_eq_none_of_all_ne ((0, 0), dfltTC) ram (k3, k2) (fun j hj => hne j (by omega))
      rw [hlk]
      exact ⟨t1, 1, by omega, s1, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, p1⟩
  | rem + 1, idx, s, heq, hrc, hne, hpc, h18, h19, h23, h24, h25 => by
      have hidx : idx < ram.length := by omega
      have h26 : ram.length ≤ 26 := by have := hrc.len; have := hrc.cap26; unfold REJ_CAP at *; omega
      have hA : ADDR_C1 = 0xe95000 := rfl
      have hS : C1_STRIDE = 0xa100 := rfl
      have hbase_bd : ADDR_C1 + idx * C1_STRIDE + 8 ≤ 2 ^ 24 := by
        have : idx * C1_STRIDE ≤ 26 * C1_STRIDE := Nat.mul_le_mul_right C1_STRIDE (by omega); omega
      have hbase8 : (ADDR_C1 + idx * C1_STRIDE) % 8 = 0 := by rw [hA, hS]; omega
      have s1 := hs_steps 152 1 c1Bge (by decide) s hpc trivial
      set t1 := c1Bge.res.toState s
      have p1 : t1.pc = hsP 153 := by
        dsimp only [t1]; ev [c1Bge.res, h24, h19]
        have hlt : (BitVec.ofNat 64 idx).ult (BitVec.ofNat 64 ram.length) = true := by
          rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
          exact decide_eq_true hidx
        rw [hlt]; rfl
      have r1 : RegsPreserved [] s t1 := SymState.regsPreserved rfl s _
      have m1 : ∀ a, t1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
      obtain ⟨he1, he2, _, hmem, _, _⟩ := hrc.ent idx hidx
      have s2 := hs_steps 153 2 c1Cmp (by decide) t1 p1 (by
        ev [c1Cmp.res, r1 .x23 (by decide), h23]; exact accN0 hbase8 hbase_bd)
      set t2 := c1Cmp.res.toState t1
      have r2 : RegsPreserved [.x5] t1 t2 := SymState.regsPreserved rfl t1 _
      have m2 : ∀ a, t2.getMem a = t1.getMem a := SymState.memEq_of_nil rfl t1 _
      by_cases hhit : (ram.getD idx ((0, 0), dfltTC)).1 = (k3, k2)
      · have p2 : t2.pc = hsP 158 := by
          dsimp only [t2]; ev [c1Cmp.res, r1 .x23 (by decide), r1 .x18 (by decide), h23, h18, m1, hmem, hhit]
          simp only [beq_self_eq_true, ite_true]
        have hlk : ram.lookup (k3, k2) = some (ram.getD idx ((0, 0), dfltTC)).2 :=
          lookup_eq_some_of_idx ((0, 0), dfltTC) ram idx (k3, k2) hidx hne hhit
        rw [hlk]
        exact ⟨t2, 3, by omega, s1.trans s2,
          r1.trans (c := [.x5, .x23, .x24]) r2 (by decide) (by decide),
          fun a => (m2 a).trans (m1 a), idx, hidx, rfl, p2,
          (r2 .x23 (by decide)).trans ((r1 .x23 (by decide)).trans h23)⟩
      · have hne_k : (ram.getD idx ((0, 0), dfltTC)).1.1 * 2 ^ 9 + (ram.getD idx ((0, 0), dfltTC)).1.2 ≠ k3 * 2 ^ 9 + k2 := by
          intro h; obtain ⟨ha, hb⟩ := key1_inj (by unfold htN at he2; exact he2) (by unfold htN at hk2; exact hk2) h
          exact hhit (Prod.ext ha hb)
        have hhe1 : (ram.getD idx ((0, 0), dfltTC)).1.1 < 412 := he1
        have hhe2 : (ram.getD idx ((0, 0), dfltTC)).1.2 < 512 := he2
        have hhk3 : k3 < 412 := hk3
        have hhk2 : k2 < 512 := hk2
        have p2 : t2.pc = hsP 155 := by
          dsimp only [t2]; ev [c1Cmp.res, r1 .x23 (by decide), r1 .x18 (by decide), h23, h18, m1, hmem]
          have hne_bv : (BitVec.ofNat 64 ((ram.getD idx ((0, 0), dfltTC)).1.1 * 2 ^ 9 + (ram.getD idx ((0, 0), dfltTC)).1.2) ==
              BitVec.ofNat 64 (k3 * 2 ^ 9 + k2)) = false :=
            beq_false_ne (ofNat_ne (by omega) (by omega) hne_k)
          rw [hne_bv]; simp only [Bool.false_eq_true, ite_false]
        have s3 := hs_steps 155 3 c1Inc (by decide) t2 p2 trivial
        set t3 := c1Inc.res.toState t2
        have p3 : t3.pc = hsP 152 := by dsimp only [t3]; ev [c1Inc.res]
        have r3 : RegsPreserved [.x23, .x24] t2 t3 := SymState.regsPreserved rfl t2 _
        have m3 : ∀ a, t3.getMem a = t2.getMem a := SymState.memEq_of_nil rfl t2 _
        have R03 : RegsPreserved [.x5, .x23, .x24] s t3 :=
          (r1.trans (c := [.x5, .x23, .x24]) r2 (by decide) (by decide)).trans r3 (fun _ h => h) (by decide)
        have M03 : ∀ a, t3.getMem a = s.getMem a := fun a => (m3 a).trans ((m2 a).trans (m1 a))
        have t3_23 : t3.getReg .x23 = BitVec.ofNat 64 (ADDR_C1 + (idx + 1) * C1_STRIDE) := by
          dsimp only [t3]; ev [c1Inc.res, r2 .x23 (by decide), r1 .x23 (by decide), r2 .x25 (by decide), r1 .x25 (by decide), h23, h25]
          congr 1; rw [Nat.add_mul, Nat.one_mul]; omega
        have t3_24 : t3.getReg .x24 = BitVec.ofNat 64 (idx + 1) := by
          dsimp only [t3]; ev [c1Inc.res, r2 .x24 (by decide), r1 .x24 (by decide), h24]
        obtain ⟨u, ku, hku, su, ru, mu, hres⟩ := c1_scan_loop hk3 hk2 rem (idx + 1) t3 (by omega)
          (hrc.frame (rs := []) (fun a _ => M03 a) (by simp) (by simp))
          (fun j hj => by
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hj) with hj' | rfl
            · exact hne j hj'
            · exact hhit)
          p3 ((R03 .x18 (by decide)).trans h18) ((R03 .x19 (by decide)).trans h19) t3_23 t3_24 ((R03 .x25 (by decide)).trans h25)
        exact ⟨u, 6 + ku, by omega, ((s1.trans s2).trans s3).trans su,
          R03.trans ru (fun _ h => h) (fun _ h => h), fun a => (mu a).trans (M03 a), hres⟩

/-- Memory ranges written by `hs_get_t1_run`. -/
def t1Mem (F : Nat) (p : HTPos) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x10b0, 0x10c0), (0x1240, 0x1310), (0x1600, 0x1780), (0x1a28, 0x1a30),
   (mnodeA (laySlot p 1), mnodeA (laySlot p 1) + 32 * nP p 1),
   (0x3600, 0x38d0), (0x4000, 0x40a0), (0x4100, 0x4228), (ADDR_UB, ADDR_UB + 0xb8),
   (ADDR_DS2, ADDR_DS2 + 176),
   (ADDR_SAVED1, ADDR_SAVED1 + 32 * htL 1 * htW 1),
   (ADDR_HT_HEAP_2757.toNat + 64, ADDR_HT_HEAP_2757.toNat + 128 * tip0 1),
   (MS_STATE, MS_TAB_END), (ADDR_C1_CNT, ADDR_C1_CNT + 8),
   (ADDR_C1, ADDR_C1 + 26 * C1_STRIDE), (F - 304, F), (F + 112, F + 120)]

theorem t1Mem_free {F : Nat} {p : HTPos} (hFlo : 0xfa0000 ≤ F) (hFhi : F + 256 ≤ RO_R0) :
    ∀ r ∈ t1Mem F p, Free r := by
  have hR : RO_R0 = 0xffe4f0 := rfl
  have hH : ADDR_HT_HEAP_2757.toNat = 0xd0000 := rfl
  have hT1 : tip0 1 = 992 := rfl
  obtain ⟨_, _, _, _, hpe, _, _, _, _, _⟩ := pos_nums p (l := 1) (by decide)
  have hmn : 0x30a0 ≤ mnodeA (laySlot p 1) ∧ mnodeA (laySlot p 1) + 32 * nP p 1 ≤ 0x3540 := by
    unfold mnodeA pEnd at *; omega
  unfold t1Mem Free ADDR_UB ADDR_DS2 ADDR_SAVED1 MS_STATE MS_TAB_END ADDR_C1_CNT ADDR_C1 C1_STRIDE htL htW
  rw [hH, hT1]; rng <;> omega

private theorem t1_tail {v : MachineState} {F : Nat} {seed : BitVec 128} {t3 : Scheme.Top} {gd : GoodDigest} {p1 : VT × VT}
    (hF8 : F % 8 = 0) (hFlo : 0xfa0000 ≤ F) (hFhi : F + 256 ≤ RO_R0)
    (pvp : v.pc = hsP 221) (vhl : HsLocals F v gd.pos) (venv : Env v seed t3 gd)
    (vpair : PairAt v ADDR_HT_HEAP_2757 (htShape 1) p1) :
    ∃ w k cyc, k ≤ 1200 ∧ cyc ≤ 1200 ∧ Steps signImage v k cyc w ∧ w.pc = hsP 235 ∧
      let o1 := authPath 1 (gd.pos.leafAt 1) p1
      let a1 := o1.1.getD 0 0
      NonceAt w 1 o1.2 ∧
      W2At w (ADDR_CARRY + BitVec.ofNat 64 (16 * 2)) (auth0Strip 1 a1).1 ∧
      (∀ j < nP gd.pos 1, NodeAt w (BitVec.ofNat 64 (mnodeA (laySlot gd.pos 1 + j))) (o1.1.getD (j + 1) 0)) ∧
      UBAt w 0 (htTree 1 gd.pos.nat) (gd.pos.leafAt 1) (auth0Strip 1 a1).2 (BitVec.ofNat 64 (RODATA_LO + 128 * 1)) ∧
      RegsPreserved hsClob v w ∧
      MemEqOutside [(0x10b0, 0x10c0), (0x1a28, 0x1a30), (mnodeA (laySlot gd.pos 1), mnodeA (laySlot gd.pos 1) + 32 * nP gd.pos 1), (ADDR_UB, ADDR_UB + 0xb8)] v w := by
  have hRO : RO_R0 = 0xffe4f0 := rfl
  have hFms : MS_TAB_END ≤ F := by unfold MS_TAB_END; omega
  have hlf1 : gd.pos.leafAt 1 < htN 1 := (pos_nums gd.pos (l := 1) (by decide)).1
  have sp0 := hs_steps 221 4 t1PathPre (by decide) v pvp (by
    ev [t1PathPre.res, vhl.r2]
    exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩)
  set v1 := t1PathPre.res.toState v
  have vp1 : v1.pc = hsP 225 := by dsimp only [v1]; ev [t1PathPre.res]
  have vr1 : RegsPreserved [.x10, .x11, .x12, .x13] v v1 := SymState.regsPreserved rfl v _
  have vm1 : ∀ a, v1.getMem a = v.getMem a := SymState.memEq_of_nil rfl v _
  obtain ⟨v2, sp2, vp2, vra2, vr2, vm2⟩ := call_step
    (mk_hs_call (idx := 225) (w := 0x3f4000ef#32) (tgt := SG_PC_hs_path) (by decide +kernel) (by decide +kernel) rfl (by decide)) v1 vp1
  have vr12 : RegsPreserved [.x1, .x10, .x11, .x12, .x13] v v2 := vr1.trans vr2 (by decide) (by decide)
  have vm12 : ∀ a, v2.getMem a = v.getMem a := fun a => (vm2 a).trans (vm1 a)
  obtain ⟨olen, omer, ha1_mk, hmerD, olenDrop, ha0, hsib, hnon⟩ := path_of_pair (H := ADDR_HT_HEAP_2757.toNat) (by decide) hlf1
    (pair_frame (by decide) (by simp [ADDR_HT_HEAP_2757, htHeight]) vpair (rs := []) (fun a _ => vm12 a) (by simp))
  obtain ⟨_, _, _, _, hpe1, _, hnp9, _, _, _⟩ := pos_nums gd.pos (l := 1) (by decide)
  obtain ⟨_, _, _, hlfN1, hdiv1, hpl1⟩ := route_ok 1 (by decide) (gd.pos.leafAt 1) hlf1
  have hD1 : mnodeA (laySlot gd.pos 1) + 32 * nP gd.pos 1 ≤ 0x4000 := by unfold mnodeA pEnd at *; omega
  have hN1 : lfN 1 (gd.pos.leafAt 1) / 2 ^ (nP gd.pos 1 + 1) = 1 := by
    have : nP gd.pos 1 + 1 = pathLen 1 (gd.pos.leafAt 1) := by unfold nP; omega
    rwa [this]
  have olenDrop' : ((authPath 1 (gd.pos.leafAt 1) p1).1.drop 1).length = nP gd.pos 1 := olenDrop
  obtain ⟨v3, sp3, vp3, v3_10, v3_11, v3_non, v3_nd, vr3, vm3⟩ := pathHT_run
    (l := 1) (H := ADDR_HT_HEAP_2757.toNat) (D := mnodeA (laySlot gd.pos 1)) (e := lfN 1 (gd.pos.leafAt 1))
    (N := nP gd.pos 1) (a0 := (authPath 1 (gd.pos.leafAt 1) p1).1.getD 0 0)
    (hiSibs := (authPath 1 (gd.pos.leafAt 1) p1).1.drop 1) (v := BitVec.ofNat 64 (authPath 1 (gd.pos.leafAt 1) p1).2)
    (by decide) (by decide) (by decide) (by decide) (by unfold mnodeA; omega) (by unfold mnodeA; omega) hD1 hlfN1 hN1 hmerD olenDrop' vp2
    (by rw [vr2 .x10 (by decide)]; dsimp only [v1]; ev [t1PathPre.res])
    (by rw [vr2 .x11 (by decide)]; dsimp only [v1]; ev [t1PathPre.res]; decide)
    (by rw [vr2 .x12 (by decide)]; dsimp only [v1]; ev [t1PathPre.res, vhl.r2]; exact vhl.heapIdx 1 (by decide))
    (by rw [vr2 .x13 (by decide)]; dsimp only [v1]; ev [t1PathPre.res, vhl.r2]; exact vhl.slotBase 1 (by decide))
    hnon ha0 hsib
  have vp3' : v3.pc = hsP 226 := by rw [vp3, vra2]; decide
  have vm3' : MemEqOutside [(0x1a28, 0x1a30), (mnodeA (laySlot gd.pos 1), mnodeA (laySlot gd.pos 1) + 32 * nP gd.pos 1)] v v3 :=
    fun a ha => (vm3 a (by rngat ha; rng <;> omega)).trans (vm12 a)
  have vr13 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x28, .x29] v v3 :=
    vr12.trans vr3 (by decide) (by decide)
  have v3hl : HsLocals F v3 gd.pos := vhl.frame (by omega) (vr13 .x2 (by decide)) (vr13 .x3 (by decide)) (vr13 .x4 (by decide))
    vm3' (by unfold mnodeA pEnd at *; rng <;> omega)
  have v3env : Env v3 seed t3 gd := venv.frame vm3' (by
    have hmn : 0x30a0 ≤ mnodeA (laySlot gd.pos 1) ∧ mnodeA (laySlot gd.pos 1) + 32 * nP gd.pos 1 ≤ 0x3540 := by
      unfold mnodeA pEnd at *; omega
    unfold Free; rng <;> omega)
  obtain ⟨w, kw, cw, hkw, hcw, sw, pw, wrem, wub, wr, wm⟩ := stripUb1 hF8 hFms hFhi vp3' v3hl v3env v3_10 v3_11 ha1_mk
  refine ⟨w, 4 + 1 + (19 + 12 * nP gd.pos 1) + kw, 4 + 1 + (19 + 12 * nP gd.pos 1) + cw,
    by omega, by omega, ((sp0.trans sp2).trans sp3).trans sw, pw, ?_, wrem, ?_, wub,
    vr13.trans wr (by decide) (by decide), fun a ha => ?_⟩
  · unfold NonceAt
    rw [show ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (4 + 1)) = BitVec.ofNat 64 (0x1a20 + 8 * 1) from rfl]
    exact (fr wm (by decide) (by unfold ADDR_UB; rng <;> omega)).trans v3_non
  · intro j hj
    have hmn : mnodeA (laySlot gd.pos 1 + j) = mnodeA (laySlot gd.pos 1) + 32 * j := by unfold mnodeA; omega
    have hmn_j : mnodeA (laySlot gd.pos 1 + j) + 24 < 2 ^ 64 := by unfold mnodeA pEnd at *; omega
    have hnd := v3_nd j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_drop, show 1 + j = j + 1 from by omega, ← List.getD_eq_getElem?_getD, ← hmn] at hnd
    exact node_frame wm hnd hmn_j (by unfold ADDR_UB mnodeA pEnd at *; rng <;> omega)
  · rngat ha
    rw [wm a (by unfold ADDR_UB at *; rng <;> omega), vm3' a (by rng <;> omega)]

private theorem t1_save_tail {u6 : MachineState} {F rej : Nat} {seed : BitVec 128} {t3 : Scheme.Top} {gd : GoodDigest}
    {q : VT × VT} {ds2 : List Nat} {ram1 c1 : List ((Nat × Nat) × TreeCache)}
    (hF8 : F % 8 = 0) (hFlo : 0xfa0000 ≤ F) (hFhi : F + 256 ≤ RO_R0) (hrej : rej ≤ REJ_CAP)
    (p6 : u6.pc = hsP 202) (hl6 : HsLocals F u6 gd.pos) (env6 : Env u6 seed t3 gd)
    (hrc1_6 : RamCache1 u6 rej ram1 c1) (hlu : ram1.lookup (gd.pos.leafAt 3, gd.pos.leafAt 2) = none)
    (hpair6 : PairAt u6 ADDR_HT_HEAP_2757 (htShape 1) q)
    (hds6 : DsAt u6 ADDR_DS2 ds2 (htL 2)) (hds2b : ∀ c, ds2.getD c 0 < htW 2) :
    ∃ u10 k10 c10, k10 ≤ 30000 ∧ c10 ≤ 30000 ∧ Steps signImage u6 k10 c10 u10 ∧ u10.pc = hsP 235 ∧
      let k1 := (gd.pos.leafAt 3, gd.pos.leafAt 2)
      let tc1 : TreeCache := ⟨q, ds2⟩
      let o1 := authPath 1 (gd.pos.leafAt 1) q
      let a1 := o1.1.getD 0 0
      RamCache1 u10 (rej + 1) (ram1 ++ [(k1, tc1)]) ((k1, tc1) :: c1) ∧
      NonceAt u10 1 o1.2 ∧
      W2At u10 (ADDR_CARRY + BitVec.ofNat 64 (16 * 2)) (auth0Strip 1 a1).1 ∧
      (∀ j < nP gd.pos 1, NodeAt u10 (BitVec.ofNat 64 (mnodeA (laySlot gd.pos 1 + j))) (o1.1.getD (j + 1) 0)) ∧
      UBAt u10 0 (htTree 1 gd.pos.nat) (gd.pos.leafAt 1) (auth0Strip 1 a1).2 (BitVec.ofNat 64 (RODATA_LO + 128 * 1)) ∧
      RegsPreserved hsClob u6 u10 ∧
      MemEqOutside [(0x10b0, 0x10c0), (0x1a28, 0x1a30), (mnodeA (laySlot gd.pos 1), mnodeA (laySlot gd.pos 1) + 32 * nP gd.pos 1),
        (ADDR_UB, ADDR_UB + 0xb8), (ADDR_C1_CNT, ADDR_C1_CNT + 8), (ADDR_C1, ADDR_C1 + 26 * C1_STRIDE)] u6 u10 := by
  have hRO : RO_R0 = 0xffe4f0 := rfl
  have hH : ADDR_HT_HEAP_2757.toNat = 0xd0000 := rfl
  have hA : ADDR_C1 = 0xe95000 := rfl
  have hS : C1_STRIDE = 0xa100 := rfl
  have hT : tip0 1 = 992 := rfl
  have hL2 : htL 2 = 21 := rfl
  have hlf3 : gd.pos.leafAt 3 < htN 3 := (pos_nums gd.pos (l := 3) (by decide)).1
  have hlf2 : gd.pos.leafAt 2 < htN 2 := (pos_nums gd.pos (l := 2) (by decide)).1
  have hlen25 : ram1.length ≤ 25 := by have := hrc1_6.len; unfold REJ_CAP at *; omega
  obtain ⟨_, _, _, _, hpe1, _, _, _, _, _⟩ := pos_nums gd.pos (l := 1) (by decide)
  have hmn1 : 0x30a0 ≤ mnodeA (laySlot gd.pos 1) ∧ mnodeA (laySlot gd.pos 1) + 32 * nP gd.pos 1 ≤ 0x3540 := by
    unfold mnodeA pEnd at *; omega
  have s7 := hs_steps' 202 18 t1SvPre (by decide) u6 p6 (by
    ev [t1SvPre.res, hl6.r2]
    repeat' (first | constructor | exact ofNat_ne (by omega) (by omega) (by omega) | exact accN0 (by omega) (by omega)))
  set u7 := t1SvPre.res.toState u6
  have p7 : u7.pc = hsP 220 := by dsimp only [u7]; ev [t1SvPre.res]
  have r7 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14] u6 u7 := SymState.regsPreserved rfl u6 _
  have m7 : MemEqOutside [(ADDR_C1_CNT, ADDR_C1_CNT + 8)] u6 u7 := SymState.memEqOutside u6 _ fun kv hkv a ha => by
    simp only [t1SvPre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl; rintro rfl; have := ha _ List.mem_cons_self
    simp only [Addr.eval, E.eval, BinOp.eval, RegFile.get, bv_ofNat_add, BitVec.add_zero] at this
    rw [bv_ofNat_toNat_of_lt (by decide)] at this; unfold ADDR_C1_CNT at this; omega
  have u7_cnt : u7.getMem (BitVec.ofNat 64 ADDR_C1_CNT) = BitVec.ofNat 64 (ram1.length + 1) := by
    dsimp only [u7]; ev [t1SvPre.res, hrc1_6.cnt]; rfl
  have hEnew_hi : ADDR_C1 + ram1.length * C1_STRIDE + 256 + 40 * tip0 1 ≤ 2 ^ 24 := by
    have : ram1.length * C1_STRIDE ≤ 25 * C1_STRIDE := Nat.mul_le_mul_right C1_STRIDE hlen25; omega
  have hEnew_in : ADDR_C1 + ram1.length * C1_STRIDE + 256 + 40 * tip0 1 ≤ ADDR_C1 + 26 * C1_STRIDE := by
    have : (ram1.length + 1) * C1_STRIDE ≤ 26 * C1_STRIDE := Nat.mul_le_mul_right C1_STRIDE (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have u7_10 : u7.getReg .x10 = BitVec.ofNat 64 (ADDR_C1 + ram1.length * C1_STRIDE) := by
    dsimp only [u7]; ev [t1SvPre.res, hrc1_6.cnt]
    have hmul : BitVec.ofNat 64 ram1.length * 41216#64 = BitVec.ofNat 64 (ram1.length * C1_STRIDE) := by
      rw [show (41216#64 : Word) = BitVec.ofNat 64 C1_STRIDE from rfl, BitVec.ofNat_mul]
    rw [hmul, show (15290368#64 : Word) = BitVec.ofNat 64 ADDR_C1 from rfl, BitVec.add_comm, bv_ofNat_add]
  have u7_14 : u7.getReg .x14 = BitVec.ofNat 64 (gd.pos.leafAt 3 * 2 ^ 9 + gd.pos.leafAt 2) := by
    dsimp only [u7]; ev [t1SvPre.res, hl6.r2, hl6.lf 3 (by decide), hl6.lf 2 (by decide)]
    exact key1_or (by unfold htN at hlf3; exact hlf3) (by unfold htN at hlf2; exact hlf2)
  obtain ⟨u8, s8, p8, ra8, r8, m8⟩ := call_step
    (mk_hs_call (idx := 220) (w := 0x044010ef#32) (tgt := SG_PC_cache_io) (by decide +kernel) (by decide +kernel) rfl (by decide)) u7 p7
  have m68 : MemEqOutside [(ADDR_C1_CNT, ADDR_C1_CNT + 8)] u6 u8 := fun a ha => (m8 a).trans (m7 a ha)
  have hpair8 : PairAt u8 ADDR_HT_HEAP_2757 (htShape 1) q :=
    pair_frame (by decide) (by simp [ADDR_HT_HEAP_2757, htHeight]) hpair6 m68
      (by unfold ADDR_C1_CNT htHeight; rng; omega)
  obtain ⟨u9, s9, p9, u9_key, u9_ds, u9_pair, r9, m9⟩ := cacheSave_run (l := 1)
    (entry := ADDR_C1 + ram1.length * C1_STRIDE) (heap := ADDR_HT_HEAP_2757.toNat) (dsSrc := ADDR_DS2)
    (key := BitVec.ofNat 64 (gd.pos.leafAt 3 * 2 ^ 9 + gd.pos.leafAt 2)) (p := q)
    (by decide) p8 (by rw [hA, hS]; omega) (by decide) (by decide) hEnew_hi (by decide) (by decide)
    (by unfold ADDR_DS2; omega) (by rw [hH]; omega)
    (by rw [r8 .x10 (by decide)]; exact u7_10)
    (by rw [r8 .x11 (by decide)]; dsimp only [u7]; ev [t1SvPre.res]; decide)
    (by rw [r8 .x12 (by decide)]; dsimp only [u7]; ev [t1SvPre.res, hT])
    (by rw [r8 .x13 (by decide)]; dsimp only [u7]; ev [t1SvPre.res])
    (by rw [r8 .x14 (by decide)]; exact u7_14)
    hpair8
  have p9' : u9.pc = hsP 221 := by rw [p9, ra8]; decide
  have R69 : RegsPreserved hsClob u6 u9 :=
    (r7.trans (c := hsClob) r8 (by decide) (by decide)).trans r9 (fun _ h => h) (by decide)
  have m69 : MemEqOutside [(ADDR_C1_CNT, ADDR_C1_CNT + 8),
      (ADDR_C1 + ram1.length * C1_STRIDE, ADDR_C1 + ram1.length * C1_STRIDE + 256 + 40 * tip0 1)] u6 u9 :=
    fun a ha => by rngat ha; rw [m9 a (by rng; omega), m68 a (by rng; omega)]
  have hl9 : HsLocals F u9 gd.pos := hl6.frame (by omega) (R69 .x2 (by decide)) (R69 .x3 (by decide)) (R69 .x4 (by decide))
    m69 (by unfold ADDR_C1_CNT; rng <;> omega)
  have env9 : Env u9 seed t3 gd := env6.frame m69 (by unfold Free ADDR_C1_CNT; rng <;> omega)
  have hpair9 : PairAt u9 ADDR_HT_HEAP_2757 (htShape 1) q :=
    pair_frame (by decide) (by simp [ADDR_HT_HEAP_2757, htHeight]) hpair8 m9
      (by simp only [htHeight]; rng; omega)
  have hrc1_9 : RamCache1 u9 (rej + 1) (ram1 ++ [((gd.pos.leafAt 3, gd.pos.leafAt 2), ⟨q, ds2⟩)]) (((gd.pos.leafAt 3, gd.pos.leafAt 2), ⟨q, ds2⟩) :: c1) :=
    hrc1_6.append hrej hlf3 hlf2 hlu hds2b m69
      ((fr m9 (by decide) (by unfold ADDR_C1_CNT; rng; omega)).trans ((m8 _).trans u7_cnt))
      u9_key
      (fun c hc => by
        rw [u9_ds c (by omega),
          fr m68 (by unfold ADDR_DS2; omega) (by unfold ADDR_C1_CNT ADDR_DS2; rng; omega),
          hds6 c hc])
      u9_pair
  obtain ⟨u10, k10, c10, hk10, hc10, s10, p10, wnon, wrem, wpath, wub, r10, m10⟩ :=
    t1_tail hF8 hFlo hFhi p9' hl9 env9 hpair9
  have hrc1_10 : RamCache1 u10 (rej + 1) (ram1 ++ [((gd.pos.leafAt 3, gd.pos.leafAt 2), ⟨q, ds2⟩)]) (((gd.pos.leafAt 3, gd.pos.leafAt 2), ⟨q, ds2⟩) :: c1) :=
    hrc1_9.frame m10 (by unfold ADDR_C1_CNT ADDR_UB; rng <;> omega) (by unfold ADDR_UB; rng <;> omega)
  refine ⟨u10, 18 + 1 + (122 + 27 * tip0 1) + k10, 21 + 1 + (122 + 27 * tip0 1) + c10,
    by omega, by omega, ((s7.trans s8).trans s9).trans s10, p10, hrc1_10, wnon, wrem, wpath, wub,
    R69.trans r10 (fun _ h => h) (fun _ h => h), fun a ha => ?_⟩
  rngat ha; rw [m10 a (by rng <;> omega), m69 a (by rng <;> omega)]

set_option maxHeartbeats 400000 in
theorem hs_get_t1_run (hTree : HtTreeUSpec)
    {s : MachineState} {F rej : Nat} {seed : BitVec 128} {t3 : Scheme.Top} {gd : GoodDigest}
    {a2 : Node} {ram1 c1 : List ((Nat × Nat) × TreeCache)}
    (hF8 : F % 8 = 0) (hFlo : 0xfa0000 ≤ F) (hFhi : F + 256 ≤ RO_R0) (hrej : rej ≤ REJ_CAP)
    (hpc : s.pc = hsP 141) (hl : HsLocals F s gd.pos) (henv : Env s seed t3 gd)
    (hrc1 : RamCache1 s rej ram1 c1)
    (hub : UBAt s 1 (htTree 2 gd.pos.nat) (gd.pos.leafAt 2) (auth0Strip 2 a2).2 (BitVec.ofNat 64 (RODATA_LO + 128 * 2))) :
    SimRun signImage s (getTreeS (againU fullUP) seed gd.pos 1 a2 (c1.lookup (gd.pos.leafAt 3, gd.pos.leafAt 2)))
      (trCyc 1 + msCyc 1 + PC * mTop 1 + trBl 1 + mTop 1 + 65000) (fun t r cst =>
      RegsPreserved hsClob s t ∧ MemEqOutside (t1Mem F gd.pos) s t ∧
      Cost cst (trCyc 1 + msCyc 1 + PC * mTop 1 + 65000) (trBl 1 + mTop 1 + 1) ∧
      match r with
      | .inl c => c = 2 ∧ t.pc = hsP 476 ∧ t.getReg .x10 = 2#64 ∧ RamCache1 t rej ram1 c1
      | .inr t1 => t.pc = hsP 235 ∧
          let k1 := (gd.pos.leafAt 3, gd.pos.leafAt 2)
          let tc1 : TreeCache := ⟨t1.pair, t1.dsUp⟩
          let o1 := authPath 1 (gd.pos.leafAt 1) t1.pair
          let a1 := o1.1.getD 0 0
          (∃ ram1', RamCache1 t (rej + 1) ram1' ((k1, tc1) :: c1)) ∧
          DsAt t ADDR_DS2 t1.dsUp (htL 2) ∧ (∀ c, t1.dsUp.getD c 0 < htW 2) ∧
          NonceAt t 1 o1.2 ∧
          W2At t (ADDR_CARRY + BitVec.ofNat 64 (16 * 2)) (auth0Strip 1 a1).1 ∧
          (∀ j < nP gd.pos 1, NodeAt t (BitVec.ofNat 64 (mnodeA (laySlot gd.pos 1 + j))) (o1.1.getD (j + 1) 0)) ∧
          UBAt t 0 (htTree 1 gd.pos.nat) (gd.pos.leafAt 1) (auth0Strip 1 a1).2 (BitVec.ofNat 64 (RODATA_LO + 128 * 1)) ∧
          match t1.saved with
          | none => t.getMem (BitVec.ofNat 64 (F + 112)) = 0#64
          | some sv => t.getMem (BitVec.ofNat 64 (F + 112)) = 1#64 ∧ SavedAt t (BitVec.ofNat 64 ADDR_SAVED1) 1 sv) := by
  have hRO : RO_R0 = 0xffe4f0 := rfl
  have hH : ADDR_HT_HEAP_2757.toNat = 0xd0000 := rfl
  have hA : ADDR_C1 = 0xe95000 := rfl
  have hS : C1_STRIDE = 0xa100 := rfl
  have hT : tip0 1 = 992 := rfl
  have hL2 : htL 2 = 21 := rfl
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hlf3 : gd.pos.leafAt 3 < htN 3 := (pos_nums gd.pos (l := 3) (by decide)).1
  have hlf2 : gd.pos.leafAt 2 < htN 2 := (pos_nums gd.pos (l := 2) (by decide)).1
  have hlf1 : gd.pos.leafAt 1 < htN 1 := (pos_nums gd.pos (l := 1) (by decide)).1
  have h26 : ram1.length ≤ 26 := by have := hrc1.len; have := hrc1.cap26; unfold REJ_CAP at *; omega
  have hFms : MS_TAB_END ≤ F := by unfold MS_TAB_END; omega
  obtain ⟨_, _, _, _, hpe1, _, _, _, _, _⟩ := pos_nums gd.pos (l := 1) (by decide)
  have hmn1 : 0x30a0 ≤ mnodeA (laySlot gd.pos 1) ∧ mnodeA (laySlot gd.pos 1) + 32 * nP gd.pos 1 ≤ 0x3540 := by
    unfold mnodeA pEnd at *; omega
  have s0 := hs_steps 141 11 t1Pre (by decide) s hpc (by
    ev [t1Pre.res, hl.r2]
    exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩)
  set u0 := t1Pre.res.toState s
  have p0 : u0.pc = hsP 152 := by dsimp only [u0]; ev [t1Pre.res]
  have r0 : RegsPreserved [.x5, .x6, .x18, .x19, .x23, .x24, .x25] s u0 := SymState.regsPreserved rfl s _
  have m0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  obtain ⟨u1, k1, hk1, s1, r1, m1, hsc⟩ := c1_scan_loop hlf3 hlf2 ram1.length 0 u0 (by omega)
    (hrc1.frame (rs := []) (fun a _ => m0 a) (by simp) (by simp))
    (fun j hj => absurd hj (Nat.not_lt_zero _)) p0
    (by dsimp only [u0]; ev [t1Pre.res, hl.r2, hl.lf 3 (by decide), hl.lf 2 (by decide)]
        exact key1_or (by unfold htN at hlf3; exact hlf3) (by unfold htN at hlf2; exact hlf2))
    (by dsimp only [u0]; ev [t1Pre.res]; exact hrc1.cnt)
    (by dsimp only [u0]; ev [t1Pre.res]; decide)
    (by dsimp only [u0]; ev [t1Pre.res])
    (by dsimp only [u0]; ev [t1Pre.res])
  have R01 : RegsPreserved [.x5, .x6, .x18, .x19, .x23, .x24, .x25] s u1 := r0.trans r1 (fun _ h => h) (by decide)
  have M01 : ∀ a, u1.getMem a = s.getMem a := fun a => (m1 a).trans (m0 a)
  have hlk := hrc1.lk (gd.pos.leafAt 3, gd.pos.leafAt 2)
  rw [← hlk]
  cases hlu : ram1.lookup (gd.pos.leafAt 3, gd.pos.leafAt 2) with
  | some tc1 =>
      rw [hlu] at hsc
      obtain ⟨idx, hidx, htc, p1, u1_23⟩ := hsc
      obtain ⟨_, _, hedsb, _, heds, hepair⟩ := hrc1.ent idx hidx
      rw [htc] at hedsb heds hepair
      have hL2 : htL 2 = 21 := rfl
      have hE_hi : ADDR_C1 + idx * C1_STRIDE + 256 + 40 * tip0 1 ≤ 2 ^ 24 := by
        have : idx * C1_STRIDE ≤ 25 * C1_STRIDE := Nat.mul_le_mul_right C1_STRIDE (by omega); omega
      have hE_in : ADDR_C1 + idx * C1_STRIDE + 256 + 40 * tip0 1 ≤ ADDR_C1 + 26 * C1_STRIDE := by
        have : (idx + 1) * C1_STRIDE ≤ 26 * C1_STRIDE := Nat.mul_le_mul_right C1_STRIDE (by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      have s2 := hs_steps 158 6 t1HitPre (by decide) u1 p1 (by
        ev [t1HitPre.res, R01 .x2 (by decide), hl.r2]; exact accN0 (by omega) (by omega))
      set u2 := t1HitPre.res.toState u1
      have p2 : u2.pc = hsP 164 := by dsimp only [u2]; ev [t1HitPre.res]
      have r2 : RegsPreserved [.x10, .x11, .x12, .x13] u1 u2 := SymState.regsPreserved rfl u1 _
      have m2 : MemEqOutside [(F + 112, F + 120)] u1 u2 := SymState.memEqOutside u1 _ fun kv hkv a ha => by
        simp only [t1HitPre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl; rintro rfl; have := ha _ List.mem_cons_self
        simp only [Addr.eval, E.eval, BinOp.eval, RegFile.get, R01 .x2 (by decide), hl.r2, bv_ofNat_add] at this
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
      have u2_flag : u2.getMem (BitVec.ofNat 64 (F + 112)) = 0#64 := by
        dsimp only [u2]; ev [t1HitPre.res, R01 .x2 (by decide), hl.r2]; rfl
      obtain ⟨u3, s3, p3, ra3, r3, m3⟩ := call_step
        (mk_hs_call (idx := 164) (w := 0x1a8010ef#32) (tgt := cioP 33) (by decide +kernel) (by decide +kernel) rfl (by decide)) u2 p2
      have m13 : MemEqOutside [(F + 112, F + 120)] s u3 := fun a ha => (m3 a).trans ((m2 a ha).trans (M01 a))
      obtain ⟨u4, s4, p4, u4_ds, u4_pair, r4, m4⟩ := cacheLoad_run (l := 1)
        (entry := ADDR_C1 + idx * C1_STRIDE) (heap := ADDR_HT_HEAP_2757.toNat) (dsDst := ADDR_DS2) (p := tc1.pair)
        (by decide) p3 (by rw [hA, hS]; omega) (by decide) (by decide) hE_hi (by decide) (by decide)
        (by unfold ADDR_DS2; omega) (by omega) (by unfold ADDR_DS2; omega)
        (by rw [r3 .x10 (by decide)]; dsimp only [u2]; ev [t1HitPre.res, u1_23])
        (by rw [r3 .x11 (by decide)]; dsimp only [u2]; ev [t1HitPre.res]; decide)
        (by rw [r3 .x12 (by decide)]; dsimp only [u2]; ev [t1HitPre.res, hT])
        (by rw [r3 .x13 (by decide)]; dsimp only [u2]; ev [t1HitPre.res])
        (CompactPairAt.frame (by decide) (by omega) m13 hepair (by rng; omega))
      have p4' : u4.pc = hsP 165 := by rw [p4, ra3]; decide
      have s5 := hs_steps 165 1 t1HitJmp (by decide) u4 p4' trivial
      set u5 := t1HitJmp.res.toState u4
      have p5 : u5.pc = hsP 221 := by dsimp only [u5]; ev [t1HitJmp.res]
      have r5 : RegsPreserved [] u4 u5 := SymState.regsPreserved rfl u4 _
      have m5 : ∀ a, u5.getMem a = u4.getMem a := SymState.memEq_of_nil rfl u4 _
      have R05 : RegsPreserved hsClob s u5 :=
        (((R01.trans (c := hsClob) r2 (by decide) (by decide)).trans (c := hsClob) r3 (fun _ h => h) (by decide)).trans
          (c := hsClob) r4 (fun _ h => h) (by decide)).trans r5 (fun _ h => h) (by decide)
      have m15 : MemEqOutside [(ADDR_DS2, ADDR_DS2 + 176), (ADDR_HT_HEAP_2757.toNat + 64, ADDR_HT_HEAP_2757.toNat + 64 * tip0 1), (F + 112, F + 120)] s u5 :=
        fun a ha => by rngat ha; rw [m5, m4 a (by rng <;> omega), m13 a (by rng <;> omega)]
      have hl5 : HsLocals F u5 gd.pos := hl.frame (by omega) (R05 .x2 (by decide)) (R05 .x3 (by decide)) (R05 .x4 (by decide))
        m15 (by unfold ADDR_DS2; rng <;> omega)
      have env5 : Env u5 seed t3 gd := henv.frame m15 (by unfold Free ADDR_DS2; rng <;> omega)
      obtain ⟨u6, k6, c6, hk6, hc6, s6, p6, wnon, wrem, wpath, wub, r6, m6⟩ :=
        t1_tail hF8 hFlo hFhi p5 hl5 env5 (pair_frame (by decide) (by simp [ADDR_HT_HEAP_2757, htHeight]) u4_pair (rs := []) (fun a _ => m5 a) (by simp))
      have m06 : MemEqOutside (t1Mem F gd.pos) s u6 := fun a ha => by
        unfold t1Mem at ha; rngat ha
        rw [m6 a (by rng <;> omega), m15 a (by unfold ADDR_DS2 at *; rng <;> omega)]
      have hrc1_6 : RamCache1 u6 (rej + 1) ram1 (((gd.pos.leafAt 3, gd.pos.leafAt 2), tc1) :: c1) := by
        have hfr := hrc1.frame (rs := [(0x10b0, 0x10c0), (0x1a28, 0x1a30), (mnodeA (laySlot gd.pos 1), mnodeA (laySlot gd.pos 1) + 32 * nP gd.pos 1),
              (ADDR_UB, ADDR_UB + 0xb8), (ADDR_DS2, ADDR_DS2 + 176), (ADDR_HT_HEAP_2757.toNat + 64, ADDR_HT_HEAP_2757.toNat + 64 * tip0 1),
              (F + 112, F + 120)])
            (fun a ha => by rngat ha; rw [m6 a (by rng <;> omega), m15 a (by rng <;> omega)])
            (by unfold ADDR_C1_CNT ADDR_UB ADDR_DS2; rng <;> omega)
            (by unfold ADDR_UB ADDR_DS2; rng <;> omega)
        exact ⟨by have := hrc1.len; omega, by unfold REJ_CAP at *; omega, hrc1.nodup,
          fun k => (hrc1.lk k).trans (lookup_cons_hit c1 (gd.pos.leafAt 3, gd.pos.leafAt 2) tc1 (hlk.symm.trans hlu) k).symm,
          hfr.cnt, hfr.ent⟩
      have hds6 : DsAt u6 ADDR_DS2 tc1.dsUp (htL 2) := fun c hc => by
        rw [fr m6 (by unfold ADDR_DS2; omega) (by unfold ADDR_DS2 ADDR_UB; rng <;> omega), m5,
          u4_ds c (by omega),
          fr m13 (by omega) (by rng; omega)]
        exact heds c hc
      have hfl6 : u6.getMem (BitVec.ofNat 64 (F + 112)) = 0#64 :=
        (fr m6 (by omega) (by unfold ADDR_UB; rng <;> omega)).trans
          ((m5 _).trans ((fr m4 (by omega) (by unfold ADDR_DS2; rng <;> omega)).trans ((m3 _).trans u2_flag)))
      simp only [getTreeS]
      refine sdone (((((s0.trans s1).trans s2).trans s3).trans s4).trans s5 |>.trans s6)
        ⟨R05.trans r6 (fun _ h => h) (fun _ h => h), m06, ⟨by simp only [t1Pre.res, t1HitPre.res, t1HitJmp.res]; omega, by simp⟩, p6, ⟨ram1, hrc1_6⟩, hds6, hedsb, wnon, wrem, wpath, wub, hfl6⟩ (by simp only [t1Pre.res, t1HitPre.res, t1HitJmp.res]; omega)
  | none =>
      rw [hlu] at hsc
      simp only [getTreeS, signTreeS_againU]
      have s2 := hs_steps' 166 10 t1MissPre (by decide) u1 hsc (by
        ev [t1MissPre.res, R01 .x2 (by decide), R01 .x4 (by decide), hl.r2, hl.r4]
        repeat' (first | constructor | exact ofNat_ne (by omega) (by omega) (by omega) | exact accN0 (by omega) (by omega)))
      set u2 := t1MissPre.res.toState u1
      have p2 : u2.pc = hsP 176 := by dsimp only [u2]; ev [t1MissPre.res]
      have r2 : RegsPreserved [.x5, .x10, .x11, .x12, .x13, .x14, .x15, .x16] u1 u2 := SymState.regsPreserved rfl u1 _
      have m2 : MemEqOutside [(F + 112, F + 120)] u1 u2 := SymState.memEqOutside u1 _ fun kv hkv a ha => by
        simp only [t1MissPre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl; rintro rfl; have := ha _ List.mem_cons_self
        simp only [Addr.eval, E.eval, BinOp.eval, RegFile.get, R01 .x2 (by decide), hl.r2, bv_ofNat_add] at this
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
      have u2_flag : u2.getMem (BitVec.ofNat 64 (F + 112)) = 1#64 := by
        dsimp only [u2]; ev [t1MissPre.res, R01 .x2 (by decide), hl.r2]; rfl
      obtain ⟨u3, s3, p3, ra3, r3, m3⟩ := call_step
        (mk_hs_call (idx := 176) (w := 0xb38ff0ef#32) (tgt := SG_PC_ht_tree) (by decide +kernel) (by decide +kernel) rfl (by decide)) u2 p2
      have R03 : RegsPreserved hsClob s u3 :=
        (R01.trans (c := hsClob) r2 (by decide) (by decide)).trans r3 (fun _ h => h) (by decide)
      have m03 : MemEqOutside [(F + 112, F + 120)] s u3 := fun a ha => (m3 a).trans ((m2 a ha).trans (M01 a))
      have env3 : Env u3 seed t3 gd := henv.frame m03 (by unfold Free; rng; omega)
      have hsp3 : (u3.getReg .x2).toNat = F := by rw [R03 .x2 (by decide), hl.r2, bv_ofNat_toNat_of_lt (by omega)]
      have hL1 : htL 1 = 22 := rfl
      have hW1 : htW 1 = 43 := rfl
      have runT := hTree u3 seed 1 (htTree 1 gd.pos.nat) (gd.pos.leafAt 1) (htTree 2 gd.pos.nat) (gd.pos.leafAt 2)
        (auth0Strip 2 a2).2 (BitVec.ofNat 64 ADDR_SAVED1) (BitVec.ofNat 64 (RODATA_LO + 128 * 1))
        (BitVec.ofNat 64 (RODATA_LO + 128 * 2)) (BitVec.ofNat 64 (RO_MS + msByteOff 1)) p3 ((R03 .x3 (by decide)).trans hl.r3) (by decide) (htTree_lt 1 gd.pos) hlf1 (htTree_lt 2 gd.pos) hlf2 (Nat.mod_lt _ (by decide))
        (ub_frame m03 hub (by unfold ADDR_UB; rng; omega)) (env3.upAt (by decide) (by omega))
        (env3.ro.meta (l := 1) (by decide)) (by decide) (by rw [hsp3]; simp [RODATA_LO]; omega) (by decide)
        (env3.ms 1 (by decide)) (by decide) (by rw [hsp3]; simp [RO_MS, msByteOff, msRowOff]; omega) (by decide) env3.seed
        (by decide) (by decide) (by decide) ⟨by rw [hsp3]; exact hF8, by rw [hsp3]; unfold MS_TAB_END; omega, by rw [hsp3]; omega⟩
        (by rw [r3 .x10 (by decide)]; dsimp only [u2]; ev [t1MissPre.res])
        (by rw [r3 .x11 (by decide)]; dsimp only [u2]; ev [t1MissPre.res, R01 .x2 (by decide), hl.r2, M01]; exact hl.tree 1 (by decide))
        (by rw [r3 .x12 (by decide)]; dsimp only [u2]; ev [t1MissPre.res])
        (by rw [r3 .x13 (by decide)]; dsimp only [u2]; ev [t1MissPre.res, R01 .x2 (by decide), hl.r2, M01]; exact hl.lf 1 (by decide))
        (by rw [r3 .x14 (by decide)]; dsimp only [u2]; ev [t1MissPre.res])
        (by rw [r3 .x15 (by decide)]; dsimp only [u2]; ev [t1MissPre.res, R01 .x4 (by decide), hl.r4]; decide)
        (by rw [r3 .x16 (by decide)]; dsimp only [u2]; ev [t1MissPre.res]; decide)
      generalize trCyc 1 = C_tr, msCyc 1 = C_ms, PC = C_pc, mTop 1 = M_top, trBl 1 = B_tr at runT ⊢
      refine srun (m := C_tr + C_ms + C_pc * M_top + B_tr + M_top + 64000) (((s0.trans s1).trans s2).trans s3) ?_
        (by clear * - hk1 h26; simp only [t1Pre.res, t1MissPre.res]; omega)
      refine (SimRun.bind_flat (m₂ := 63000) runT fun u4 tu kT ⟨retT, hkT, hsv4, htop⟩ _ => ?_).conseq
        (by clear * -; omega) (fun _ _ _ h _ => h)
      have p4 : u4.pc = hsP 177 := by rw [retT.1, ra3]; decide
      have R04 : RegsPreserved hsClob s u4 := R03.trans retT.2.1 (fun _ h => h) (by decide)
      have mT : MemEqOutside (uMem ++ [(0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x40a0), (0x4100, 0x4228),
          (ADDR_SAVED1, ADDR_SAVED1 + 32 * htL 1 * htW 1), (ADDR_HT_HEAP_2757.toNat + 64, ADDR_HT_HEAP_2757.toNat + 128 * tip0 1),
          (MS_STATE, MS_TAB_END), (F - 304, F)]) u3 u4 := by
        simpa [stk, hsp3, ADDR_SAVED1] using retT.2.2
      have m04 : MemEqOutside (t1Mem F gd.pos) s u4 := fun a ha => by
        unfold t1Mem at ha; rngat ha
        rw [mT a (by unfold uMem ADDR_UB ADDR_SAVED1 MS_STATE MS_TAB_END at *; simp only [List.cons_append, List.nil_append]; rw [hH, hT, hL1, hW1] at *; rng <;> omega), m03 a (by rng; omega)]
      have s5 := hs_steps 177 1 t1Chk (by decide) u4 p4 trivial
      set u5 := t1Chk.res.toState u4
      have r5 : RegsPreserved [] u4 u5 := SymState.regsPreserved rfl u4 _
      have m5 : ∀ a, u5.getMem a = u4.getMem a := SymState.memEq_of_nil rfl u4 _
      cases htu : tu.top with
      | none =>
          rw [htu] at htop
          have p5 : u5.pc = hsP 178 := by dsimp only [u5]; ev [t1Chk.res, htop]; simp
          have s6 := hs_steps 178 2 t1Fail (by decide) u5 p5 trivial
          set u6 := t1Fail.res.toState u5
          have p6 : u6.pc = hsP 476 := by dsimp only [u6]; ev [t1Fail.res]
          have u6_10 : u6.getReg .x10 = 2#64 := by dsimp only [u6]; ev [t1Fail.res]
          have r6 : RegsPreserved [.x10] u5 u6 := SymState.regsPreserved rfl u5 _
          have m6 : ∀ a, u6.getMem a = u5.getMem a := SymState.memEq_of_nil rfl u5 _
          have m06_rc : MemEqOutside ((F + 112, F + 120) :: (uMem ++ [(0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x40a0), (0x4100, 0x4228),
              (ADDR_SAVED1, ADDR_SAVED1 + 32 * htL 1 * htW 1), (ADDR_HT_HEAP_2757.toNat + 64, ADDR_HT_HEAP_2757.toNat + 128 * tip0 1),
              (MS_STATE, MS_TAB_END), (F - 304, F)])) s u6 := fun a ha => by
            rw [m6, m5, mT a (fun r hr => ha r (List.mem_cons_of_mem _ hr)),
              m03 a (fun r hr => ha r (by rcases List.mem_singleton.1 hr with rfl; exact List.mem_cons_self))]
          have hrc1_6 : RamCache1 u6 rej ram1 c1 := hrc1.frame m06_rc
            (by unfold uMem ADDR_UB ADDR_SAVED1 MS_STATE MS_TAB_END ADDR_C1_CNT; simp only [List.cons_append, List.nil_append]; rw [hH, hT, hL1, hW1]; rng <;> omega)
            (by unfold uMem ADDR_UB ADDR_SAVED1 MS_STATE MS_TAB_END; simp only [List.cons_append, List.nil_append]; rw [hH, hT, hL1, hW1]; rng <;> omega)
          refine sdone (s5.trans s6) ⟨(R04.trans (c := hsClob) r5 (fun _ h => h) (by decide)).trans r6 (fun _ h => h) (by decide),
            fun a ha => (m6 a).trans ((m5 a).trans (m04 a ha)),
            cost_mono (cost_pre (cost_add hkT (show Cost ⟨3, 3, 0, 0⟩ 3 0 from ⟨by simp, by simp⟩)))
              (by clear * - hk1 h26; simp only [t1Pre.res, t1MissPre.res]; omega)
              (by clear * -; omega),
            rfl, p6, u6_10, hrc1_6⟩ (by simp only [t1Chk.res, t1Fail.res]; omega)
      | some qa =>
          rcases qa with ⟨q, ans⟩
          rw [htu] at htop
          obtain ⟨u4_10, u4_pair, u4_wd⟩ := htop
          have p5 : u5.pc = hsP 180 := by dsimp only [u5]; ev [t1Chk.res, u4_10]; simp
          have R05 : RegsPreserved hsClob s u5 := R04.trans r5 (fun _ h => h) (by decide)
          have hl5 : HsLocals F u5 gd.pos := hl.frame (by omega) (R05 .x2 (by decide)) (R05 .x3 (by decide)) (R05 .x4 (by decide))
            (fun a ha => (m5 a).trans (m04 a ha)) (by unfold t1Mem ADDR_UB ADDR_DS2 ADDR_SAVED1 MS_STATE MS_TAB_END ADDR_C1_CNT; rw [hH, hT, hL1, hW1]; rng <;> omega)
          obtain ⟨ha0, hb0, ka, kb⟩ := pairAt_children (by decide) (pair_frame (by decide) (by simp [ADDR_HT_HEAP_2757, htHeight]) u4_pair (rs := []) (fun a _ => m5 a) (by simp))
          have runA := againCopy2 hF8 hFms hFhi p5 hl5 ha0 hb0 ka kb (wdigs_frame (rs := []) (fun a _ => m5 a) u4_wd (by decide) (by simp))
          refine srun (m := 62000) s5 ?_ (by simp only [t1Chk.res]; omega)
          refine (SimRun.bind_flat (m₂ := 61500) runA fun u6 _ kA ⟨p6, hds6, r6, m6, hkA⟩ _ => ?_).conseq (by clear * -; omega) (fun _ _ _ h _ => h)
          have R06 : RegsPreserved hsClob s u6 := R05.trans r6 (fun _ h => h) (by decide)
          have hl6 : HsLocals F u6 gd.pos := hl5.frame (by omega) (r6 .x2 (by decide)) (r6 .x3 (by decide)) (r6 .x4 (by decide))
            m6 (by unfold ADDR_DS2; rw [hL2]; rng <;> omega)
          have m06_noc1 : MemEqOutside ((F + 112, F + 120) :: (ADDR_DS2, ADDR_DS2 + 8 * htL 2) :: (uMem ++ [(0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x40a0), (0x4100, 0x4228),
              (ADDR_SAVED1, ADDR_SAVED1 + 32 * htL 1 * htW 1), (ADDR_HT_HEAP_2757.toNat + 64, ADDR_HT_HEAP_2757.toNat + 128 * tip0 1),
              (MS_STATE, MS_TAB_END), (F - 304, F)])) s u6 := fun a ha => by
            have h6' : ∀ r ∈ [(0x1000, 0x1060), (ADDR_DS2, ADDR_DS2 + 8 * htL 2)], a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
              intro r hr
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl
              · exact ha _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (by simp [uMem]))))
              · exact ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
            rw [m6 a h6', m5,
              mT a (fun r hr => ha r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))),
              m03 a (fun r hr => ha r (by rcases List.mem_singleton.1 hr with rfl; exact List.mem_cons_self))]
          have env6 : Env u6 seed t3 gd := henv.frame m06_noc1
            (by unfold Free uMem ADDR_UB ADDR_DS2 ADDR_SAVED1 MS_STATE MS_TAB_END; simp only [List.cons_append, List.nil_append]; rw [hH, hT, hL1, hW1, hL2]; rng <;> omega)
          have hrc1_6 : RamCache1 u6 rej ram1 c1 := hrc1.frame m06_noc1
            (by unfold uMem ADDR_UB ADDR_DS2 ADDR_SAVED1 MS_STATE MS_TAB_END ADDR_C1_CNT; simp only [List.cons_append, List.nil_append]; rw [hH, hT, hL1, hW1, hL2]; rng <;> omega)
            (by unfold uMem ADDR_UB ADDR_DS2 ADDR_SAVED1 MS_STATE MS_TAB_END; simp only [List.cons_append, List.nil_append]; rw [hH, hT, hL1, hW1, hL2]; rng <;> omega)
          have hpair6 : PairAt u6 ADDR_HT_HEAP_2757 (htShape 1) q :=
            pair_frame (by decide) (by simp [ADDR_HT_HEAP_2757, htHeight]) u4_pair
              (rs := [(0x1000, 0x1060), (ADDR_DS2, ADDR_DS2 + 8 * htL 2)])
              (fun a ha => (m6 a ha).trans (m5 a))
              (by unfold ADDR_DS2; rw [hL2]; rng <;> omega)
          obtain ⟨u10, k10, c10, hk10, hc10, s10, p10, hrc1_new, wnon, wrem, wpath, wub, r10, m10⟩ :=
            t1_save_tail hF8 hFlo hFhi hrej p6 hl6 env6 hrc1_6 hlu hpair6 hds6 (decodeHWotsTarget_lt (by decide))
          have hds10 : DsAt u10 ADDR_DS2 ((decodeHWotsTarget 2 (auth0Strip 2 a2).2 ans).getD []) (htL 2) :=
            hds6.frame m10 (by unfold ADDR_DS2; rw [hL2]; omega) (by unfold ADDR_UB ADDR_C1_CNT ADDR_DS2; rw [hL2]; rng <;> omega)
          have hfl10 : u10.getMem (BitVec.ofNat 64 (F + 112)) = 1#64 :=
            (fr m10 (by omega) (by unfold ADDR_UB ADDR_C1_CNT; rng <;> omega)).trans
              ((fr m6 (by omega) (by unfold ADDR_DS2; rw [hL2]; rng <;> omega)).trans
                ((m5 _).trans ((fr mT (by omega) (by unfold uMem ADDR_UB ADDR_SAVED1 MS_STATE MS_TAB_END; simp only [List.cons_append, List.nil_append]; rw [hH, hT, hL1, hW1]; rng <;> omega)).trans ((m3 _).trans u2_flag))))
          have hsv10 : SavedAt u10 (BitVec.ofNat 64 ADDR_SAVED1) 1 tu.saved :=
            SavedAt.frame (by decide) m10
              (SavedAt.frame (by decide) m6 (SavedAt.frame (by decide) (rs := []) (fun a _ => m5 a) hsv4 (by decide) (by simp))
                (by decide) (by unfold ADDR_DS2 ADDR_SAVED1; rw [hL1, hW1, hL2]; rng <;> omega))
              (by decide) (by unfold ADDR_UB ADDR_C1_CNT ADDR_SAVED1; rw [hL1, hW1]; rng <;> omega)
          refine sdone s10 ⟨R06.trans r10 (fun _ h => h) (fun _ h => h), fun a ha => ?_, ?_,
            p10, ⟨_, hrc1_new⟩, hds10, decodeHWotsTarget_lt (by decide), wnon, wrem, wpath, wub, hfl10, hsv10⟩ (by clear * - hk10; omega)
          · unfold t1Mem at ha; rngat ha
            rw [m10 a (by rng <;> omega), m06_noc1 a (by unfold uMem ADDR_UB ADDR_DS2 ADDR_SAVED1 MS_STATE MS_TAB_END at *; simp only [List.cons_append, List.nil_append]; rw [hH, hT, hL1, hW1, hL2] at *; rng <;> omega)]
          · exact cost_mono (cost_pre (cost_add hkT (cost_pre (cost_add hkA (show Cost ⟨k10, c10, 0, 0⟩ c10 0 from ⟨by simp, by simp⟩)))))
              (by clear * - hk1 h26 hc10; simp only [t1Pre.res, t1MissPre.res, t1Chk.res]; omega)
              (by clear * -; omega)

/-! ### Stage 3: `hs_t0_run` (`hsP 235..283` or `hsP 476`, `x10 = 1`) -/

shrincs_block t0Pre := symRun {} (hsC 235 8) (hsP 235) 60
shrincs_block t0Chk := symRun {} (hsC 244 1) (hsP 244) 60
shrincs_block t0Fail := symRun {} (hsC 245 2) (hsP 245) 60
shrincs_block t0PathPre := symRun {} (hsC 269 4) (hsP 269) 60

/-- Memory ranges written by `hs_t0_run`. -/
def t0Mem (F : Nat) (p : HTPos) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x10a0, 0x10b0), (0x1240, 0x1310), (0x1600, 0x1780), (0x1a20, 0x1a28),
   (mnodeA (laySlot p 0), mnodeA (laySlot p 0) + 32 * nP p 0),
   (0x3600, 0x38d0), (0x4000, 0x40a0), (0x4100, 0x4228), (ADDR_UB, ADDR_UB + 0xb8),
   (ADDR_DS1, ADDR_DS1 + 8 * htL 1),
   (ADDR_SAVED0, ADDR_SAVED0 + 32 * htL 0 * htW 0),
   (ADDR_HT_HEAP_2757.toNat + 64, ADDR_HT_HEAP_2757.toNat + 128 * tip0 0),
   (MS_STATE, MS_TAB_END), (F - 304, F)]

theorem t0Mem_free {F : Nat} {p : HTPos} (hFlo : 0xfa0000 ≤ F) (hFhi : F + 256 ≤ RO_R0) :
    ∀ r ∈ t0Mem F p, Free r := by
  have hR : RO_R0 = 0xffe4f0 := rfl
  have hH : ADDR_HT_HEAP_2757.toNat = 0xd0000 := rfl
  have hT0 : tip0 0 = 512 := rfl
  obtain ⟨_, _, _, _, hpe, _, _, _, _, _⟩ := pos_nums p (l := 0) (by decide)
  have hmn : 0x30a0 ≤ mnodeA (laySlot p 0) ∧ mnodeA (laySlot p 0) + 32 * nP p 0 ≤ 0x3540 := by
    unfold mnodeA pEnd at *; omega
  unfold t0Mem Free ADDR_UB ADDR_DS1 ADDR_SAVED0 MS_STATE MS_TAB_END htL htW
  rw [hH, hT0]; rng <;> omega

private theorem t0_tail {v : MachineState} {F : Nat} {seed : BitVec 128} {t3 : Scheme.Top} {gd : GoodDigest} {p0 : VT × VT}
    (hF8 : F % 8 = 0) (hFlo : 0xfa0000 ≤ F) (hFhi : F + 256 ≤ RO_R0)
    (pvp : v.pc = hsP 269) (vhl : HsLocals F v gd.pos) (venv : Env v seed t3 gd)
    (vpair : PairAt v ADDR_HT_HEAP_2757 (htShape 0) p0) :
    ∃ w k cyc, k ≤ 1200 ∧ cyc ≤ 1200 ∧ Steps signImage v k cyc w ∧ w.pc = hsP 283 ∧
      let o0 := authPath 0 (gd.pos.leafAt 0) p0
      let a0 := o0.1.getD 0 0
      NonceAt w 0 o0.2 ∧
      W2At w (ADDR_CARRY + BitVec.ofNat 64 16) (auth0Strip 0 a0).1 ∧
      (∀ j < nP gd.pos 0, NodeAt w (BitVec.ofNat 64 (mnodeA (laySlot gd.pos 0 + j))) (o0.1.getD (j + 1) 0)) ∧
      UBFAt w (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) (auth0Strip 0 a0).2 (BitVec.ofNat 64 RODATA_LO) ∧
      RegsPreserved hsClob v w ∧
      MemEqOutside [(0x10a0, 0x10b0), (0x1a20, 0x1a28), (mnodeA (laySlot gd.pos 0), mnodeA (laySlot gd.pos 0) + 32 * nP gd.pos 0), (ADDR_UB, ADDR_UB + 0xb8)] v w := by
  have hRO : RO_R0 = 0xffe4f0 := rfl
  have hFms : MS_TAB_END ≤ F := by unfold MS_TAB_END; omega
  have hlf0 : gd.pos.leafAt 0 < htN 0 := (pos_nums gd.pos (l := 0) (by decide)).1
  have sp0 := hs_steps 269 4 t0PathPre (by decide) v pvp (by
    ev [t0PathPre.res, vhl.r2]
    exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩)
  set v1 := t0PathPre.res.toState v
  have vp1 : v1.pc = hsP 273 := by dsimp only [v1]; ev [t0PathPre.res]
  have vr1 : RegsPreserved [.x10, .x11, .x12, .x13] v v1 := SymState.regsPreserved rfl v _
  have vm1 : ∀ a, v1.getMem a = v.getMem a := SymState.memEq_of_nil rfl v _
  obtain ⟨v2, sp2, vp2, vra2, vr2, vm2⟩ := call_step
    (mk_hs_call (idx := 273) (w := 0x334000ef#32) (tgt := SG_PC_hs_path) (by decide +kernel) (by decide +kernel) rfl (by decide)) v1 vp1
  have vr12 : RegsPreserved [.x1, .x10, .x11, .x12, .x13] v v2 := vr1.trans vr2 (by decide) (by decide)
  have vm12 : ∀ a, v2.getMem a = v.getMem a := fun a => (vm2 a).trans (vm1 a)
  obtain ⟨olen, omer, ha0_mk, hmerD, olenDrop, ha0, hsib, hnon⟩ := path_of_pair (H := ADDR_HT_HEAP_2757.toNat) (by decide) hlf0
    (pair_frame (by decide) (by simp [ADDR_HT_HEAP_2757, htHeight]) vpair (rs := []) (fun a _ => vm12 a) (by simp))
  obtain ⟨_, _, _, _, hpe0, _, hnp9, _, _, _⟩ := pos_nums gd.pos (l := 0) (by decide)
  obtain ⟨_, _, _, hlfN0, hdiv0, hpl1⟩ := route_ok 0 (by decide) (gd.pos.leafAt 0) hlf0
  have hD0 : mnodeA (laySlot gd.pos 0) + 32 * nP gd.pos 0 ≤ 0x4000 := by unfold mnodeA pEnd at *; omega
  have hN0 : lfN 0 (gd.pos.leafAt 0) / 2 ^ (nP gd.pos 0 + 1) = 1 := by
    have : nP gd.pos 0 + 1 = pathLen 0 (gd.pos.leafAt 0) := by unfold nP; omega
    rwa [this]
  have olenDrop' : ((authPath 0 (gd.pos.leafAt 0) p0).1.drop 1).length = nP gd.pos 0 := olenDrop
  obtain ⟨v3, sp3, vp3, v3_10, v3_11, v3_non, v3_nd, vr3, vm3⟩ := pathHT_run
    (l := 0) (H := ADDR_HT_HEAP_2757.toNat) (D := mnodeA (laySlot gd.pos 0)) (e := lfN 0 (gd.pos.leafAt 0))
    (N := nP gd.pos 0) (a0 := (authPath 0 (gd.pos.leafAt 0) p0).1.getD 0 0)
    (hiSibs := (authPath 0 (gd.pos.leafAt 0) p0).1.drop 1) (v := BitVec.ofNat 64 (authPath 0 (gd.pos.leafAt 0) p0).2)
    (by decide) (by decide) (by decide) (by decide) (by unfold mnodeA; omega) (by unfold mnodeA; omega) hD0 hlfN0 hN0 hmerD olenDrop' vp2
    (by rw [vr2 .x10 (by decide)]; dsimp only [v1]; ev [t0PathPre.res])
    (by rw [vr2 .x11 (by decide)]; dsimp only [v1]; ev [t0PathPre.res]; decide)
    (by rw [vr2 .x12 (by decide)]; dsimp only [v1]; ev [t0PathPre.res, vhl.r2]; exact vhl.heapIdx 0 (by decide))
    (by rw [vr2 .x13 (by decide)]; dsimp only [v1]; ev [t0PathPre.res, vhl.r2]; exact vhl.slotBase 0 (by decide))
    hnon ha0 hsib
  have vp3' : v3.pc = hsP 274 := by rw [vp3, vra2]; decide
  have vm3' : MemEqOutside [(0x1a20, 0x1a28), (mnodeA (laySlot gd.pos 0), mnodeA (laySlot gd.pos 0) + 32 * nP gd.pos 0)] v v3 :=
    fun a ha => (vm3 a (by rngat ha; rng <;> omega)).trans (vm12 a)
  have vr13 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x28, .x29] v v3 :=
    vr12.trans vr3 (by decide) (by decide)
  have v3hl : HsLocals F v3 gd.pos := vhl.frame (by omega) (vr13 .x2 (by decide)) (vr13 .x3 (by decide)) (vr13 .x4 (by decide))
    vm3' (by unfold mnodeA pEnd at *; rng <;> omega)
  have v3env : Env v3 seed t3 gd := venv.frame vm3' (by
    have hmn : 0x30a0 ≤ mnodeA (laySlot gd.pos 0) ∧ mnodeA (laySlot gd.pos 0) + 32 * nP gd.pos 0 ≤ 0x3540 := by
      unfold mnodeA pEnd at *; omega
    unfold Free; rng <;> omega)
  obtain ⟨w, kw, cw, hkw, hcw, sw, pw, wrem, wub, wr, wm⟩ := stripUb0 hF8 hFms hFhi vp3' v3hl v3env v3_10 v3_11 ha0_mk
  refine ⟨w, 4 + 1 + (19 + 12 * nP gd.pos 0) + kw, 4 + 1 + (19 + 12 * nP gd.pos 0) + cw,
    by omega, by omega, ((sp0.trans sp2).trans sp3).trans sw, pw, ?_, wrem, ?_, wub,
    vr13.trans wr (by decide) (by decide), fun a ha => ?_⟩
  · unfold NonceAt
    rw [show ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (4 + 0)) = BitVec.ofNat 64 (0x1a20 + 8 * 0) from rfl]
    exact (fr wm (by decide) (by unfold ADDR_UB; rng <;> omega)).trans v3_non
  · intro j hj
    have hmn : mnodeA (laySlot gd.pos 0 + j) = mnodeA (laySlot gd.pos 0) + 32 * j := by unfold mnodeA; omega
    have hmn_j : mnodeA (laySlot gd.pos 0 + j) + 24 < 2 ^ 64 := by unfold mnodeA pEnd at *; omega
    have hnd := v3_nd j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_drop, show 1 + j = j + 1 from by omega, ← List.getD_eq_getElem?_getD, ← hmn] at hnd
    exact node_frame wm hnd hmn_j (by unfold ADDR_UB mnodeA pEnd at *; rng <;> omega)
  · rngat ha
    rw [wm a (by unfold ADDR_UB at *; rng <;> omega), vm3' a (by rng <;> omega)]

theorem hs_t0_run (hTree : HtTreeUSpec)
    {s : MachineState} {F : Nat} {seed : BitVec 128} {t3 : Scheme.Top} {gd : GoodDigest} {a1 : Node}
    (hF8 : F % 8 = 0) (hFlo : 0xfa0000 ≤ F) (hFhi : F + 256 ≤ RO_R0)
    (hpc : s.pc = hsP 235) (hl : HsLocals F s gd.pos) (henv : Env s seed t3 gd)
    (hub : UBAt s 0 (htTree 1 gd.pos.nat) (gd.pos.leafAt 1) (auth0Strip 1 a1).2 (BitVec.ofNat 64 (RODATA_LO + 128 * 1))) :
    SimRun signImage s (signTreeS (againU fullUP) seed gd.pos 0 a1)
      (trCyc 0 + msCyc 0 + PC * mTop 0 + trBl 0 + mTop 0 + 5000) (fun t r cst =>
      RegsPreserved hsClob s t ∧ MemEqOutside (t0Mem F gd.pos) s t ∧
      Cost cst (trCyc 0 + msCyc 0 + PC * mTop 0 + 5000) (trBl 0 + mTop 0 + 1) ∧
      match r with
      | .inl c => c = 1 ∧ t.pc = hsP 476 ∧ t.getReg .x10 = 1#64
      | .inr t0 => t.pc = hsP 283 ∧
          let o0 := authPath 0 (gd.pos.leafAt 0) t0.pair
          let a0 := o0.1.getD 0 0
          DsAt t ADDR_DS1 t0.dsUp (htL 1) ∧ (∀ c, t0.dsUp.getD c 0 < htW 1) ∧
          NonceAt t 0 o0.2 ∧
          W2At t (ADDR_CARRY + BitVec.ofNat 64 16) (auth0Strip 0 a0).1 ∧
          (∀ j < nP gd.pos 0, NodeAt t (BitVec.ofNat 64 (mnodeA (laySlot gd.pos 0 + j))) (o0.1.getD (j + 1) 0)) ∧
          UBFAt t (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) (auth0Strip 0 a0).2 (BitVec.ofNat 64 RODATA_LO) ∧
          ∃ sv, t0.saved = some sv ∧ SavedAt t (BitVec.ofNat 64 ADDR_SAVED0) 0 sv) := by
  have hRO : RO_R0 = 0xffe4f0 := rfl
  have hH : ADDR_HT_HEAP_2757.toNat = 0xd0000 := rfl
  have hT : tip0 0 = 512 := rfl
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hlf1 : gd.pos.leafAt 1 < htN 1 := (pos_nums gd.pos (l := 1) (by decide)).1
  have hlf0 : gd.pos.leafAt 0 < htN 0 := (pos_nums gd.pos (l := 0) (by decide)).1
  have hFms : MS_TAB_END ≤ F := by unfold MS_TAB_END; omega
  obtain ⟨_, _, _, _, hpe0, _, _, _, _, _⟩ := pos_nums gd.pos (l := 0) (by decide)
  have hmn0 : 0x30a0 ≤ mnodeA (laySlot gd.pos 0) ∧ mnodeA (laySlot gd.pos 0) + 32 * nP gd.pos 0 ≤ 0x3540 := by
    unfold mnodeA pEnd at *; omega
  rw [signTreeS_againU]
  have s0 := hs_steps 235 8 t0Pre (by decide) s hpc (by
    ev [t0Pre.res, hl.r2]
    exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩)
  set u0 := t0Pre.res.toState s
  have p0 : u0.pc = hsP 243 := by dsimp only [u0]; ev [t0Pre.res]
  have r0 : RegsPreserved [.x10, .x11, .x12, .x13, .x14, .x15, .x16] s u0 := SymState.regsPreserved rfl s _
  have m0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  obtain ⟨u1, s1, p1, ra1, r1, m1⟩ := call_step
    (mk_hs_call (idx := 243) (w := 0xa2cff0ef#32) (tgt := SG_PC_ht_tree) (by decide +kernel) (by decide +kernel) rfl (by decide)) u0 p0
  have R01 : RegsPreserved hsClob s u1 := r0.trans (c := hsClob) r1 (by decide) (by decide)
  have m01 : ∀ a, u1.getMem a = s.getMem a := fun a => (m1 a).trans (m0 a)
  have env1 : Env u1 seed t3 gd := henv.frame (rs := []) (fun a _ => m01 a) (by simp)
  have hsp1 : (u1.getReg .x2).toNat = F := by rw [R01 .x2 (by decide), hl.r2, bv_ofNat_toNat_of_lt (by omega)]
  have hL0 : htL 0 = 21 := rfl
  have hW0 : htW 0 = 54 := rfl
  have hL1 : htL 1 = 22 := rfl
  have runT := hTree u1 seed 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) (htTree 1 gd.pos.nat) (gd.pos.leafAt 1)
    (auth0Strip 1 a1).2 (BitVec.ofNat 64 ADDR_SAVED0) (BitVec.ofNat 64 RODATA_LO)
    (BitVec.ofNat 64 (RODATA_LO + 128 * 1)) (BitVec.ofNat 64 (RO_MS + msByteOff 0)) p1 ((R01 .x3 (by decide)).trans hl.r3) (by decide) (htTree_lt 0 gd.pos) hlf0 (htTree_lt 1 gd.pos) hlf1 (Nat.mod_lt _ (by decide))
    (ub_frame (rs := []) (fun a _ => m01 a) hub (by simp)) (env1.upAt (by decide) (by omega))
    (env1.ro.meta (l := 0) (by decide)) (by decide) (by rw [hsp1]; simp [RODATA_LO]; omega) (by decide)
    (env1.ms 0 (by decide)) (by decide) (by rw [hsp1]; simp [RO_MS, msByteOff, msRowOff]; omega) (by decide) env1.seed
    (by decide) (by decide) (by decide) ⟨by rw [hsp1]; exact hF8, by rw [hsp1]; unfold MS_TAB_END; omega, by rw [hsp1]; omega⟩
    (by rw [r1 .x10 (by decide)]; dsimp only [u0]; ev [t0Pre.res])
    (by rw [r1 .x11 (by decide)]; dsimp only [u0]; ev [t0Pre.res, hl.r2]; exact hl.tree 0 (by decide))
    (by rw [r1 .x12 (by decide)]; dsimp only [u0]; ev [t0Pre.res])
    (by rw [r1 .x13 (by decide)]; dsimp only [u0]; ev [t0Pre.res, hl.r2]; exact hl.lf 0 (by decide))
    (by rw [r1 .x14 (by decide)]; dsimp only [u0]; ev [t0Pre.res])
    (by rw [r1 .x15 (by decide)]; dsimp only [u0]; ev [t0Pre.res, hl.r4]; decide)
    (by rw [r1 .x16 (by decide)]; dsimp only [u0]; ev [t0Pre.res]; decide)
  generalize trCyc 0 = C_tr, msCyc 0 = C_ms, PC = C_pc, mTop 0 = M_top, trBl 0 = B_tr at runT ⊢
  refine srun (m := C_tr + C_ms + C_pc * M_top + B_tr + M_top + 4800) (s0.trans s1) ?_
    (by clear * -; simp only [t0Pre.res]; omega)
  refine (SimRun.bind_flat (m₂ := 4500) runT fun u2 tu kT ⟨retT, hkT, hsv2, htop⟩ _ => ?_).conseq
    (by clear * -; omega) (fun _ _ _ h _ => h)
  have p2 : u2.pc = hsP 244 := by rw [retT.1, ra1]; decide
  have R02 : RegsPreserved hsClob s u2 := R01.trans retT.2.1 (fun _ h => h) (by decide)
  have mT : MemEqOutside (uMem ++ [(0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x40a0), (0x4100, 0x4228),
      (ADDR_SAVED0, ADDR_SAVED0 + 32 * htL 0 * htW 0), (ADDR_HT_HEAP_2757.toNat + 64, ADDR_HT_HEAP_2757.toNat + 128 * tip0 0),
      (MS_STATE, MS_TAB_END), (F - 304, F)]) u1 u2 := by
    simpa [stk, hsp1, ADDR_SAVED0] using retT.2.2
  have m02 : MemEqOutside (t0Mem F gd.pos) s u2 := fun a ha => by
    unfold t0Mem at ha; rngat ha
    rw [mT a (by unfold uMem ADDR_UB ADDR_SAVED0 MS_STATE MS_TAB_END at *; simp only [List.cons_append, List.nil_append]; rw [hH, hT, hL0, hW0] at *; rng <;> omega), m01]
  have s3 := hs_steps 244 1 t0Chk (by decide) u2 p2 trivial
  set u3 := t0Chk.res.toState u2
  have r3 : RegsPreserved [] u2 u3 := SymState.regsPreserved rfl u2 _
  have m3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil rfl u2 _
  cases htu : tu.top with
  | none =>
      rw [htu] at htop
      have p3 : u3.pc = hsP 245 := by dsimp only [u3]; ev [t0Chk.res, htop]; simp
      have s4 := hs_steps 245 2 t0Fail (by decide) u3 p3 trivial
      set u4 := t0Fail.res.toState u3
      have p4 : u4.pc = hsP 476 := by dsimp only [u4]; ev [t0Fail.res]
      have u4_10 : u4.getReg .x10 = 1#64 := by dsimp only [u4]; ev [t0Fail.res]
      have r4 : RegsPreserved [.x10] u3 u4 := SymState.regsPreserved rfl u3 _
      have m4 : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil rfl u3 _
      refine sdone (s3.trans s4) ⟨(R02.trans (c := hsClob) r3 (fun _ h => h) (by decide)).trans r4 (fun _ h => h) (by decide),
        fun a ha => (m4 a).trans ((m3 a).trans (m02 a ha)),
        cost_mono (cost_pre (cost_add hkT (show Cost ⟨3, 3, 0, 0⟩ 3 0 from ⟨by simp, by simp⟩)))
          (by clear * -; simp only [t0Pre.res]; omega)
          (by clear * -; omega),
        rfl, p4, u4_10⟩ (by simp only [t0Chk.res, t0Fail.res]; omega)
  | some qa =>
      rcases qa with ⟨q, ans⟩
      rw [htu] at htop
      obtain ⟨u2_10, u2_pair, u2_wd⟩ := htop
      have p3 : u3.pc = hsP 247 := by dsimp only [u3]; ev [t0Chk.res, u2_10]; simp
      have R03 : RegsPreserved hsClob s u3 := R02.trans r3 (fun _ h => h) (by decide)
      have hl3 : HsLocals F u3 gd.pos := hl.frame (by omega) (R03 .x2 (by decide)) (R03 .x3 (by decide)) (R03 .x4 (by decide))
        (fun a ha => (m3 a).trans (m02 a ha)) (by unfold t0Mem ADDR_UB ADDR_DS1 ADDR_SAVED0 MS_STATE MS_TAB_END; rw [hH, hT, hL0, hW0, hL1]; rng <;> omega)
      obtain ⟨ha0, hb0, ka, kb⟩ := pairAt_children (by decide) (pair_frame (by decide) (by simp [ADDR_HT_HEAP_2757, htHeight]) u2_pair (rs := []) (fun a _ => m3 a) (by simp))
      have runA := againCopy1 hF8 hFms hFhi p3 hl3 ha0 hb0 ka kb (wdigs_frame (rs := []) (fun a _ => m3 a) u2_wd (by decide) (by simp))
      refine srun (m := 4000) s3 ?_ (by simp only [t0Chk.res]; omega)
      refine (SimRun.bind_flat (m₂ := 3000) runA fun u4 _ kA ⟨p4, hds4, r4, m4, hkA⟩ _ => ?_).conseq (by clear * -; omega) (fun _ _ _ h _ => h)
      have R04 : RegsPreserved hsClob s u4 := R03.trans r4 (fun _ h => h) (by decide)
      have hl4 : HsLocals F u4 gd.pos := hl3.frame (by omega) (r4 .x2 (by decide)) (r4 .x3 (by decide)) (r4 .x4 (by decide))
        m4 (by unfold ADDR_DS1; rw [hL1]; rng <;> omega)
      have m04 : MemEqOutside (t0Mem F gd.pos) s u4 := fun a ha => by
        unfold t0Mem at ha; rngat ha
        rw [m4 a (by unfold ADDR_DS1 at *; rw [hL1] at *; rng <;> omega), m3, m02 a (by unfold t0Mem at *; rng <;> omega)]
      have env4 : Env u4 seed t3 gd := henv.frame m04 (t0Mem_free hFlo hFhi)
      have hpair4 : PairAt u4 ADDR_HT_HEAP_2757 (htShape 0) q :=
        pair_frame (by decide) (by simp [ADDR_HT_HEAP_2757, htHeight]) u2_pair
          (rs := [(0x1000, 0x1060), (ADDR_DS1, ADDR_DS1 + 8 * htL 1)])
          (fun a ha => (m4 a ha).trans (m3 a))
          (by unfold ADDR_DS1; rw [hL1]; rng <;> omega)
      obtain ⟨u8, k8, c8, hk8, hc8, s8, p8, hnon8, wrem, hpath8, wub, r8, m8⟩ := t0_tail hF8 hFlo hFhi p4 hl4 env4 hpair4
      have hds8 : DsAt u8 ADDR_DS1 ((decodeHWotsTarget 1 (auth0Strip 1 a1).2 ans).getD []) (htL 1) :=
        hds4.frame m8 (by unfold ADDR_DS1; rw [hL1]; omega) (by unfold ADDR_UB ADDR_DS1; rw [hL1]; rng <;> omega)
      have hsv8 : SavedAt u8 (BitVec.ofNat 64 ADDR_SAVED0) 0 tu.saved :=
        SavedAt.frame (by decide) m8
          (SavedAt.frame (by decide) m4 (SavedAt.frame (by decide) (rs := []) (fun a _ => m3 a) hsv2 (by decide) (by simp))
            (by decide) (by unfold ADDR_DS1 ADDR_SAVED0; rw [hL0, hW0, hL1]; rng <;> omega))
          (by decide) (by unfold ADDR_UB ADDR_SAVED0; rw [hL0, hW0]; rng <;> omega)
      refine sdone s8 ⟨R04.trans r8 (fun _ h => h) (fun _ h => h), fun a ha => ?_, ?_,
        p8, hds8, decodeHWotsTarget_lt (by decide), hnon8, wrem, hpath8, wub, ⟨tu.saved, rfl, hsv8⟩⟩ (by clear * - hk8; omega)
      · unfold t0Mem at ha; rngat ha
        rw [m8 a (by rng <;> omega), m04 a (by unfold t0Mem at *; rng <;> omega)]
      · exact cost_mono (cost_pre (cost_add hkT (cost_pre (cost_add hkA (show Cost ⟨k8, c8, 0, 0⟩ c8 0 from ⟨by simp, by simp⟩)))))
          (by clear * - hc8; simp only [t0Pre.res, t0Chk.res]; omega)
          (by clear * -; omega)

/-! ### Stage 4: `hs_fts_run` (`hsP 283..304` or `hsP 476`, `x10 = 0`) -/

shrincs_block ftsChk := symRun {} (hsC 284 1) (hsP 284) 60
shrincs_block ftsFail := symRun {} (hsC 285 2) (hsP 285) 60

/-- Memory ranges written by `hs_fts_run`. -/
def ftsMem (F : Nat) (p : HTPos) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1240, 0x1310), (0x1a40, 0x1a48), (slotA 0, slotA 47), (mnodeA 0, mnodeA p.uLog),
   (0x4500, 0x4540), (ADDR_UB, ADDR_UB + 0xb8), (ADDR_DS0, ADDR_DS0 + 8 * htL 0),
   (0x5c200, 0x5c600), (0xa0000, 0xb0000), (MS_STATE, MS_TAB_END), (F - 272, F)]

theorem ftsMem_free {F : Nat} {p : HTPos} (hFlo : 0xfa0000 ≤ F) (hFhi : F + 256 ≤ RO_R0) :
    ∀ r ∈ ftsMem F p, Free r := by
  have hR : RO_R0 = 0xffe4f0 := rfl
  obtain ⟨_, _, _, huL, hpe, _, _, _, _, _⟩ := pos_nums p (l := 0) (by decide)
  have hmn : 0x30a0 ≤ mnodeA 0 ∧ mnodeA p.uLog ≤ 0x3540 := by unfold mnodeA pEnd at *; omega
  unfold ftsMem Free slotA ADDR_UB ADDR_DS0 MS_STATE MS_TAB_END htL
  rng <;> omega

private theorem ftsOfferU_ds_lt (seed : BitVec 128) (gd : GoodDigest) (sib : Node) :
    PathInv (fun r => ∀ f d0, r = some (f, d0) → ∀ c, d0.getD c 0 < htW 0) (ftsOfferU fullUP seed gd sib) := by
  have hpi : ∀ {α : Type} (oa : OracleComp HashSpec α), PathInv (fun _ => True) oa := by
    intro α oa; induction oa using OracleComp.inductionOn with
    | pure _ => trivial
    | query_bind _ _ ih => exact fun v => ih v
  have hbind : ∀ {α β : Type} {P : α → Prop} {Q : β → Prop} {oa : OracleComp HashSpec α} {f : α → OracleComp HashSpec β},
      PathInv P oa → (∀ a, P a → PathInv Q (f a)) → PathInv Q (oa >>= f) := by
    intro α β P Q oa f h hf
    induction oa using OracleComp.inductionOn with
    | pure a => rw [pure_bind]; exact hf a h
    | query_bind q k ih => rw [bind_assoc]; exact fun v => ih v (h v)
  unfold ftsOfferU
  refine hbind (hpi _) fun _ _ => hbind (hpi _) fun t _ => ?_
  intro f d0 h
  cases t with
  | none => cases h
  | some qa => rcases qa with ⟨q, a⟩; cases h; exact decodeHWotsTarget_lt (by decide)

theorem hs_fts_run (hBgs : BgsSpec)
    {s : MachineState} {F : Nat} {seed : BitVec 128} {t3 : Scheme.Top} {gd : GoodDigest} {a0 : Node}
    (hF8 : F % 8 = 0) (hFlo : 0xfa0000 ≤ F) (hFhi : F + 256 ≤ RO_R0)
    (hpc : s.pc = hsP 283) (hl : HsLocals F s gd.pos) (henv : Env s seed t3 gd)
    (hub : UBFAt s (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) (auth0Strip 0 a0).2 (BitVec.ofNat 64 RODATA_LO)) :
    SimRun signImage s (ftsOfferU (againU fullUP) seed gd a0)
      (90000000 + msCyc 4 + PC * mTop 4 + BG_BL + 300) (fun t r cst =>
      RegsPreserved hsClob s t ∧ MemEqOutside (ftsMem F gd.pos) s t ∧
      Cost cst (90000000 + msCyc 4 + PC * mTop 4 + 300) (BG_BL + 1) ∧
      match r with
      | none => t.pc = hsP 476 ∧ t.getReg .x10 = 0#64
      | some (f, d0) => t.pc = hsP 304 ∧ FtsInMem t gd f ∧ DsAt t ADDR_DS0 d0 (htL 0) ∧ (∀ c, d0.getD c 0 < htW 0)) := by
  have hRO : RO_R0 = 0xffe4f0 := rfl
  have hMS : MS_TAB_END = 0xe10000 := rfl
  have hL0 : htL 0 = 21 := rfl
  have hFms : MS_TAB_END ≤ F := by omega
  rw [ftsOfferU_againU]
  obtain ⟨u0, s0, p0, ra0, r0, m0⟩ := call_step
    (mk_hs_call (idx := 283) (w := 0x9f9ff0ef#32) (tgt := SG_PC_bgs_sign) (by decide +kernel) (by decide +kernel) rfl (by decide)) s hpc
  have env0 : Env u0 seed t3 gd := henv.frame (rs := []) (fun a _ => m0 a) (by simp)
  have hsp0 : (u0.getReg .x2).toNat = F := by rw [r0 .x2 (by decide), hl.r2, bv_ofNat_toNat_of_lt (by omega)]
  have runB := SimRun.inv (hBgs u0 seed gd a0 (BitVec.ofNat 64 RODATA_LO) p0 ((r0 .x3 (by decide)).trans hl.r3)
    ((r0 .x4 (by decide)).trans hl.r4) env0.ro env0.ms env0.gd env0.seed
    (ubf_frame (rs := []) (fun a _ => m0 a) hub (by simp)) (env0.up0At (by omega))
    ⟨by rw [hsp0]; exact hF8, by rw [hsp0]; omega, by rw [hsp0]; unfold MEMORY_BYTES; omega⟩
    (by omega)) (ftsOfferU_ds_lt seed gd a0)
  generalize msCyc 4 = C_ms, PC = C_pc, mTop 4 = M_top, BG_BL = B_bg at runB ⊢
  refine srun (m := 90000000 + C_ms + C_pc * M_top + B_bg + 290) s0 ?_ (by clear * -; omega)
  refine (SimRun.bind_flat (m₂ := 280) runB fun u1 res kB ⟨⟨retB, hkB, hres⟩, hdsLt⟩ _ => ?_).conseq
    (by clear * -; omega) (fun _ _ _ h _ => h)
  have p1 : u1.pc = hsP 284 := by rw [retB.1, ra0]; decide
  have R01 : RegsPreserved hsClob s u1 := r0.trans retB.2.1 (by decide) (by decide)
  have mB : MemEqOutside [(0x1000, 0x1060), (0x1240, 0x1310), (0x1a40, 0x1a48), (slotA 0, slotA 47),
      (mnodeA 0, mnodeA gd.pos.uLog), (0x4500, 0x4540), (ADDR_UB, ADDR_UB + 0xb8),
      (0x5c200, 0x5c600), (0xa0000, 0xb0000), (MS_STATE, MS_TAB_END), (F - 272, F)] u0 u1 := by
    simpa [stk, hsp0] using retB.2.2
  have m01 : MemEqOutside (ftsMem F gd.pos) s u1 := fun a ha => by
    unfold ftsMem at ha; rngat ha; rw [mB a (by rng <;> omega), m0]
  have s2 := hs_steps 284 1 ftsChk (by decide) u1 p1 trivial
  set u2 := ftsChk.res.toState u1
  have r2 : RegsPreserved [] u1 u2 := SymState.regsPreserved rfl u1 _
  have m2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil rfl u1 _
  cases hres_c : res with
  | none =>
      rw [hres_c] at hres
      have p2 : u2.pc = hsP 285 := by dsimp only [u2]; ev [ftsChk.res, hres]; simp
      have s3 := hs_steps 285 2 ftsFail (by decide) u2 p2 trivial
      set u3 := ftsFail.res.toState u2
      have p3 : u3.pc = hsP 476 := by dsimp only [u3]; ev [ftsFail.res]
      have u3_10 : u3.getReg .x10 = 0#64 := by dsimp only [u3]; ev [ftsFail.res]
      have r3 : RegsPreserved [.x10] u2 u3 := SymState.regsPreserved rfl u2 _
      have m3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil rfl u2 _
      refine sdone (s2.trans s3) ⟨(R01.trans (c := hsClob) r2 (fun _ h => h) (by decide)).trans r3 (fun _ h => h) (by decide),
        fun a ha => (m3 a).trans ((m2 a).trans (m01 a ha)),
        cost_mono (cost_pre (cost_add hkB (show Cost ⟨3, 3, 0, 0⟩ 3 0 from ⟨by simp, by simp⟩))) (by clear * -; omega) (by clear * -; omega),
        p3, u3_10⟩ (by simp only [ftsChk.res, ftsFail.res]; omega)
  | some fd =>
      rcases fd with ⟨f, d0⟩
      rw [hres_c] at hres
      obtain ⟨u1_16, ha0, hb0, hfts1, hwd1, ka, kb⟩ := hres
      have p2 : u2.pc = hsP 287 := by dsimp only [u2]; ev [ftsChk.res, u1_16]; simp
      have R02 : RegsPreserved hsClob s u2 := R01.trans r2 (fun _ h => h) (by decide)
      obtain ⟨_, _, _, huL, hpe, _, _, _, _, _⟩ := pos_nums gd.pos (l := 0) (by decide)
      have hmn : mnodeA gd.pos.uLog ≤ 0x3540 := by unfold mnodeA pEnd at *; omega
      have hl2 : HsLocals F u2 gd.pos := hl.frame (by omega) (R02 .x2 (by decide)) (R02 .x3 (by decide)) (R02 .x4 (by decide))
        (fun a ha => (m2 a).trans (m01 a ha)) (by unfold ftsMem slotA ADDR_UB ADDR_DS0 MS_STATE MS_TAB_END; rw [hL0]; rng <;> omega)
      have ha2 : NodeRegs u2 .x10 .x11 .x12 f.top.1 := ⟨(r2 .x10 (by decide)).trans ha0.1, (r2 .x11 (by decide)).trans ha0.2.1, (r2 .x12 (by decide)).trans ha0.2.2⟩
      have hb2 : NodeRegs u2 .x13 .x14 .x15 f.top.2 := ⟨(r2 .x13 (by decide)).trans hb0.1, (r2 .x14 (by decide)).trans hb0.2.1, (r2 .x15 (by decide)).trans hb0.2.2⟩
      have runA := againCopy0 hF8 hFms hFhi p2 hl2 ha2 hb2 ka kb (wdigs_frame (rs := []) (fun a _ => m2 a) hwd1 (by decide) (by simp))
      refine srun (m := 250) s2 ?_ (by simp only [ftsChk.res]; omega)
      refine (SimRun.bind_flat (m₂ := 0) runA fun u3 _ kA ⟨p3, hds3, r3, m3, hkA⟩ _ => ?_).conseq (by clear * -; omega) (fun _ _ _ h _ => h)
      have hfts3 : FtsInMem u3 gd f := by
        refine ⟨node_frame m3 (node_frame (rs := []) (fun a _ => m2 a) hfts1.guard (by decide) (by simp)) (by decide) (by unfold slotA ADDR_DS0; rw [hL0]; rng <;> omega),
          fun i hi => node_frame m3 (node_frame (rs := []) (fun a _ => m2 a) (hfts1.edges i hi) (by unfold slotA; omega) (by simp)) (by unfold slotA; omega) (by unfold slotA ADDR_DS0; rw [hL0]; rng <;> omega),
          fun k hk => node_frame m3 (node_frame (rs := []) (fun a _ => m2 a) (hfts1.path k hk) (by unfold mnodeA pEnd at *; omega) (by simp)) (by unfold mnodeA pEnd at *; omega) (by unfold mnodeA pEnd ADDR_DS0 at *; rw [hL0]; rng <;> omega),
          ?_⟩
        unfold NonceAt
        rw [show ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (4 + 4)) = BitVec.ofNat 64 0x1a40 from rfl]
        exact (fr m3 (by decide) (by unfold ADDR_DS0; rw [hL0]; rng <;> omega)).trans ((m2 _).trans hfts1.nonce)
      refine sdone (Steps.refl u3) ⟨R02.trans r3 (fun _ h => h) (by decide), fun a ha => ?_,
        cost_mono (cost_pre (cost_add hkB (cost_pre (cost_add hkA (show Cost ⟨0, 0, 0, 0⟩ 0 0 from ⟨by simp, by simp⟩)))))
          (by clear * -; simp only [ftsChk.res]; omega) (by clear * -; omega),
        p3, hfts3, hds3, hdsLt f d0 hres_c⟩ (by decide)
      · unfold ftsMem at ha; rngat ha
        rw [m3 a (by unfold ADDR_DS0 at *; rw [hL0] at *; rng <;> omega), m2, m01 a (by unfold ftsMem at *; rng <;> omega)]

end ShrincsGolfCandidate.S2769.Machine.HtS
