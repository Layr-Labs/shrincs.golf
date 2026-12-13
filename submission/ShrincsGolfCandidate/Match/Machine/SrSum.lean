import ShrincsGolfCandidate.Match.Machine.SrBatchNeed
import ShrincsGolfCandidate.Match.Machine.SrLazyTree
import ShrincsGolfCandidate.Match.Machine.SrTopBlk
import ShrincsGolfCandidate.Match.Machine.SrChain
import ShrincsGolfCandidate.Match.Machine.IfaceSign
import ShrincsGolfCandidate.Match.Machine.SrTopMain

section E1SrWalk

/-!
# Tree search, second phase: the walk over the tree (`SrWalk.lean`)

`walk_spec`: from `m2_down` (118) at node `i` to `m2_next` (304) at `i`, the program is `batchP`. By induction on the tree, from `TipStmt` and `JoinStmt` (SrBatchNode).

* Budget: `wW T t i`, less `cr st` for what the lazy phase has done: `cEnt` for an entry, `cHlf` for a half-step.
* The waiting pairs of a node are a chain of `nx` fields in a child list. The second phase of the child keeps them: the lazy buckets hold the same entries before and
  after, and a bucket fixes the fields of its entries (`fld_keep`).
-/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Wk

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.MemPreds

set_option maxRecDepth 8000

variable {image : Image} {b : Word} {T : Tab} {c : Ctx}

/-! ### Entries are only added -/

theorem tips_pre (k i : Nat) : ∀ m es, PathInv (fun y => es <+: y) (tipsP c k i m es)
  | 0, es => List.prefix_refl es
  | m + 1, es => fun v => (tips_pre k i m _).mono fun _ h => (List.prefix_append _ _).trans h

theorem more_pre (β n k i : Nat) (l r : PSt) (X Y : List PEnt) : ∀ f es s q, PathInv (fun y => es <+: y) (moreP c β n k i l r X Y f es s q)
  | 0, es, _, _ => List.prefix_refl es
  | f + 1, es, s, [] => by
    rw [moreP]; split_ifs
    · exact List.prefix_refl es
    · exact more_pre β n k i l r X Y f es _ _
    · exact List.prefix_refl es
  | f + 1, es, s, p :: q => by
    rw [moreP]; split_ifs
    · exact List.prefix_refl es
    · exact fun v => (more_pre β n k i l r X Y f _ _ _).mono fun _ h => (List.prefix_append _ _).trans h

theorem use_pre (k i : Nat) (l r : PSt) (F : List PEnt) : ∀ ps es out, PathInv (fun y => es <+: y.1) (useP c k i l r F ps es out)
  | [], es, _ => List.prefix_refl es
  | p :: ps, es, out => by
    rw [useP]; split
    · exact use_pre k i l r F ps es _
    · exact fun v => (use_pre k i l r F ps _ _).mono fun _ h => (List.prefix_append _ _).trans h

theorem batch_pre : ∀ t k i st, PathInv (fun y : PSt × Nat × List Nat => st.es <+: y.1.es) (batchP c t k i st)
  | .tip _, k, i, .tip es => (tips_pre k i _ es).bind fun _ h => h
  | .join β n tl tr, k, i, .join es l r s q => by
    rw [batchP_join]
    refine (batch_pre tl _ _ l).bind fun L _ => (batch_pre tr _ _ r).bind fun R _ => PathInv.bind (P := fun y : List PEnt × Nat × List Nat => es <+: y.1) ?_ fun y (h : es <+: y.1) => (show es <+: y.1 from h)
    exact (more_pre β n k i _ _ _ _ _ es s q).bind fun F hF => (use_pre k i _ _ F _ F []).bind fun _ h => hF.trans h
  | .tip _, _, _, .join es _ _ _ _ => List.prefix_refl es
  | .join .., _, _, .tip es => List.prefix_refl es

theorem AmtSafe.inv {α : Type} {s : MachineState} {i : OracleComp HashSpec α} {K : Nat} {Q : MachineState → α → Nat → Nat → Prop} {P : α → Prop} (h : AmtSafe image s i K Q)
    (hP : PathInv P i) : AmtSafe image s i K fun u a k m => Q u a k m ∧ P a :=
  (SafeSimRun.inv h hP).conseq le_rfl fun _ _ _ ⟨⟨k, h0, h1, h2, h3⟩, hp⟩ _ => ⟨k, h0, h1, h2, h3, hp⟩

/-! ### Frames -/

theorem own_wrk (hT : TabOK T) {j a : Nat} (hj : j < 2 * T.tip0) (h : Own T j a) : ¬ (0x118000 ≤ a ∧ a < 0x190000 ∨ 0x58c000 ≤ a ∧ a < 0x5b8000) := by
  have h0 := hT.tip0.2
  rcases h with h | ⟨h, h1 | h1 | h1⟩
  · unfold Tab.sa at h; omega
  · have := hT.eb j h; omega
  · have := hT.lb j h; omega
  · have := hT.ub j h; omega

theorem chg_own (hT : TabOK T) {S : Nat → Prop} {s u : MachineState} (h : ChgB T S s u) {j : Nat} (h1 : 1 ≤ j) (h2 : j < 2 * T.tip0) (hS : ¬ S j) (a : Nat) (ha : Own T j a) :
    u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) :=
  h a (own_scrZ hT h2 ha).2 (own_scrZ hT h2 ha).1 (own_wrk hT h2 ha) fun j' a1 a2 a3 a4 => hS (hT.sep j' j a a1 a2 h1 h2 a4 ha ▸ a3)

theorem ChgB.trans' {S S' R : Nat → Prop} {s t u : MachineState} (h : ChgB T S s t) (h' : ChgB T S' t u) (h1 : ∀ j, S j → R j) (h2 : ∀ j, S' j → R j) : ChgB T R s u :=
  fun a a1 a2 a3 a4 => (h' a a1 a2 a3 fun j b1 b2 b3 => a4 j b1 b2 (h2 j b3)).trans (h a a1 a2 a3 fun j b1 b2 b3 => a4 j b1 b2 (h1 j b3))

/-- Same memory on the entries of a node. -/
theorem ents_frame {s u : MachineState} {eb : Nat} {es : List PEnt} (he : ∀ j < es.length, ∀ z < 24, u.getMem (BitVec.ofNat 64 (eb + 24 * j + z)) = s.getMem (BitVec.ofNat 64 (eb + 24 * j + z)))
    (h : EntsAt s eb es) : EntsAt u eb es := fun j hj => by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := h j hj
  exact ⟨⟨(he j hj 0 (by omega)).trans h1, (he j hj 8 (by omega)).trans h2, h3⟩, by unfold lw at h4 ⊢; rw [he j hj 16 (by omega)]; exact h4, h5⟩

theorem NodeD.frame {s u : MachineState} {i rd nF : Nat} {es : List PEnt} {us : List Nat} (hi : T.Nd i) (hm : ∀ a, Own T i a → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a))
    (h : NodeD T s i rd es nF us) : NodeD T u i rd es nF us := by
  have hr := h.room
  have he : ∀ j < es.length, ∀ z < 24, u.getMem (BitVec.ofNat 64 (T.eb i + 24 * j + z)) = s.getMem (BitVec.ofNat 64 (T.eb i + 24 * j + z)) := fun j hj z hz =>
    hm _ (Or.inr ⟨hi, Or.inl ⟨by omega, by omega⟩⟩)
  have hb : ∀ x < 2 ^ T.bt i, u.getMem (BitVec.ofNat 64 (T.ub i + 8 * x)) = s.getMem (BitVec.ofNat 64 (T.ub i + 8 * x)) := fun x hx => hm _ (Or.inr ⟨hi, Or.inr (Or.inr ⟨by omega, by omega⟩)⟩)
  have hb' : ∀ x < 2 ^ T.bt i, u.getMem (BitVec.ofNat 64 (T.lb i + 8 * x)) = s.getMem (BitVec.ofNat 64 (T.lb i + 8 * x)) := fun x hx => hm _ (Or.inr ⟨hi, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩)
  have hc : ∀ f (l : List Nat), (∀ j ∈ l, j < es.length) → Chain f s (T.eb i) l → Chain f u (T.eb i) l := fun f => Chain.frameZ fun j hj => he j hj 16 (by omega)
  refine ⟨(hm _ (Or.inl ⟨le_rfl, by omega⟩)).trans h.cnt, (hm _ (Or.inl ⟨by omega, by omega⟩)).trans h.full, hr, h.rdl, h.le, ents_frame he h.ents, h.lt, h.nodup, ?_, fun h4 j hj hr' => ?_, fun h4 x hx => ?_⟩
  · have hu := h.use
    unfold UseB at hu ⊢
    split_ifs at hu ⊢
    · have := hb 0 (by positivity)
      exact ⟨this.trans hu.1, hc _ _ h.lt hu.2⟩
    · exact fun x hx => ⟨(hb x hx).trans (hu x hx).1, hc _ _ (fun j hj => h.lt j (List.mem_of_mem_filter hj)) (hu x hx).2⟩
  · have := h.nx h4 j hj hr'
    unfold fld lw at this ⊢; rw [he j hj 16 (by omega)]; exact this
  · refine ⟨(hb' x hx).trans (h.bk h4 x hx).1, hc _ _ (fun j hj => ?_) (h.bk h4 x hx).2⟩
    have := List.mem_range.mp (List.mem_of_mem_filter hj)
    have := h.rdl; have := h.le; omega

/-- A chain fixes the fields of its entries. -/
theorem chain_fld {f eb : Nat} {s u : MachineState} : ∀ {l : List Nat}, Chain f s eb l → Chain f u eb l → ∀ j ∈ l, fld f u eb j = fld f s eb j
  | _ :: _, h, h', j, hj => by
    rcases List.mem_cons.1 hj with rfl | hj
    · exact h'.1.trans h.1.symm
    · exact chain_fld h.2 h'.2 j hj

theorem fld_keep {s u : MachineState} {lb eb β rd : Nat} {es es' : List PEnt} (h : Bkts 32 s lb eb β es (List.range rd)) (h' : Bkts 32 u lb eb β es' (List.range rd)) (hp : es <+: es')
    (hr : rd ≤ es.length) : ∀ j < rd, fld 32 u eb j = fld 32 s eb j := fun j hj => by
  have hx : (es.getD j default).v.toNat % 2 ^ β < 2 ^ β := Nat.mod_lt _ (by positivity)
  have e : inB β es' (List.range rd) = inB β es (List.range rd) := funext fun x => List.filter_congr fun a ha => by
    have ha := List.mem_range.1 ha
    obtain ⟨z, rfl⟩ := hp
    rw [List.getD_append _ _ _ _ (by omega)]
  have h2 := (h' _ hx).2
  rw [e] at h2
  exact chain_fld (h _ hx).2 h2 j (List.mem_filter.2 ⟨List.mem_range.2 hj, by simp⟩)

theorem chain_to {f eb n : Nat} {s u : MachineState} (h : ∀ j < n, fld f u eb j = fld f s eb j) : ∀ l : List Nat, (∀ j ∈ l, j < n) → Chain f s eb l → Chain f u eb l
  | [], _, _ => trivial
  | j :: l, hl, ⟨a, b⟩ => ⟨(h j (hl j List.mem_cons_self)).trans a, chain_to h l (fun k hk => hl k (List.mem_cons_of_mem _ hk)) b⟩

/-- `EntT` below the root, with the range of the nodes. -/
def EntN (T : Tab) (s : MachineState) : Nat → PSt → Prop
  | i, .tip es => i < 2 * T.tip0 ∧ EntsAt s (T.eb i) es ∧ es.length ≤ T.room i
  | i, .join es l r _ _ => i < 2 * T.tip0 ∧ (EntsAt s (T.eb i) es ∧ es.length ≤ T.room i) ∧ EntN T s (2 * i) l ∧ EntN T s (2 * i + 1) r
theorem EntN.t {s : MachineState} : ∀ {i : Nat} {st : PSt}, EntN T s i st → EntT T s i st
  | _, .tip _, h => h.2
  | _, .join .., h => ⟨fun _ => h.2.1, h.2.2.1.t, h.2.2.2.t⟩
theorem ents_own {s u : MachineState} {i : Nat} {es : List PEnt} (hi : T.Nd i) (hr : es.length ≤ T.room i) (hm : ∀ a, Own T i a → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a))
    (h : EntsAt s (T.eb i) es) : EntsAt u (T.eb i) es := ents_frame (fun _ _ _ _ => hm _ (Or.inr ⟨hi, Or.inl ⟨by omega, by omega⟩⟩)) h
theorem EntN.frame {s u : MachineState} : ∀ {i : Nat} {st : PSt}, 2 ≤ i → (∀ j, Sub i j → j < 2 * T.tip0 → ∀ a, Own T j a → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)) →
    EntN T s i st → EntN T u i st
  | i, .tip _, hi, hm, ⟨h1, h2, h3⟩ => ⟨h1, ents_own ⟨hi, h1⟩ h3 (hm i (Sub.reflZ i) h1) h2, h3⟩
  | i, .join .., hi, hm, ⟨h1, ⟨h2, h3⟩, h4, h5⟩ => ⟨h1, ⟨ents_own ⟨hi, h1⟩ h3 (hm i (Sub.reflZ i) h1) h2, h3⟩,
      EntN.frame (by omega) (fun j hj => hm j (Sub.upZ (e := 0) (by omega) hj)) h4, EntN.frame (by omega) (fun j hj => hm j (Sub.upZ (e := 1) (by omega) hj)) h5⟩
/-- The entries of the top node are given. -/
theorem EntN.kid {s u : MachineState} {i : Nat} {st : PSt} (hi : 2 ≤ i) (h : EntN T s i st) (he : EntsAt u (T.eb i) st.es)
    (hm : ∀ j, 2 * i ≤ j → j < 2 * T.tip0 → ∀ a, Own T j a → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)) : EntN T u i st := by
  cases st with
  | tip es => exact ⟨h.1, he, h.2.2⟩
  | join es l r a q =>
    exact ⟨h.1, ⟨he, h.2.1.2⟩, h.2.2.1.frame (by omega) fun j hj => hm j hj.geZ, h.2.2.2.frame (by omega) fun j hj => hm j (by have := Sub.geZ hj; omega)⟩

/-! ### Budget -/

/-- Half-steps that the lazy phase has made. -/
def hs : PSt → Nat
  | .tip _ => 0
  | .join _ l r s _ => s + hs l + hs r
/-- What the lazy phase has already done. -/
def cr (st : PSt) : Nat := cEnt * tot st + cHlf * hs st
/-- **Own cycles of the second phase** in the subtree `t` at node `i`. -/
def wW (T : Tab) : Tr → Nat → Nat
  | .tip r, i => cEnt * r + wTip r + 3 * zW T i + 1
  | .join _ n l r, i => cEnt * (2 * n) + cHlf * (2 * l.cap) + wJoin n l.cap + 3 * zW T i + 15 + wW T l (2 * i) + wW T r (2 * i + 1)

theorem cr_le : ∀ {t : Tr} {st : PSt} {i k x : Nat}, Fits T c t i k x → Even t st → st.es.length ≤ t.cap ∧ cr st + 1 ≤ wW T t i ∧ tot st ≤ t.hardAt
  | .tip r, .tip es, i, k, x, _, e => by
    have e : es.length ≤ r := e
    refine ⟨e, ?_, e⟩
    simp only [cr, tot, hs, wW, cEnt, cHlf]; omega
  | .join _ n l r, .join es a b' s q, i, k, x, f, e => by
    obtain ⟨e1, e2, e3, e4, e5⟩ := e
    obtain ⟨-, -, -, -, f5, f6, f7⟩ := f
    obtain ⟨a1, a2, a3⟩ := cr_le f6 e4
    obtain ⟨b1, b2, b3⟩ := cr_le f7 e5
    refine ⟨e1, ?_, ?_⟩
    · simp only [cr, tot, hs, wW, cEnt, cHlf] at a2 b2 ⊢; omega
    · simp only [tot, Tr.hardAt]; omega
  | .tip _, .join .., _, _, _, _, e => e.elim
  | .join .., .tip _, _, _, _, _, e => e.elim

/-! ### Down and up -/

theorem log2_kid {i e : Nat} (hi : 1 ≤ i) (he : e < 2) : (2 * i + e).log2 = i.log2 + 1 := by
  rw [Nat.log2_def, if_pos (by omega)]; congr 2; omega

theorem env_mem {s t : MachineState} (e : Env T s) {cl : List Reg} (hr : RegsPreserved cl s t) (hcl : ∀ r ∈ [Reg.x2, .x18, .x19, .x20, .x21, .x22, .x23], r ∉ cl) (hm : ∀ a, t.getMem a = s.getMem a) :
    Env T t := by
  have h : ∀ r ∈ [Reg.x2, .x18, .x19, .x20, .x21, .x22, .x23], t.getReg r = s.getReg r := fun r h => hr r (hcl r h)
  refine ⟨(h _ (by simp)).trans e.sp, (h _ (by simp)).trans e.s2, (h _ (by simp)).trans e.s3, (h _ (by simp)).trans e.s4, (h _ (by simp)).trans e.s5, (h _ (by simp)).trans e.s6,
    (h _ (by simp)).trans e.s7, fun d hd k hk => (hm _).trans (e.tab d hd k hk), fun i h1 h2 => ?_⟩
  have := e.inp i h1 h2
  unfold NodeAt at this ⊢
  simpa only [hm] using this

/-- SafeSteps that only move between nodes. -/
structure Mv (image : Image) (b : Word) (T : Tab) (n p j : Nat) (s t : MachineState) : Prop where
  run : SafeSteps image s n n t
  pc : t.pc = ad b p
  at_ : AtN T t j
  env : Env T t
  regs : RegsPreserved [.x5, .x8, .x9] s t
  mem : ∀ a, t.getMem a = s.getMem a

theorem mv_tip (hc : SrAt image b) (hT : TabOK T) {s : MachineState} {i : Nat} (e : Env T s) (hA : AtN T s i) (hi : T.tip0 ≤ i) (hi2 : i < 2 * T.tip0) (hpc : s.pc = ad b 118) : ∃ t, Mv image b T 1 122 i s t := by
  have h0 := hT.tip0
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨t, h, m⟩ := Top.tD hc.search s hpc
  rw [hA.1, e.s4, tn (by omega), tn (by omega), if_neg (by omega)] at h
  exact ⟨t, h.run, h.pc, ⟨(h.keep .x8).trans hA.1, (h.keep .x9).trans hA.2⟩, env_mem e h.regs (by decide) m, h.regs.mono (by decide), m⟩

theorem mv_down (hc : SrAt image b) (hT : TabOK T) {s : MachineState} {i : Nat} (e : Env T s) (hA : AtN T s i) (h1 : 1 ≤ i) (hi : i < T.tip0) (hpc : s.pc = ad b 118) : ∃ t, Mv image b T 4 118 (2 * i) s t := by
  have h0 := hT.tip0
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨t, h, m⟩ := Top.tD hc.search s hpc
  rw [hA.1, e.s4, tn (by omega), tn (by omega), if_pos (by omega)] at h
  obtain ⟨u, h', e8, e9, m'⟩ := Top.tD2 hc.search t h.pc
  have hh := h.trans h' [.x8, .x9]
  have mm : ∀ a, u.getMem a = s.getMem a := fun a => (m' a).trans (m a)
  refine ⟨u, hh.run, hh.pc, ⟨?_, ?_⟩, env_mem e hh.regs (by decide) mm, hh.regs.mono (by decide), mm⟩
  · rw [e8, h.keep .x8, hA.1, bv_shl_ofNat_eq _ 1 (by omega) (by omega)]; congr 1; ring
  · rw [e9, h.keep .x9, hA.2, show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, ad8, Tab.row, Tab.row, show (2 * i).log2 = i.log2 + 1 from log2_kid (e := 0) h1 (by omega)]; congr 1

theorem mv_right (hc : SrAt image b) (hT : TabOK T) {s : MachineState} {i : Nat} (e : Env T s) (hA : AtN T s (2 * i)) (h1 : 1 ≤ i) (hi : i < T.tip0) (hpc : s.pc = ad b 304) : ∃ t, Mv image b T 3 118 (2 * i + 1) s t := by
  have h0 := hT.tip0
  obtain ⟨t, h, e8, m⟩ := Top.tM hc.search s hpc
  have hz : s.getReg .x8 &&& 1#64 = 0#64 := by
    rw [hA.1]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt (by omega), show (1#64 : Word).toNat = 1 from rfl, Nat.and_one_is_mod]; simp
  rw [if_pos hz] at h
  refine ⟨t, h.run, h.pc, ⟨by rw [e8, hA.1]; exact ad8 _ 1, ?_⟩, env_mem e h.regs (by decide) m, h.regs.mono (by decide), m⟩
  rw [h.keep .x9, hA.2, Tab.row, Tab.row, log2_kid (e := 1) h1 (by omega), show (2 * i).log2 = i.log2 + 1 from log2_kid (e := 0) h1 (by omega)]

theorem wk_sub_one (n : Nat) : BitVec.ofNat 64 (n + 1) + 18446744073709551615#64 = BitVec.ofNat 64 n := by
  rw [show (18446744073709551615#64 : Word) = -BitVec.ofNat 64 1 by decide +kernel, ← ad8, add_neg_cancel_right]
theorem wk_sub_row (n : Nat) : BitVec.ofNat 64 (n + 64) + 18446744073709551552#64 = BitVec.ofNat 64 n := by
  rw [show (18446744073709551552#64 : Word) = -BitVec.ofNat 64 64 by decide +kernel, ← ad8, add_neg_cancel_right]

theorem mv_up (hc : SrAt image b) (hT : TabOK T) {s : MachineState} {i : Nat} (e : Env T s) (hA : AtN T s (2 * i + 1)) (h1 : 2 ≤ i) (hi : i < T.tip0) (hpc : s.pc = ad b 304) : ∃ t, Mv image b T 8 137 i s t := by
  have h0 := hT.tip0
  obtain ⟨t, h, e8, m⟩ := Top.tM hc.search s hpc
  have hz : ¬ s.getReg .x8 &&& 1#64 = 0#64 := by
    rw [hA.1]; intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt (by omega), show (1#64 : Word).toNat = 1 from rfl, Nat.and_one_is_mod, show (0#64 : Word).toNat = 0 from rfl] at this
    omega
  rw [if_neg hz] at h
  obtain ⟨u, h', f8, f9, m'⟩ := Top.tM2 hc.search t h.pc
  have hv : (t.getReg .x8 + 18446744073709551615#64) >>> 1 = BitVec.ofNat 64 i := by
    rw [e8, hA.1, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, ad8, wk_sub_one]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), Nat.shiftRight_eq_div_pow]; omega
  have hn : ¬ (t.getReg .x8 + 18446744073709551615#64) >>> 1 = 1#64 := by
    rw [hv]; intro h
    have := congrArg BitVec.toNat h
    rw [bv_ofNat_toNat_of_lt (by omega), show (1#64 : Word).toNat = 1 from rfl] at this; omega
  rw [if_neg hn] at h'
  have hh := h.trans h' [.x5, .x8, .x9]
  have mm : ∀ a, u.getMem a = s.getMem a := fun a => (m' a).trans (m a)
  refine ⟨u, hh.run, hh.pc, ⟨f8.trans hv, ?_⟩, env_mem e hh.regs (by decide) mm, hh.regs, mm⟩
  rw [f9, h.keep .x9, hA.2, Tab.row, Tab.row, log2_kid (e := 1) (by omega) (by omega), show T.tb + 64 * (i.log2 + 1) = T.tb + 64 * i.log2 + 64 by ring, wk_sub_row]

end ShrincsGolfCandidate.S2769.Machine.Sr.Wk

end E1SrWalk

section E1SrWalkTop

/-!
# Tree search, second phase: `BatchTop` from the statements for one node (`SrWalkTop.lean`)

`walk_spec` is the induction; `batch_top` gives `BatchTop` for every price `cL ≤ 240` of a lazy entry, with `wT cL` own cycles for a subtree.
`wAll_eq`: the sum for both children of the root, as a number that depends only on the shape of the tree.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Wk

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.MemPreds

set_option maxRecDepth 8000

variable {image : Image} {b : Word} {T : Tab} {c : Ctx}

/-- After the second phase of the subtree `t` at node `i`; `m` calls. -/
structure Post (T : Tab) (b : Word) (t : Tr) (i : Nat) (s : MachineState) (st : PSt) (u : MachineState) (y : PSt × Nat × List Nat) (m : Nat) : Prop where
  node : PostB T b i (Sub i) s u st.es.length y.1.es y.2.1 y.2.2
  ent : EntN T u i y.1
  le1 : st.es.length ≤ y.2.1
  le2 : y.2.1 ≤ t.cap
  le3 : y.2.2.length ≤ t.cap
  le4 : y.1.es.length ≤ 2 * t.cap
  hard : m + tot st ≤ t.hardAt

/-- Moving between nodes keeps all that only reads memory. -/
theorem Mv.postB {n p j i rd nF : Nat} {S R : Nat → Prop} {s t u : MachineState} {es : List PEnt} {us : List Nat} (h : Mv image b T n p j s t) (hp : PostB T b i S t u rd es nF us)
    (hS : ∀ j, S j → R j) : PostB T b i R s u rd es nF us :=
  ⟨hp.env, (h.regs.mono (by decide)).trans hp.regs (fun _ h => h) (fun _ h => h), fun a ha => (hp.mem a ha).trans (h.mem a),
    fun a a1 a2 a3 a4 => (hp.chg a a1 a2 a3 fun j b1 b2 b3 => a4 j b1 b2 (hS j b3)).trans (h.mem _), hp.pc, hp.at_, hp.mark, hp.node⟩

theorem markZ_mem {s t : MachineState} (h : MarkZ s) (hm : ∀ a, t.getMem a = s.getMem a) : MarkZ t := fun i hi => (hm _).trans (h i hi)

/-- **The walk.** -/
theorem walk_spec (hc : SrAt image b) (hT : TabOK T) (hL : Lim T) (h1 : TipStmt image b) (h2 : JoinStmt image b) : ∀ (t : Tr) (i k x : Nat) (st : PSt) (s : MachineState),
    Env T s → T.Nd i → Fits T c t i k x → s.pc = ad b 118 → AtN T s i → MarkZ s → LazyAt T s t i st.es.length st → Even t st → Pd t st →
    AmtSafe image s (batchP c t k x st) (wW T t i - cr st) fun u y _ m => Post T b t i s st u y m
  | .tip r, i, k, x, .tip es, s, hE, hi, hF, hpc, hA, hm, hz, he, _ => by
    obtain rfl : r = T.R := hF.2.2.1
    have he' : es.length ≤ T.R := he
    obtain ⟨t, mv⟩ := mv_tip hc hT hE hA hF.1 hF.2.1 hpc
    have key := h1 T c i k x es t hT hL mv.env hi hF mv.pc mv.at_ (markZ_mem hm mv.mem) (NodeL.frameZ hi (fun a _ => mv.mem _) hz.1) he'
    have e : wW T (.tip T.R) i - cr (.tip es) = 1 + (cEnt * (T.R - es.length) + wTip T.R + 3 * zW T i) := by
      simp only [wW, cr, tot, hs, cEnt, cHlf]; omega
    rw [e, batchP]
    refine AmtSafe.steps mv.run le_rfl le_rfl (key.bind le_rfl fun u es' κ m hκ ⟨q1, q2, q3⟩ => AmtSafe.pure ?_)
    refine ⟨?_, ⟨hF.2.1, q3.node.ents, q3.node.room⟩, ?_, ?_, ?_, ?_, ?_⟩
    · have := mv.postB q3 (R := Sub i) fun j hj => hj ▸ Sub.reflZ i
      rw [← q2] at this
      exact this
    · exact he'.trans_eq q2.symm
    · exact q2.le
    · refine (List.length_filter_le _ _).trans ?_
      rw [List.length_range]; exact q2.le
    · change es'.length ≤ 2 * T.R; omega
    · change m + 0 + es.length ≤ T.R; omega
  | .join β n tl tr, i, k, x, .join es l r a q, s, hE, hi, hF, hpc, hA, hm, hz, he, hd => by
    obtain ⟨e1, e2, e3, e4, e5⟩ := he
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hF
    obtain ⟨d1, d2, d3⟩ := hd
    obtain ⟨z1, z2, z3, z4, z5, z6, z7⟩ := hz
    have i2 := hi.1
    obtain ⟨rfl, hask⟩ := g3 (by omega)
    have z1 := z1 (by omega)
    rw [← e2, min_self] at z6
    rw [← e3, min_self] at z7
    have ll := g6.ltZ
    have lr := g7.ltZ
    have il : T.Nd (2 * i) := ⟨by omega, ll⟩
    have ir : T.Nd (2 * i + 1) := ⟨by omega, lr⟩
    obtain ⟨cl1, cl2, cl3⟩ := cr_le g6 e4
    obtain ⟨cr1, cr2, cr3⟩ := cr_le g7 e5
    -- left child
    obtain ⟨s1, v1⟩ := mv_down hc hT hE hA (by omega) g2 hpc
    have w1 := AmtSafe.inv (walk_spec hc hT hL h1 h2 tl (2 * i) (k - 1) (2 * x) l s1 v1.env il g6 v1.pc v1.at_ (markZ_mem hm v1.mem) (LazyAt.frameZ hT g6 (by omega) (fun _ _ _ a _ => v1.mem _) z6) e4 d2)
      (batch_pre tl (k - 1) (2 * x) l)
    set M := wW T (.join β (T.cap i) tl tr) i - cr (.join es l r a q) with hM
    have hM' : M + (cEnt * es.length + cHlf * a) + cr l + cr r = cEnt * (2 * T.cap i) + cHlf * (2 * tl.cap) + wJoin (T.cap i) tl.cap + 3 * zW T i + 15 + wW T tl (2 * i) + wW T tr (2 * i + 1) := by
      rw [hM]; simp only [wW, cr, tot, hs, cEnt, cHlf] at cl2 cr2 ⊢; omega
    simp only [cEnt, cHlf] at hM'
    rw [batchP_join, show M = 4 + (M - 4) by omega]
    refine AmtSafe.steps v1.run le_rfl le_rfl (w1.bind (by omega) fun u1 L κ1 m1 hκ1 ⟨p1, pre1⟩ => ?_)
    -- right child
    obtain ⟨s2, v2⟩ := mv_right hc hT p1.node.env p1.node.at_ (by omega) g2 p1.node.pc
    have f1 : ∀ j, 1 ≤ j → j < 2 * T.tip0 → ¬ Sub (2 * i) j → ∀ a, Own T j a → s2.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun j j1 j2 j3 a ha =>
      (v2.mem _).trans ((chg_own hT p1.node.chg j1 j2 j3 a ha).trans (v1.mem _))
    have w2 := AmtSafe.inv (walk_spec hc hT hL h1 h2 tr (2 * i + 1) (k - 1) (2 * x + 1) r s2 v2.env ir g7 v2.pc v2.at_ (markZ_mem p1.node.mark v2.mem)
      (LazyAt.frameZ hT g7 (by omega) (fun j hj j2 => f1 j (by have := Sub.geZ hj; omega) j2 fun h => Sub.neZ (by omega) h hj) z7) e5 d3) (batch_pre tr (k - 1) (2 * x + 1) r)
    rw [show M - 4 - κ1 = 3 + (M - 7 - κ1) by omega]
    refine AmtSafe.steps v2.run le_rfl le_rfl (w2.bind (by omega) fun u2 R κ2 m2 hκ2 ⟨p2, pre2⟩ => ?_)
    -- the node itself
    obtain ⟨s3, v3⟩ := mv_up hc hT p2.node.env p2.node.at_ i2 g2 p2.node.pc
    have f2 : ∀ j, 1 ≤ j → j < 2 * T.tip0 → ¬ Sub (2 * i + 1) j → ∀ a, Own T j a → s3.getMem (BitVec.ofNat 64 a) = u1.getMem (BitVec.ofNat 64 a) := fun j j1 j2 j3 a ha =>
      (v3.mem _).trans ((chg_own hT p2.node.chg j1 j2 j3 a ha).trans (v2.mem _))
    have f3 : ∀ a, Own T i a → s3.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha =>
      (f2 i (by omega) hi.2 (fun h => by have := Sub.geZ h; omega) a ha).trans ((v2.mem _).symm.trans (f1 i (by omega) hi.2 (fun h => by have := Sub.geZ h; omega) a ha))
    have nl : NodeD T s3 (2 * i) l.es.length L.1.es L.2.1 L.2.2 := NodeD.frame il (f2 _ (by omega) ll fun h => by have := Sub.geZ h; omega) p1.node.node
    have nr : NodeD T s3 (2 * i + 1) r.es.length R.1.es R.2.1 R.2.2 := NodeD.frame ir (fun a _ => v3.mem _) p2.node.node
    have wt : WaitAt T s3 i a q := by
      obtain ⟨e, ps, rfl, y1, y2, y3⟩ := z3
      refine ⟨e, ps, rfl, (f3 _ (Or.inl ⟨by omega, by omega⟩)).trans y1, (f3 _ (Or.inl ⟨by omega, by omega⟩)).trans y2, ?_⟩
      rcases Nat.mod_two_eq_zero_or_one a with h0 | h0
      · rw [h0] at y3 ⊢
        exact chain_to (fld_keep (z6.nodeZ (by omega)).bk (nl.bk (by omega)) pre1 le_rfl) ps (fun j hj => by simpa [h0] using (z5 _ (List.mem_map.mpr ⟨j, hj, rfl⟩)).1) y3
      · rw [h0] at y3 ⊢
        exact chain_to (fld_keep (z7.nodeZ (by omega)).bk (nr.bk (by omega)) pre2 le_rfl) ps (fun j hj => by simpa [h0] using (z5 _ (List.mem_map.mpr ⟨j, hj, rfl⟩)).2) y3
    have l1 := p1.le1
    have l2 := p1.le2
    have r1 := p2.le1
    have r2 := p2.le2
    have a64 : a < 2 ^ 64 := by
      have := (z6.nodeZ (by omega)).room
      have := hT.eb _ il
      omega
    have w3 := h2 T c i k x tl.cap L.1 R.1 L.2.1 R.2.1 L.2.2 R.2.2 es a q s3 hT hL v3.env hi g2 hask v3.pc v3.at_ (markZ_mem p2.node.mark v3.mem) (NodeL.frameZ hi f3 z1)
      ((f3 _ (Or.inl ⟨by omega, by omega⟩)).trans z2) wt (d1.mono l1 r1) (by rw [← e2, min_eq_left l1]; exact nl) (by rw [← e3, min_eq_left r1]; exact nr) l2 (by omega) p1.le4 p1.le3 a64
    rw [g4] at w3
    simp only [cEnt, cHlf] at w3
    rw [show M - 7 - κ1 - κ2 = 8 + (M - 15 - κ1 - κ2) by omega]
    refine AmtSafe.steps v3.run le_rfl le_rfl (w3.bind (by omega) fun u y κ3 m3 hκ3 ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ => AmtSafe.pure ?_)
    have far : ∀ j, 2 * (2 * i) ≤ j → j < 2 * T.tip0 → ∀ a, Own T j a → u.getMem (BitVec.ofNat 64 a) = s3.getMem (BitVec.ofNat 64 a) := fun j j1 j2 => chg_own hT q1.chg (by omega) j2 (by omega)
    have kl : Sub i (2 * i) := Sub.upZ (e := 0) (by omega) (Sub.reflZ _)
    have kr : Sub i (2 * i + 1) := Sub.upZ (e := 1) (by omega) (Sub.reflZ _)
    have c3 := v3.postB q1 (R := Sub i) (by rintro j (rfl | rfl | rfl); exacts [Sub.reflZ _, kl, kr])
    have c1 := v1.postB p1.node (R := Sub i) fun j hj => Sub.upZ (e := 0) (by omega) hj
    have c2 := v2.postB p2.node (R := Sub i) fun j hj => Sub.upZ (e := 1) (by omega) hj
    refine ⟨⟨c3.env, (c1.regs.trans c2.regs (fun _ h => h) fun _ h => h).trans c3.regs (fun _ h => h) fun _ h => h, (c1.mem.trans c2.mem).trans c3.mem,
      ChgB.trans' (ChgB.trans' c1.chg c2.chg (fun _ h => h) fun _ h => h) c3.chg (fun _ h => h) fun _ h => h, c3.pc, c3.at_, c3.mark, c3.node⟩,
      ⟨hi.2, ⟨q1.node.ents, q1.node.room⟩, ?_, ?_⟩, q4, q5, q6, q8, ?_⟩
    · refine (p1.ent.frame (u := s3) (by omega) fun j hj j2 => f2 j (by have := Sub.geZ hj; omega) j2 fun h => Sub.neZ (by omega) hj h).kid (by omega) q2 far
    · exact (p2.ent.frame (u := s3) (by omega) fun j _ _ a _ => v3.mem _).kid (by omega) q3 fun j j1 => far j (by omega)
    · have := p1.hard; have := p2.hard
      simp only [tot, Tr.hardAt]; omega
  | .tip _, _, _, _, .join .., _, _, _, _, _, _, _, _, he, _ => he.elim
  | .join .., _, _, _, .tip _, _, _, _, _, _, _, _, _, he, _ => he.elim

/-! ### `BatchTop` -/

/-- In the lazy phase every entry below the top node has been read once. -/
theorem tot_hs : ∀ {t : Tr} {st : PSt}, Even t st → tot st = st.es.length + hs st
  | .tip _, .tip _, _ => rfl
  | .join .., .join .., e => by
    have a := tot_hs e.2.2.2.1
    have b := tot_hs e.2.2.2.2
    have := e.2.1; have := e.2.2.1
    simp only [tot, hs, PSt.es]; omega
  | .tip _, .join .., e => e.elim
  | .join .., .tip _, e => e.elim

/-- Own cycles of a subtree, if the lazy phase pays `cL` for an entry. The half-steps that read the list of node `i` are not paid here. -/
def wT (cL : Nat) (T : Tab) (t : Tr) (i : Nat) : Nat := wW T t i + (cL - cEnt) * t.cap

theorem batch_top (hc : SrAt image b) (h1 : TipStmt image b) (h2 : JoinStmt image b) {cL : Nat} (hL : cL ≤ cEnt + cHlf) : BatchTop image b cL (wT cL) := by
  intro T c t i k x st s hT hl hE hi hF hpc hA hm hz he hd
  obtain ⟨a1, a2, -⟩ := cr_le hF he
  have key : cL * tot st ≤ cr st + (cL - cEnt) * t.cap := by
    have e := tot_hs he
    have x1 : (cL - cEnt) * st.es.length ≤ (cL - cEnt) * t.cap := Nat.mul_le_mul_left _ a1
    have x2 : cL * hs st ≤ (cEnt + cHlf) * hs st := Nat.mul_le_mul_right _ hL
    have x3 : cL * st.es.length ≤ (cEnt + (cL - cEnt)) * st.es.length := Nat.mul_le_mul_right _ (by omega)
    rw [cr, e, mul_add, mul_add]
    rw [add_mul] at x2 x3
    omega
  have w := walk_spec hc hT hl h1 h2 t i k x st s hE hi hF hpc hA hm hz he hd
  refine w.mono (by unfold wT; omega) fun u y κ m hκ p => ⟨p.node.env, p.node.regs, p.node.mem, p.node.chg, p.node.pc, p.node.at_, p.node.mark, p.ent.t, p.node.node.use, p.hard, ?_⟩
  unfold wT; omega

/-! ### The sum over the tree -/

/-- `wW` from the shape alone; `z`: buckets that the top node clears. -/
def wS : Tr → Nat → Nat
  | .tip r, z => cEnt * r + wTip r + 3 * z + 1
  | .join b n l r, z => cEnt * (2 * n) + cHlf * (2 * l.cap) + wJoin n l.cap + 3 * z + 15 + wS l 1 + wS r (2 ^ b)

theorem zW_kids (hT : TabOK T) {i b : Nat} (h1 : 1 ≤ i) (hi : i < T.tip0) (hb : T.bt (2 * i) = b) : zW T (2 * i) = 1 ∧ zW T (2 * i + 1) = 2 ^ b := by
  have e := (hT.bt (2 * i) ⟨by omega, by omega⟩).2.1
  rw [show (2 * i) ^^^ 1 = 2 * i + 1 by rw [Nat.xor_one_of_even (by simp)]] at e
  exact ⟨if_pos (by omega), by rw [zW, if_neg (by omega), e, hb]⟩

theorem wW_eq (hT : TabOK T) : ∀ {t : Tr} {i k x : Nat}, Fits T c t i k x → wW T t i = wS t (zW T i)
  | .tip _, _, _, _, _ => rfl
  | .join b n l r, i, k, x, f => by
    obtain ⟨f1, f2, -, f4, -, f6, f7⟩ := f
    obtain ⟨z1, z2⟩ := zW_kids hT f1 f2 f4
    rw [wW, wS, wW_eq hT f6, wW_eq hT f7, z1, z2]

/-- Own cycles of the whole second phase below the root, with the lazy phase at `cL` for an entry. -/
def wAll (cL : Nat) : Tr → Nat
  | .tip _ => 0
  | .join b _ l r => wS l 1 + (cL - cEnt) * l.cap + (wS r (2 ^ b) + (cL - cEnt) * r.cap)

theorem wAll_eq (hT : TabOK T) (cL : Nat) {b n k : Nat} {l r : Tr} (f : Fits T c (.join b n l r) 1 k 0) : wT cL T l 2 + wT cL T r 3 = wAll cL (.join b n l r) := by
  obtain ⟨f1, f2, -, f4, -, f6, f7⟩ := f
  obtain ⟨z1, z2⟩ := zW_kids hT f1 f2 f4
  have a := wW_eq hT f6
  have b := wW_eq hT f7
  rw [z1] at a
  rw [z2] at b
  rw [wT, wT, wAll, ← a, ← b]

end ShrincsGolfCandidate.S2769.Machine.Sr.Wk

end E1SrWalkTop

section E1SrTabs

/-!
# Tree search: the seven real tables satisfy `TabOK` and `Lim`

`msT k F tb hp x2 inp` is the `Tab` of table `k` (layers 0 to 3, then the few-time top with 16, 32 and 64 owners). `msT_ok`, `msT_lim`, `msT_room`: in the situation of `MsSpec3`
(`F` = stack pointer inside `ms_search`). `msT_w`: the words that `MsTabAt` gives. The numbers are checked row by row (`rows_ok`, `rows_apart`): in every table the entries,
and also the buckets, lie in the order of the depth.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

/-! ### Rows -/

/-- Word `j` of row `d` of table `k`. -/
def tN (k d j : Nat) : Nat := (msWords.getD (80 * k + (8 * d + j)) 0).toNat
/-- End of the nodes of depth `d`. -/
def tH (k d : Nat) : Nat := min (2 ^ (d + 1)) (2 * tip0 k)
/-- Match bits. -/
def tB (k d : Nat) : Nat := (tN k d 3 + 1).log2
/-- First entry, lazy bucket and usable bucket of depth `d`. -/
def tE (k d : Nat) : Nat := tN k d 1 * 2 ^ d + tN k d 0
def tL (k d : Nat) : Nat := (2 ^ d * 2 ^ tN k d 5 + tN k d 4) % 2 ^ 64
def tU (k d : Nat) : Nat := (2 ^ d * 2 ^ tN k d 5 + tN k d 7) % 2 ^ 64

structure RowP (k d : Nat) : Prop where
  sh : tN k d 5 < 64
  bits : tN k d 3 = 2 ^ tB k d - 1
  b20 : tB k d ≤ 20
  cap1 : 1 ≤ tN k d 2
  cap2 : tN k d 2 ≤ 11264
  cap4 : 2 ≤ d → 2 * tN k d 2 ≤ 6144
  room : 2 ^ d < tip0 k → 48 * tN k d 2 ≤ tN k d 1
  roomT : 24 * tN k 0 1 ≤ tN k d 1
  bk : 8 * 2 ^ tB k d ≤ 2 ^ tN k d 5
  al1 : tN k d 1 % 8 = 0
  al2 : tE k d % 8 = 0
  al3 : 2 ^ tN k d 5 % 8 = 0
  al4 : tL k d % 8 = 0
  al5 : tU k d % 8 = 0
  e0 : 0x190000 ≤ tE k d
  e1 : tE k d + (tH k d - 2 ^ d) * tN k d 1 ≤ srEntHi
  l0 : srTabLo ≤ tL k d
  lu : tL k d ≤ tU k d
  u1 : tU k d + (tH k d - 2 ^ d) * 2 ^ tN k d 5 ≤ srTabHi
  one : d = 1 → tU k d = tL k d
  two : 2 ≤ d → tL k d + (tH k d - 2 ^ d) * 2 ^ tN k d 5 ≤ tU k d

/-- **Task 64, test values** (not the tree's row): lane E's matched bits on dc167b73 need a depth-1 cap of up to 10,745
(bit (1,0)) and a deeper cap of up to 2,728 (bit (2,1), doubled list 5,456); task 39's target row needs 10,947 and 2,472.
All pass the size rules `cap2` and `cap4` with the new arrays, and none passed the old ones. -/
example : (10947 : Nat) ≤ 11264 ∧ 2 * (2728 : Nat) ≤ 6144 ∧ 2 * (2472 : Nat) ≤ 6144 ∧ ¬ ((10745 : Nat) ≤ 8704) ∧ ¬ (2 * (2728 : Nat) ≤ 4096) := by decide

theorem rowP_iff (k d : Nat) : RowP k d ↔ (tN k d 5 < 64 ∧ tN k d 3 = 2 ^ tB k d - 1 ∧ tB k d ≤ 20 ∧ 1 ≤ tN k d 2 ∧ tN k d 2 ≤ 11264 ∧ (2 ≤ d → 2 * tN k d 2 ≤ 6144) ∧
    (2 ^ d < tip0 k → 48 * tN k d 2 ≤ tN k d 1) ∧ 24 * tN k 0 1 ≤ tN k d 1 ∧ 8 * 2 ^ tB k d ≤ 2 ^ tN k d 5 ∧ tN k d 1 % 8 = 0 ∧ tE k d % 8 = 0 ∧ 2 ^ tN k d 5 % 8 = 0 ∧ tL k d % 8 = 0 ∧
    tU k d % 8 = 0 ∧ 0x190000 ≤ tE k d ∧ tE k d + (tH k d - 2 ^ d) * tN k d 1 ≤ srEntHi ∧ srTabLo ≤ tL k d ∧ tL k d ≤ tU k d ∧ tU k d + (tH k d - 2 ^ d) * 2 ^ tN k d 5 ≤ srTabHi ∧
    (d = 1 → tU k d = tL k d) ∧ (2 ≤ d → tL k d + (tH k d - 2 ^ d) * 2 ^ tN k d 5 ≤ tU k d)) :=
  ⟨fun ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5, b6, b7, b8, b9, c1, c2, c3⟩ => ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5, b6, b7, b8, b9, c1, c2, c3⟩,
    fun ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5, b6, b7, b8, b9, c1, c2, c3⟩ => ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5, b6, b7, b8, b9, c1, c2, c3⟩⟩
instance (k d : Nat) : Decidable (RowP k d) := decidable_of_iff _ (rowP_iff k d).symm

theorem rows_ok : ∀ k < 7, ∀ d < 10, 1 ≤ d → 2 ^ d < 2 * tip0 k → RowP k d := by decide +kernel
/-- Depth `d` lies before depth `d'`. -/
def RowQ (k d' d : Nat) : Prop := 2 ^ d' < 2 * tip0 k → d < d' → 1 ≤ d →
  tE k d + (tH k d - 2 ^ d) * tN k d 1 ≤ tE k d' ∧ tU k d + (tH k d - 2 ^ d) * 2 ^ tN k d 5 ≤ tL k d'
instance (k d' d : Nat) : Decidable (RowQ k d' d) := by unfold RowQ; infer_instance
/-- The same for all pairs of depths of one table. -/
def RowsQ (k : Nat) : Prop := ∀ d' < 10, ∀ d < 10, RowQ k d' d
instance (k : Nat) : Decidable (RowsQ k) := by unfold RowsQ; infer_instance
theorem rows_apart : ∀ k < 7, RowsQ k := by decide +kernel
theorem heads_ok : ∀ k < 7, 2 ≤ tip0 k ∧ tip0 k ≤ 512 ∧ tip0 k % 2 = 0 ∧ 1 ≤ tN k 0 1 ∧ tN k 0 1 < 2 ^ 9 ∧ (tN k 0 2 = 0 ∨ tN k 0 2 = 127) := by decide +kernel
/-- Nonce ranges of the hypertree tables fit the 7-bit `step` field. -/
theorem heads_ht : ∀ k < 4, tN k 0 1 < 2 ^ 7 := by decide +kernel
theorem fts_tip_bt : ∀ k < 7, tN k 0 2 = 127 → ∀ d < 10, 2 ^ d < 2 * tip0 k → tip0 k ≤ 2 ^ (d + 1) - 1 → tB k d = 7 := by decide +kernel

/-! ### The table as a `Tab` -/

def msT (k F tb hp : Nat) (x2 : Word) (inp : Nat → Node × Node) : Tab where
  tip0 := tip0 k
  R := tN k 0 1
  few := tN k 0 2 == 127
  w d j := msWords.getD (80 * k + (8 * d + j)) 0
  eb i := tE k i.log2 + (i - 2 ^ i.log2) * tN k i.log2 1
  lb i := tL k i.log2 + (i - 2 ^ i.log2) * 2 ^ tN k i.log2 5
  ub i := tU k i.log2 + (i - 2 ^ i.log2) * 2 ^ tN k i.log2 5
  bt i := if i < tip0 k then tB k i.log2 else if tN k 0 2 == 127 then 7 else 0
  cap i := tN k i.log2 2
  F := F
  tb := tb
  hp := hp
  x2 := x2
  inp := inp

variable {k F tb hp : Nat} {x2 : Word} {inp : Nat → Node × Node}

theorem wordN (k d j : Nat) : msWords.getD (80 * k + (8 * d + j)) 0 = BitVec.ofNat 64 (tN k d j) := by unfold tN; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The head of the table, as the frame needs it. -/
theorem msT_head (hk : k < 7) : (msT k F tb hp x2 inp).w 0 0 = BitVec.ofNat 64 (tip0 k) ∧ (msT k F tb hp x2 inp).w 0 1 = BitVec.ofNat 64 (tN k 0 1) ∧
    (msT k F tb hp x2 inp).w 0 2 = if (msT k F tb hp x2 inp).few then 127#64 else 0#64 := by
  refine ⟨tip0_tab k hk, wordN k 0 1, (wordN k 0 2).trans ?_⟩
  obtain ⟨-, -, -, -, -, h | h⟩ := heads_ok k hk <;> simp [msT, h]

/-- The words in memory. -/
theorem msT_w {s : MachineState} (h : MsTabAt s (BitVec.ofNat 64 tb) k) : ∀ d < 10, ∀ j < 8, s.getMem (BitVec.ofNat 64 (tb + 64 * d + 8 * j)) = (msT k F tb hp x2 inp).w d j := fun d hd j hj => by
  have := h (8 * d + j) (by omega)
  rw [bv_ofNat_add, show tb + 8 * (8 * d + j) = tb + 64 * d + 8 * j by ring] at this
  exact this

/-- A node in its row. -/
theorem nodeRow (hk : k < 7) {i : Nat} (hi : 2 ≤ i ∧ i < 2 * tip0 k) : RowP k i.log2 ∧ 1 ≤ i.log2 ∧ i.log2 < 10 ∧ 2 ^ i.log2 ≤ i ∧ i < tH k i.log2 := by
  have h1 := Nat.log2_self_le (by omega : i ≠ 0)
  have h2 : i < 2 ^ (i.log2 + 1) := Nat.lt_log2_self
  have h3 := (heads_ok k hk).2.1
  have h4 : i.log2 < 10 := (Nat.log2_lt (by omega)).mpr (by omega)
  have h5 : 1 ≤ i.log2 := (Nat.le_log2 (by omega)).mpr (by omega)
  exact ⟨rows_ok k hk _ h4 h5 (by omega), h5, h4, h1, by unfold tH; omega⟩

theorem slot {x n w : Nat} (h : x < n) : x * w + w ≤ n * w := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right w h

theorem linW {i p w v : Nat} (hp : p ≤ i) : w * i + v = w * p + v + (i - p) * w := by
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [Nat.add_sub_cancel_left]; ring

theorem shiftW {i p sh v : Nat} (h : sh < 64) (hp : p ≤ i) : BitVec.ofNat 64 i <<< sh + BitVec.ofNat 64 v = BitVec.ofNat 64 ((p * 2 ^ sh + v) % 2 ^ 64 + (i - p) * 2 ^ sh) := by
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hp
  have e : BitVec.ofNat 64 (p + y) <<< sh = BitVec.ofNat 64 ((p + y) * 2 ^ sh) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]
  rw [e, bv_ofNat_add, Nat.add_sub_cancel_left]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_add_mod]; congr 1; ring

/-- Numbers of one node. -/
theorem msT_room (hk : k < 7) {i : Nat} (hi : (msT k F tb hp x2 inp).Nd i) :
    (msT k F tb hp x2 inp).room i ≤ 22528 ∧ 1 ≤ (msT k F tb hp x2 inp).room i ∧ (4 ≤ i → (msT k F tb hp x2 inp).room i ≤ 6144) ∧ 24 * (msT k F tb hp x2 inp).room i ≤ tN k i.log2 1 := by
  obtain ⟨r, h1, h2, h3, h4⟩ := nodeRow hk hi
  have h := heads_ok k hk
  have c1 := r.cap1
  have c2 := r.cap2
  have c5 := r.roomT
  have e : (msT k F tb hp x2 inp).room i = if i < tip0 k then 2 * tN k i.log2 2 else tN k 0 1 := rfl
  rw [e]
  split
  · have c4 := r.room (by omega)
    exact ⟨by omega, by omega, fun g => r.cap4 ((Nat.le_log2 (by omega)).mpr (by omega)), by omega⟩
  · omega

theorem msT_bt (hk : k < 7) {i : Nat} (hi : (msT k F tb hp x2 inp).Nd i) : 8 * 2 ^ (msT k F tb hp x2 inp).bt i ≤ 2 ^ tN k i.log2 5 := by
  obtain ⟨r, _, h4, h3, _⟩ := nodeRow hk hi
  have b1 := r.bk
  have e : (msT k F tb hp x2 inp).bt i = if i < tip0 k then tB k i.log2 else if tN k 0 2 == 127 then 7 else 0 := rfl
  rw [e]
  split
  · exact b1
  · split
    · rename_i hlt h7
      have hi_lt : i < 2 ^ (i.log2 + 1) := Nat.lt_log2_self
      have hhi : i < 2 * tip0 k := hi.2
      have htb := fts_tip_bt k hk (beq_iff_eq.mp h7) i.log2 h4 (by omega) (by omega)
      rwa [htb] at b1
    · have := Nat.two_pow_pos (tB k i.log2); omega

/-- **Limits of the work arrays.** -/
theorem msT_lim (hk : k < 7) : Lim (msT k F tb hp x2 inp) := ⟨fun i hi h4 => (msT_room hk hi).2.2.1 h4, fun i hi _ => (nodeRow hk hi).1.cap2⟩

/-- Where an address of a node is, with the row and the place in it. -/
theorem own_row (hk : k < 7) {i a : Nat} (hi : 1 ≤ i) (h : Own (msT k F tb hp x2 inp) i a) :
    (0x110000 + 32 * i ≤ a ∧ a < 0x110000 + 32 * i + 32) ∨ ((2 ≤ i ∧ i < 2 * tip0 k) ∧
      ((tE k i.log2 + (i - 2 ^ i.log2) * tN k i.log2 1 ≤ a ∧ a < tE k i.log2 + ((i - 2 ^ i.log2) * tN k i.log2 1 + tN k i.log2 1)) ∨
       (tL k i.log2 + (i - 2 ^ i.log2) * 2 ^ tN k i.log2 5 ≤ a ∧ a < tL k i.log2 + ((i - 2 ^ i.log2) * 2 ^ tN k i.log2 5 + 2 ^ tN k i.log2 5)) ∨
       (tU k i.log2 + (i - 2 ^ i.log2) * 2 ^ tN k i.log2 5 ≤ a ∧ a < tU k i.log2 + ((i - 2 ^ i.log2) * 2 ^ tN k i.log2 5 + 2 ^ tN k i.log2 5)))) := by
  rcases h with h | ⟨hN, h⟩
  · exact Or.inl h
  · have r := (msT_room hk hN).2.2.2
    have b := msT_bt hk hN
    have e1 : (msT k F tb hp x2 inp).eb i = tE k i.log2 + (i - 2 ^ i.log2) * tN k i.log2 1 := rfl
    have e2 : (msT k F tb hp x2 inp).lb i = tL k i.log2 + (i - 2 ^ i.log2) * 2 ^ tN k i.log2 5 := rfl
    have e3 : (msT k F tb hp x2 inp).ub i = tU k i.log2 + (i - 2 ^ i.log2) * 2 ^ tN k i.log2 5 := rfl
    rw [e1, e2, e3] at h
    exact Or.inr ⟨hN, by omega⟩

/-- An address of two nodes: the depth of the first is not smaller. -/
theorem sep_le (hk : k < 7) {i j a : Nat} (hi : 1 ≤ i) (hi2 : i < 2 * tip0 k) (hj : 1 ≤ j) (hj2 : j < 2 * tip0 k) (h1 : Own (msT k F tb hp x2 inp) i a) (h2 : Own (msT k F tb hp x2 inp) j a) :
    i = j ∨ 2 ≤ i ∧ 2 ≤ j ∧ j.log2 ≤ i.log2 := by
  have t := heads_ok k hk
  rcases own_row hk hi h1 with p | ⟨n1, p⟩ <;> rcases own_row hk hj h2 with q | ⟨n2, q⟩
  · left; omega
  · obtain ⟨r, -, -, -, -⟩ := nodeRow hk n2
    have := r.e0; have := r.l0; have := r.lu
    omega
  · obtain ⟨r, -, -, -, -⟩ := nodeRow hk n1
    have := r.e0; have := r.l0; have := r.lu
    omega
  · right
    refine ⟨n1.1, n2.1, ?_⟩
    by_contra c
    obtain ⟨r1, a1, a2, a3, a4⟩ := nodeRow hk n1
    obtain ⟨r2, b1, b2, b3, b4⟩ := nodeRow hk n2
    obtain ⟨c1, c2⟩ := rows_apart k hk j.log2 b2 i.log2 a2 (by omega) (by omega) a1
    have s1 := slot (w := tN k i.log2 1) (show i - 2 ^ i.log2 < tH k i.log2 - 2 ^ i.log2 by omega)
    have s2 := slot (w := 2 ^ tN k i.log2 5) (show i - 2 ^ i.log2 < tH k i.log2 - 2 ^ i.log2 by omega)
    have s3 := slot (w := tN k j.log2 1) (show j - 2 ^ j.log2 < tH k j.log2 - 2 ^ j.log2 by omega)
    have := r1.e1; have := r1.l0; have := r1.lu; have := r2.e1; have := r2.l0; have := r2.lu
    omega

theorem msT_sep (hk : k < 7) {i j a : Nat} (hi : 1 ≤ i) (hi2 : i < 2 * tip0 k) (hj : 1 ≤ j) (hj2 : j < 2 * tip0 k) (h1 : Own (msT k F tb hp x2 inp) i a)
    (h2 : Own (msT k F tb hp x2 inp) j a) : i = j := by
  rcases sep_le hk hi hi2 hj hj2 h1 h2 with h | ⟨i1, j1, g1⟩
  · exact h
  rcases sep_le hk hj hj2 hi hi2 h2 h1 with h | ⟨-, -, g2⟩
  · exact h.symm
  have g : j.log2 = i.log2 := by omega
  have t := heads_ok k hk
  obtain ⟨r, a1, a2, a3, a4⟩ := nodeRow hk ⟨i1, hi2⟩
  obtain ⟨-, b1, b2, b3, b4⟩ := nodeRow hk ⟨j1, hj2⟩
  have p := own_row hk hi h1
  have q := own_row hk hj h2
  rw [g] at q b3 b4
  have e0 := r.e0; have e1 := r.e1; have l0 := r.l0; have lu := r.lu; have one := r.one; have two := r.two
  have s1 := slot (w := tN k i.log2 1) (show i - 2 ^ i.log2 < tH k i.log2 - 2 ^ i.log2 by omega)
  have s2 := slot (w := 2 ^ tN k i.log2 5) (show i - 2 ^ i.log2 < tH k i.log2 - 2 ^ i.log2 by omega)
  have s3 := slot (w := tN k i.log2 1) (show j - 2 ^ i.log2 < tH k i.log2 - 2 ^ i.log2 by omega)
  have s4 := slot (w := 2 ^ tN k i.log2 5) (show j - 2 ^ i.log2 < tH k i.log2 - 2 ^ i.log2 by omega)
  by_contra hne
  have d1 : i.log2 = 1 ∨ 2 ≤ i.log2 := by omega
  rcases Nat.lt_or_gt_of_ne hne with c | c
  · have k1 := slot (w := tN k i.log2 1) (show i - 2 ^ i.log2 < j - 2 ^ i.log2 by omega)
    have k2 := slot (w := 2 ^ tN k i.log2 5) (show i - 2 ^ i.log2 < j - 2 ^ i.log2 by omega)
    rcases d1 with d1 | d1
    · have := one d1; omega
    · have := two d1; omega
  · have k1 := slot (w := tN k i.log2 1) (show j - 2 ^ i.log2 < i - 2 ^ i.log2 by omega)
    have k2 := slot (w := 2 ^ tN k i.log2 5) (show j - 2 ^ i.log2 < i - 2 ^ i.log2 by omega)
    rcases d1 with d1 | d1
    · have := one d1; omega
    · have := two d1; omega

/-- **The real tables are good**, wherever `MsSpec3` allows the table, the heap and the stack. `F + 144` is the stack pointer of the caller. -/
theorem msT_ok (hk : k < 7) (hF : F % 8 = 0) (hF0 : 0xfe0000 ≤ F) (hF1 : F + 144 ≤ MEMORY_BYTES) (ht : tb % 8 = 0) (ht0 : F + 144 ≤ tb) (ht1 : tb + 640 ≤ MEMORY_BYTES)
    (hh : hp % 8 = 0) (hh0 : 0x1060 ≤ hp) (hh1 : hp + 128 * tip0 k ≤ MS_STATE) : TabOK (msT k F tb hp x2 inp) := by
  have q1 : MS_TAB_END = srTabHi := rfl
  have q2 : MS_STATE = 0x110000 := rfl
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := heads_ok k hk
  have eE : ∀ i, (msT k F tb hp x2 inp).eb i = tE k i.log2 + (i - 2 ^ i.log2) * tN k i.log2 1 := fun _ => rfl
  have eL : ∀ i, (msT k F tb hp x2 inp).lb i = tL k i.log2 + (i - 2 ^ i.log2) * 2 ^ tN k i.log2 5 := fun _ => rfl
  have eU : ∀ i, (msT k F tb hp x2 inp).ub i = tU k i.log2 + (i - 2 ^ i.log2) * 2 ^ tN k i.log2 5 := fun _ => rfl
  have eB : ∀ i, (msT k F tb hp x2 inp).bt i = if i < tip0 k then tB k i.log2 else if tN k 0 2 == 127 then 7 else 0 := fun _ => rfl
  have eW : ∀ d j, (msT k F tb hp x2 inp).w d j = BitVec.ofNat 64 (tN k d j) := wordN k
  have sh' : ∀ i, (msT k F tb hp x2 inp).Nd i → ((msT k F tb hp x2 inp).w i.log2 5).toNat = tN k i.log2 5 := fun i hi => rfl
  have tbo : ∀ a, (msT k F tb hp x2 inp).tb ≤ a → a < (msT k F tb hp x2 inp).tb + 640 → ¬ Scr (msT k F tb hp x2 inp) a ∧ (a < 0x110000 ∨ srTabHi ≤ a) := fun a h1 _ => by
    have h1' : tb ≤ a := h1
    show ¬ ((0x1000 ≤ a ∧ a < 0x1060) ∨ F + 112 ≤ a ∧ a < F + 144) ∧ _
    omega
  refine ⟨⟨t1, t2⟩, ⟨t4, t5⟩, ⟨hF, hF0, hF1⟩, ⟨ht, ht1⟩, ⟨hh, hh1⟩, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_,
    fun i j a h1 h2 h3 h4 h5 h6 => msT_sep hk h1 h2 h3 h4 h5 h6, fun i hi h4 => ?_, tbo, hh0, show 0xfe0000 ≤ tb by omega⟩
  all_goals obtain ⟨r, a1, a2, a3, a4⟩ := nodeRow hk hi
  all_goals have s1 := slot (w := tN k i.log2 1) (show i - 2 ^ i.log2 < tH k i.log2 - 2 ^ i.log2 by omega)
  all_goals have s2 := slot (w := 2 ^ tN k i.log2 5) (show i - 2 ^ i.log2 < tH k i.log2 - 2 ^ i.log2 by omega)
  all_goals have hr := msT_room hk hi
  all_goals have hb := msT_bt hk hi
  · have m1 : (i - 2 ^ i.log2) * tN k i.log2 1 % 8 = 0 := by rw [Nat.mul_mod, r.al1]; simp
    have z1 := r.al2; have z2 := r.e0; have z3 := r.e1
    refine ⟨?_, ?_⟩
    · rw [eW, eW, eE, ← BitVec.ofNat_mul, bv_ofNat_add]
      exact congrArg _ (linW a3)
    · rw [eE]; omega
  · exact ⟨eW _ _, hr.2.1, by omega⟩
  · have x1 : (i ^^^ 1) / 2 = i / 2 := by rw [Nat.xor_div_two]; simp
    have x2 : (i ^^^ 1) % 2 = (i + 1) % 2 := Nat.xor_mod_two_eq
    have i2 := hi.1
    have i3 : i < 2 * tip0 k := hi.2
    have lg : (i ^^^ 1).log2 = i.log2 := by rw [log2_half (by omega : 2 ≤ i ^^^ 1), log2_half i2, x1]
    have lt : (i ^^^ 1 < tip0 k) = (i < tip0 k) := propext (by omega)
    have b20 := r.b20
    refine ⟨by rw [eB]; split <;> (try split) <;> omega, by rw [eB, eB, lg]; simp only [lt], ?_⟩
    show if i < tip0 k then _ else _
    split
    · rename_i c; rw [eW, eB, if_pos c, ← r.bits]
    · rename_i c; rw [eB, if_neg c]; rfl
  · rw [sh' i hi]; exact r.sh
  · have m1 : (i - 2 ^ i.log2) * 2 ^ tN k i.log2 5 % 8 = 0 := by rw [Nat.mul_mod, r.al3]; simp
    have z1 := r.al4; have z2 := r.l0; have z3 := r.lu; have z4 := r.u1
    refine ⟨?_, ?_⟩
    · rw [sh' i hi, eW, eL]; exact shiftW r.sh a3
    · rw [eL]; omega
  · have m1 : (i - 2 ^ i.log2) * 2 ^ tN k i.log2 5 % 8 = 0 := by rw [Nat.mul_mod, r.al3]; simp
    have z1 := r.al5; have z2 := r.l0; have z3 := r.lu; have z4 := r.u1
    refine ⟨?_, ?_⟩
    · rw [sh' i hi, eW, eU]; exact shiftW r.sh a3
    · rw [eU]; omega
  · have z := r.two ((Nat.le_log2 (by omega)).mpr (by omega))
    left; rw [eL, eU]; omega

end ShrincsGolfCandidate.S2769.Machine.Sr

end E1SrTabs

section E1SrSum

/-!
# Tree search: the own cycles of all parts stay within `msCyc` (`SrSum.lean`)

`msSum k t`: every part of `ms_search` on table `k`, all in the worst case at once.
* entry with both clearing loops (`cIn`), lazy phase once (`126`) and 206 for each entry, second phase (`wAll 206`, which pays for the lazy entries too);
* twin check `twC` of all nodes with full lists, `ms_pick` (74 for each nonce node), and `frC t` for `m2_root` (one round of 43 for each usable entry of node 2), the moves at the root
  and the return.

`sum_ok`: `msSum k t + left k ≤ msCyc k` for the seven tables. `lazy_le`: the entries of the lazy phase alone also fit in `wAll 206`. `calls_ok`: the calls.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Wk

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769.Scheme

set_option maxRecDepth 8000

/-- `entryS`: 29 instructions, `ms_zstate` (3 for each of 12,288 words), `ms_ztab` (10 for each of 132,800 blocks). -/
abbrev cIn : Nat := 1377181

/-- The twin check does not depend on addresses. -/
def twN (k : Nat) : Nat := Top.twC (msT k 0 0 0 0 fun _ => (0, 0)) (2 * tip0 k - 2) 2
theorem twC_eq (k F tb hp : Nat) (x2 : Word) (inp : Nat → Node × Node) : Top.twC (msT k F tb hp x2 inp) (2 * tip0 k - 2) 2 = twN k := by
  have : ∀ N i, Top.twC (msT k F tb hp x2 inp) N i = Top.twC (msT k 0 0 0 0 fun _ => (0, 0)) N i := fun N => by
    induction N with
    | zero => exact fun _ => rfl
    | succ N ih => intro i; rw [Top.twC, Top.twC, ih]; rfl
  exact this _ _

def msSum (k : Nat) (t : Tr) : Nat := cIn + 126 + wAll 206 t + twN k + 74 * tip0 k + frC t

/-- The tree of table `k`. -/
def tabTr (k : Nat) : Tr := if k < 4 then htShape k else ftsShape k
/-- Room that is left. -/
def left : Nat → Nat | 0 => 4000000 | 1 => 4000000 | 2 => 4000000 | 3 => 3000000 | 4 => 4000000 | 5 => 4000000 | _ => 4000000

theorem sum_tab : ∀ k < 7, msSum k (tabTr k) + left k ≤ msCyc k := by decide +kernel

theorem case_tab {c : Ctx} {t : Tr} {H k w : Nat} (h : MsCase c t H k w) : k < 7 ∧ t = tabTr k := by
  cases h with
  | ht l _ _ hl _ => exact ⟨by omega, by rw [tabTr, if_pos hl]⟩
  | fts _ _ u h4 h6 _ => exact ⟨by omega, by rw [tabTr, if_neg (by omega)]⟩

/-- **All parts of one search, on its real table**, in the form of SrTop. `wAll_eq` splits `wAll`. -/
theorem sum_ok {c : Ctx} {t : Tr} {H k w : Nat} (h : MsCase c t H k w) (F tb hp : Nat) (x2 : Word) (inp : Nat → Node × Node) :
    1377181 + 126 + wAll 206 t + Top.twC (msT k F tb hp x2 inp) (2 * (msT k F tb hp x2 inp).tip0 - 2) 2 + 74 * (msT k F tb hp x2 inp).tip0 + frC t + left k ≤ msCyc k := by
  obtain ⟨hk, rfl⟩ := case_tab h
  have := sum_tab k hk
  rwa [msSum, ← twC_eq k F tb hp x2 inp] at this

/-- The lazy phase alone: its entries are paid by the second phase that does not run. -/
theorem lazy_le {T : Tab} {c : Ctx} {t : Tr} {st : PSt} {i k x : Nat} (f : Fits T c t i k x) (e : Even t st) : 206 * tot st ≤ wT 206 T t i := by
  obtain ⟨a1, a2, -⟩ := cr_le f e
  have := tot_hs e
  simp only [cr, wT, cEnt, cHlf] at a2 ⊢
  omega

/-- **Calls**: lazy phase, and lazy phase with second phase. -/
theorem calls_ok {T : Tab} {c : Ctx} {β n k x m1 m2 : Nat} {tl tr : Tr} {l r : PSt} (f : Fits T c (.join β n tl tr) 1 k x) (el : Even tl l) (er : Even tr r) :
    tot l + tot r ≤ (Tr.join β n tl tr).hard ∧ (m1 + tot l ≤ tl.hardAt → m2 + tot r ≤ tr.hardAt → tot l + tot r + (m1 + m2) ≤ (Tr.join β n tl tr).hard) := by
  obtain ⟨-, -, -, -, -, f6, f7⟩ := f
  have a := (cr_le f6 el).2.2
  have b := (cr_le f7 er).2.2
  simp only [Tr.hard]
  omega

end ShrincsGolfCandidate.S2769.Machine.Sr.Wk

end E1SrSum
