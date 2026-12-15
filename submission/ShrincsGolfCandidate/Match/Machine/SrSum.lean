import ShrincsGolfCandidate.Match.Machine.SrBatchNeed
import ShrincsGolfCandidate.Match.Machine.SrTopBlk
import ShrincsGolfCandidate.Match.Machine.SrChain
import ShrincsGolfCandidate.Match.Machine.IfaceSign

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
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.MemPreds

set_option maxRecDepth 8000

variable {image : Image} {b : Word} {T : Tab} {c : Ctx}

/-! ### Entries are only added -/

theorem tips_pre (k i : Nat) : ∀ m es, PathInv (fun y => es <+: y) (tipsP c k i m es)
  | 0, es => List.prefix_refl es
  | m + 1, es => PathInv.bind (Top.path_triv _) fun v _ => (tips_pre k i m (es ++ [v])).mono fun _ h => (List.prefix_append _ _).trans h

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
    · exact PathInv.bind (Top.path_triv _) fun v _ => (more_pre β n k i l r X Y f (es ++ [v]) s q).mono fun _ h => (List.prefix_append _ _).trans h

theorem use_pre (k i : Nat) (l r : PSt) (F : List PEnt) : ∀ ps es out, PathInv (fun y => es <+: y.1) (useP c k i l r F ps es out)
  | [], es, _ => List.prefix_refl es
  | p :: ps, es, out => by
    rw [useP]; split
    · exact use_pre k i l r F ps es _
    · exact PathInv.bind (Top.path_triv _) fun v _ => (use_pre k i l r F ps (es ++ [v]) _).mono fun _ h => (List.prefix_append _ _).trans h

theorem batch_pre : ∀ t k i st, PathInv (fun y : PSt × Nat × List Nat => st.es <+: y.1.es) (batchP c t k i st)
  | .tip _, k, i, .tip es => (tips_pre k i _ es).bind fun _ h => h
  | .join β n tl tr, k, i, .join es l r s q => by
    rw [batchP_join]
    refine (batch_pre tl _ _ l).bind fun L _ => (batch_pre tr _ _ r).bind fun R _ => PathInv.bind (P := fun y : List PEnt × Nat × List Nat => es <+: y.1) ?_ fun y (h : es <+: y.1) => (show es <+: y.1 from h)
    exact (more_pre β n k i _ _ _ _ _ es s q).bind fun F hF => (use_pre k i _ _ F _ F []).bind fun _ h => hF.trans h
  | .tip _, _, _, .join es _ _ _ _ => List.prefix_refl es
  | .join .., _, _, .tip es => List.prefix_refl es

theorem Amt.inv {α : Type} {s : MachineState} {i : OracleComp HashSpec α} {K : Nat} {Q : MachineState → α → Nat → Nat → Prop} {P : α → Prop} (h : Amt image s i K Q)
    (hP : PathInv P i) : Amt image s i K fun u a k m => Q u a k m ∧ P a :=
  (SimRun.inv h hP).conseq le_rfl fun _ _ _ ⟨⟨k, h0, h1, h2, h3⟩, hp⟩ _ => ⟨k, h0, h1, h2, h3, hp⟩

/-! ### Frames -/

theorem own_wrk (hT : TabOK T) (small : T.tip0 ≤ 512) {j a : Nat} (hj : j < 2 * T.tip0) (h : Own T j a) : ¬ (0x118000 ≤ a ∧ a < 0x190000 ∨ 0x58c000 ≤ a ∧ a < 0x5b8000) := by
  have h0 := hT.tip0.2
  rcases h with h | ⟨h, h1 | h1 | h1⟩
  · unfold Tab.sa at h; omega
  · have := hT.eb j h; omega
  · have := hT.lb j h; omega
  · have := hT.ub j h; omega

theorem chg_own (hT : TabOK T) (small : T.tip0 ≤ 512) {S : Nat → Prop} {s u : MachineState} (h : ChgB T S s u) {j : Nat} (h1 : 1 ≤ j) (h2 : j < 2 * T.tip0) (hS : ¬ S j) (a : Nat) (ha : Own T j a) :
    u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) :=
  h a (own_scrZ hT h2 ha).2 (own_scrZ hT h2 ha).1 (own_wrk hT small h2 ha) fun j' a1 a2 a3 a4 => hS (hT.sep j' j a a1 a2 h1 h2 a4 ha ▸ a3)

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
/-- **Own cycles of the second phase** in the subtree `t` at node `i`, parameterized by sort cost `sC`. -/
def wWOf (sC : Nat → Nat) (T : Tab) : Tr → Nat → Nat
  | .tip r, i => cEnt * r + wTipOf sC r + 3 * zW T i + 1
  | .join _ n l r, i => cEnt * (2 * n) + cHlf * (2 * l.cap) + wJoinOf sC n l.cap + 3 * zW T i + 15 + wWOf sC T l (2 * i) + wWOf sC T r (2 * i + 1)

/-- **Own cycles of the second phase** in the subtree `t` at node `i`. -/
def wW (T : Tab) : Tr → Nat → Nat
  | .tip r, i => cEnt * r + wTip r + 3 * zW T i + 1
  | .join _ n l r, i => cEnt * (2 * n) + cHlf * (2 * l.cap) + wJoin n l.cap + 3 * zW T i + 15 + wW T l (2 * i) + wW T r (2 * i + 1)

theorem wWOf_std (T : Tab) : ∀ (t : Tr) (i : Nat), wWOf sCStd T t i = wW T t i
  | .tip r, i => by simp only [wWOf, wW, wTipOf_std]
  | .join _ n l r, i => by simp only [wWOf, wW, wJoinOf_std, wWOf_std T l, wWOf_std T r]

theorem cr_le_of (sC : Nat → Nat) : ∀ {t : Tr} {st : PSt} {i k x : Nat}, Fits T c t i k x → Even t st → st.es.length ≤ t.cap ∧ cr st + 1 ≤ wWOf sC T t i ∧ tot st ≤ t.hardAt
  | .tip r, .tip es, i, k, x, _, e => by
    have e : es.length ≤ r := e
    refine ⟨e, ?_, e⟩
    simp only [cr, tot, hs, wWOf, cEnt, cHlf]; omega
  | .join _ n l r, .join es a b' s q, i, k, x, f, e => by
    obtain ⟨e1, e2, e3, e4, e5⟩ := e
    obtain ⟨-, -, -, -, f5, f6, f7⟩ := f
    obtain ⟨a1, a2, a3⟩ := cr_le_of sC f6 e4
    obtain ⟨b1, b2, b3⟩ := cr_le_of sC f7 e5
    refine ⟨e1, ?_, ?_⟩
    · simp only [cr, tot, hs, wWOf, cEnt, cHlf] at a2 b2 ⊢; omega
    · simp only [tot, Tr.hardAt]; omega
  | .tip _, .join .., _, _, _, _, e => e.elim
  | .join .., .tip _, _, _, _, _, e => e.elim

theorem cr_le {t : Tr} {st : PSt} {i k x : Nat} (f : Fits T c t i k x) (e : Even t st) : st.es.length ≤ t.cap ∧ cr st + 1 ≤ wW T t i ∧ tot st ≤ t.hardAt := by
  rw [← wWOf_std]; exact cr_le_of sCStd f e

/-! ### Down and up -/

theorem log2_kid {i e : Nat} (hi : 1 ≤ i) (he : e < 2) : (2 * i + e).log2 = i.log2 + 1 := by
  rw [Nat.log2_def, if_pos (by omega)]; congr 2; omega

theorem env_mem {s t : MachineState} (e : Env T s) {cl : List Reg} (hr : RegsPreserved cl s t) (hcl : ∀ r ∈ [Reg.x2, .x18, .x19, .x20, .x21, .x22, .x23], r ∉ cl) (hm : ∀ a, t.getMem a = s.getMem a) :
    Env T t := by
  have h : ∀ r ∈ [Reg.x2, .x18, .x19, .x20, .x21, .x22, .x23], t.getReg r = s.getReg r := fun r h => hr r (hcl r h)
  refine ⟨(h _ (by simp)).trans e.sp, (h _ (by simp)).trans e.s2, (h _ (by simp)).trans e.s3, (h _ (by simp)).trans e.s4, (h _ (by simp)).trans e.s5, (h _ (by simp)).trans e.s6,
    (h _ (by simp)).trans e.s7, fun d hd k hk => (hm _).trans (e.tab d hd k hk), fun few i h1 j h2 => ?_⟩
  have := e.inp few i h1 j h2
  unfold NodeAt at this ⊢
  simpa only [hm] using this

/-- Steps that only move between nodes. -/
structure Mv (image : Image) (b : Word) (T : Tab) (n p j : Nat) (s t : MachineState) : Prop where
  run : Steps image s n n t
  pc : t.pc = ad b p
  at_ : AtN T t j
  env : Env T t
  regs : RegsPreserved [.x5, .x8, .x9] s t
  mem : ∀ a, t.getMem a = s.getMem a

/-- Memory-predicated version of `Mv`. -/
structure MvM (M : MemPred) (image : Image) (b : Word) (T : Tab) (n p j : Nat) (s t : MachineState) : Prop where
  run : MSteps M image s n n t
  pc : t.pc = ad b p
  at_ : AtN T t j
  env : Env T t
  regs : RegsPreserved [.x5, .x8, .x9] s t
  mem : ∀ a, t.getMem a = s.getMem a

theorem MvM.toMv {M : MemPred} {n p j : Nat} {s t : MachineState} (h : MvM M image b T n p j s t) : Mv image b T n p j s t :=
  ⟨h.run.toSteps, h.pc, h.at_, h.env, h.regs, h.mem⟩

theorem mv_tipM {M : MemPred} (hc : Top.MainAt1 image b) (hT : TabOK T) {s : MachineState} {i : Nat} (e : Env T s) (hA : AtN T s i) (hi : T.tip0 ≤ i) (hi2 : i < 2 * T.tip0) (hpc : s.pc = ad b 118) : ∃ t, MvM M image b T 1 122 i s t := by
  have h0 := hT.tip0
  have hMem : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨t, h, m⟩ := Top.tDM (M := M) hc s hpc
  rw [hA.1, e.s4, tn (by omega), tn (by omega), if_neg (by omega)] at h
  exact ⟨t, h.run, h.pc, ⟨(h.keep .x8).trans hA.1, (h.keep .x9).trans hA.2⟩, env_mem e h.regs (by decide) m, h.regs.mono (by decide), m⟩

theorem mv_downM {M : MemPred} (hc : Top.MainAt1 image b) (hT : TabOK T) {s : MachineState} {i : Nat} (e : Env T s) (hA : AtN T s i) (h1 : 1 ≤ i) (hi : i < T.tip0) (hpc : s.pc = ad b 118) : ∃ t, MvM M image b T 4 118 (2 * i) s t := by
  have h0 := hT.tip0
  have hMem : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨t, h, m⟩ := Top.tDM (M := M) hc s hpc
  rw [hA.1, e.s4, tn (by omega), tn (by omega), if_pos (by omega)] at h
  obtain ⟨u, h', e8, e9, m'⟩ := Top.tD2M (M := M) hc t h.pc
  have hh := h.trans h' [.x8, .x9]
  have mm : ∀ a, u.getMem a = s.getMem a := fun a => (m' a).trans (m a)
  refine ⟨u, hh.run, hh.pc, ⟨?_, ?_⟩, env_mem e hh.regs (by decide) mm, hh.regs.mono (by decide), mm⟩
  · rw [e8, h.keep .x8, hA.1, bv_shl_ofNat_eq _ 1 (by omega) (by omega)]; congr 1; ring
  · rw [e9, h.keep .x9, hA.2, show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, ad8, Tab.row, Tab.row, show (2 * i).log2 = i.log2 + 1 from log2_kid (e := 0) h1 (by omega)]; congr 1

theorem mv_rightM {M : MemPred} (hc : Top.MainAt1 image b) (hT : TabOK T) {s : MachineState} {i : Nat} (e : Env T s) (hA : AtN T s (2 * i)) (h1 : 1 ≤ i) (hi : i < T.tip0) (hpc : s.pc = ad b 304) : ∃ t, MvM M image b T 3 118 (2 * i + 1) s t := by
  have h0 := hT.tip0
  obtain ⟨t, h, e8, m⟩ := Top.tMM (M := M) hc s hpc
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

theorem mv_upM {M : MemPred} (hc : Top.MainAt1 image b) (hT : TabOK T) {s : MachineState} {i : Nat} (e : Env T s) (hA : AtN T s (2 * i + 1)) (h1 : 2 ≤ i) (hi : i < T.tip0) (hpc : s.pc = ad b 304) : ∃ t, MvM M image b T 8 137 i s t := by
  have h0 := hT.tip0
  obtain ⟨t, h, e8, m⟩ := Top.tMM (M := M) hc s hpc
  have hz : ¬ s.getReg .x8 &&& 1#64 = 0#64 := by
    rw [hA.1]; intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt (by omega), show (1#64 : Word).toNat = 1 from rfl, Nat.and_one_is_mod, show (0#64 : Word).toNat = 0 from rfl] at this
    omega
  rw [if_neg hz] at h
  obtain ⟨u, h', f8, f9, m'⟩ := Top.tM2M (M := M) hc t h.pc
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

theorem mv_tip (hc : Top.MainAt image b) (hT : TabOK T) {s : MachineState} {i : Nat} (e : Env T s) (hA : AtN T s i) (hi : T.tip0 ≤ i) (hi2 : i < 2 * T.tip0) (hpc : s.pc = ad b 118) : ∃ t, Mv image b T 1 122 i s t := by
  obtain ⟨t, h⟩ := mv_tipM (M := M_any) hc.to1 hT e hA hi hi2 hpc; exact ⟨t, h.toMv⟩

theorem mv_down (hc : Top.MainAt image b) (hT : TabOK T) {s : MachineState} {i : Nat} (e : Env T s) (hA : AtN T s i) (h1 : 1 ≤ i) (hi : i < T.tip0) (hpc : s.pc = ad b 118) : ∃ t, Mv image b T 4 118 (2 * i) s t := by
  obtain ⟨t, h⟩ := mv_downM (M := M_any) hc.to1 hT e hA h1 hi hpc; exact ⟨t, h.toMv⟩

theorem mv_right (hc : Top.MainAt image b) (hT : TabOK T) {s : MachineState} {i : Nat} (e : Env T s) (hA : AtN T s (2 * i)) (h1 : 1 ≤ i) (hi : i < T.tip0) (hpc : s.pc = ad b 304) : ∃ t, Mv image b T 3 118 (2 * i + 1) s t := by
  obtain ⟨t, h⟩ := mv_rightM (M := M_any) hc.to1 hT e hA h1 hi hpc; exact ⟨t, h.toMv⟩

theorem mv_up (hc : Top.MainAt image b) (hT : TabOK T) {s : MachineState} {i : Nat} (e : Env T s) (hA : AtN T s (2 * i + 1)) (h1 : 2 ≤ i) (hi : i < T.tip0) (hpc : s.pc = ad b 304) : ∃ t, Mv image b T 8 137 i s t := by
  obtain ⟨t, h⟩ := mv_upM (M := M_any) hc.to1 hT e hA h1 hi hpc; exact ⟨t, h.toMv⟩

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
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.MemPreds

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

theorem MvM.postB {M : MemPred} {n p j i rd nF : Nat} {S R : Nat → Prop} {s t u : MachineState} {es : List PEnt} {us : List Nat} (h : MvM M image b T n p j s t) (hp : PostB T b i S t u rd es nF us)
    (hS : ∀ j, S j → R j) : PostB T b i R s u rd es nF us :=
  h.toMv.postB hp hS

theorem markZ_mem {s t : MachineState} (h : MarkZ s) (hm : ∀ a, t.getMem a = s.getMem a) : MarkZ t := fun i hi => (hm _).trans (h i hi)

abbrev JoinHT := JoinStmtHT
abbrev JoinHTI {M : MemPred} (I : SimImpl M) (image : Image) (b : Word) (dead : Prop := True) (sC : Nat → Nat := sCStd) := JoinStmtHTI I image b dead sC

/-- **The walk**, parameterized by `I : SimImpl M` and sort cost `sC`. -/
theorem walk_specI {M : MemPred} {I : SimImpl M} {dead : Prop} {sC : Nat → Nat} (hc : Top.MainAt1 image b) (plain : Signer.Plain c) (small : T.tip0 ≤ 512) (hT : TabOK T) (hM : TabM M T) (hdead : T.tip0 ≠ 412 → dead) (hL : Lim T) (h1 : TipStmtI I image b dead sC) (h2 : JoinHTI I image b dead sC) : ∀ (t : Tr) (i k x : Nat) (st : PSt) (s : MachineState),
    Env T s → T.Nd i → Fits T c t i k x → s.pc = ad b 118 → AtN T s i → MarkZ s → LazyAt T s t i st.es.length st → Even t st → Pd t st →
    AmtI I image s (batchP c t k x st) (wWOf sC T t i - cr st) fun u y _ m => Post T b t i s st u y m
  | .tip r, i, k, x, .tip es, s, hE, hi, hF, hpc, hA, hm, hz, he, _ => by
    obtain rfl : r = T.R := hF.2.2.1
    have he' : es.length ≤ T.R := he
    obtain ⟨t, mv⟩ := mv_tipM (M := M) hc hT hE hA hF.1 hF.2.1 hpc
    have key := h1 T c i k x es t plain small hT hM hdead hL mv.env hi hF mv.pc mv.at_ (markZ_mem hm mv.mem) (NodeL.frameZ hi (fun a _ => mv.mem _) hz.1) he'
    have e : wWOf sC T (.tip T.R) i - cr (.tip es) = 1 + (cEnt * (T.R - es.length) + wTipOf sC T.R + 3 * zW T i) := by
      simp only [wWOf, cr, tot, hs, cEnt, cHlf]; omega
    rw [e, batchP]
    refine AmtI.steps mv.run le_rfl le_rfl (key.bind le_rfl fun u es' κ m hκ ⟨q1, q2, q3⟩ => AmtI.pure ?_)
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
    obtain ⟨cl1, cl2, cl3⟩ := cr_le_of sC g6 e4
    obtain ⟨cr1, cr2, cr3⟩ := cr_le_of sC g7 e5
    -- left child
    obtain ⟨s1, v1⟩ := mv_downM (M := M) hc hT hE hA (by omega) g2 hpc
    have w1 := AmtI.inv (walk_specI hc plain small hT hM hdead hL h1 h2 tl (2 * i) (k - 1) (2 * x) l s1 v1.env il g6 v1.pc v1.at_ (markZ_mem hm v1.mem) (LazyAt.frameZ hT g6 (by omega) (fun _ _ _ a _ => v1.mem _) z6) e4 d2)
      (batch_pre tl (k - 1) (2 * x) l)
    set B := wWOf sC T (.join β (T.cap i) tl tr) i - cr (.join es l r a q) with hB
    have hB' : B + (cEnt * es.length + cHlf * a) + cr l + cr r = cEnt * (2 * T.cap i) + cHlf * (2 * tl.cap) + wJoinOf sC (T.cap i) tl.cap + 3 * zW T i + 15 + wWOf sC T tl (2 * i) + wWOf sC T tr (2 * i + 1) := by
      rw [hB]; simp only [wWOf, cr, tot, hs, cEnt, cHlf] at cl2 cr2 ⊢; omega
    simp only [cEnt, cHlf] at hB'
    rw [batchP_join, show B = 4 + (B - 4) by omega]
    refine AmtI.steps v1.run le_rfl le_rfl (w1.bind (by omega) fun u1 L κ1 m1 hκ1 ⟨p1, pre1⟩ => ?_)
    -- right child
    obtain ⟨s2, v2⟩ := mv_rightM (M := M) hc hT p1.node.env p1.node.at_ (by omega) g2 p1.node.pc
    have f1 : ∀ j, 1 ≤ j → j < 2 * T.tip0 → ¬ Sub (2 * i) j → ∀ a, Own T j a → s2.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun j j1 j2 j3 a ha =>
      (v2.mem _).trans ((chg_own hT small p1.node.chg j1 j2 j3 a ha).trans (v1.mem _))
    have w2 := AmtI.inv (walk_specI hc plain small hT hM hdead hL h1 h2 tr (2 * i + 1) (k - 1) (2 * x + 1) r s2 v2.env ir g7 v2.pc v2.at_ (markZ_mem p1.node.mark v2.mem)
      (LazyAt.frameZ hT g7 (by omega) (fun j hj j2 => f1 j (by have := Sub.geZ hj; omega) j2 fun h => Sub.neZ (by omega) h hj) z7) e5 d3) (batch_pre tr (k - 1) (2 * x + 1) r)
    rw [show B - 4 - κ1 = 3 + (B - 7 - κ1) by omega]
    refine AmtI.steps v2.run le_rfl le_rfl (w2.bind (by omega) fun u2 R κ2 m2 hκ2 ⟨p2, pre2⟩ => ?_)
    -- the node itself
    obtain ⟨s3, v3⟩ := mv_upM (M := M) hc hT p2.node.env p2.node.at_ i2 g2 p2.node.pc
    have f2 : ∀ j, 1 ≤ j → j < 2 * T.tip0 → ¬ Sub (2 * i + 1) j → ∀ a, Own T j a → s3.getMem (BitVec.ofNat 64 a) = u1.getMem (BitVec.ofNat 64 a) := fun j j1 j2 j3 a ha =>
      (v3.mem _).trans ((chg_own hT small p2.node.chg j1 j2 j3 a ha).trans (v2.mem _))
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
    have w3 := h2 T (fitsHT hT g6) hdead c i k x tl.cap L.1 R.1 L.2.1 R.2.1 L.2.2 R.2.2 es a q s3 plain small hT hM hL v3.env hi g2 hask v3.pc v3.at_ (markZ_mem p2.node.mark v3.mem) (NodeL.frameZ hi f3 z1)
      ((f3 _ (Or.inl ⟨by omega, by omega⟩)).trans z2) wt (d1.mono l1 r1) (by rw [← e2, min_eq_left l1]; exact nl) (by rw [← e3, min_eq_left r1]; exact nr) l2 (by omega) p1.le4 p1.le3 a64
    rw [g4] at w3
    simp only [cEnt, cHlf] at w3
    rw [show B - 7 - κ1 - κ2 = 8 + (B - 15 - κ1 - κ2) by omega]
    refine AmtI.steps v3.run le_rfl le_rfl (w3.bind (by omega) fun u y κ3 m3 hκ3 ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ => AmtI.pure ?_)
    have far : ∀ j, 2 * (2 * i) ≤ j → j < 2 * T.tip0 → ∀ a, Own T j a → u.getMem (BitVec.ofNat 64 a) = s3.getMem (BitVec.ofNat 64 a) := fun j j1 j2 => chg_own hT small q1.chg (by omega) j2 (by omega)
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

/-- **The walk.** -/
theorem walk_spec (hc : Top.MainAt image b) (plain : Signer.Plain c) (small : T.tip0 ≤ 512) (hT : TabOK T) (hL : Lim T) (h1 : TipStmt image b) (h2 : JoinHT image b) : ∀ (t : Tr) (i k x : Nat) (st : PSt) (s : MachineState),
    Env T s → T.Nd i → Fits T c t i k x → s.pc = ad b 118 → AtN T s i → MarkZ s → LazyAt T s t i st.es.length st → Even t st → Pd t st →
    Amt image s (batchP c t k x st) (wW T t i - cr st) fun u y _ m => Post T b t i s st u y m := fun t i k x st s hE hi hF hpc hA hm hz he hd => by
  rw [← wWOf_std]
  exact walk_specI (I := SimImpl.plain) (sC := sCStd) hc.to1 plain small hT (tabM_any T) (fun _ => trivial) hL h1.toI (fun T hf _ => (h2 T hf).toI) t i k x st s hE hi hF hpc hA hm hz he hd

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

/-- Own cycles of a subtree, parameterized by sort cost `sC`. -/
def wTOf (sC : Nat → Nat) (cL : Nat) (T : Tab) (t : Tr) (i : Nat) : Nat := wWOf sC T t i + (cL - cEnt) * t.cap

/-- Own cycles of a subtree, if the lazy phase pays `cL` for an entry. The half-steps that read the list of node `i` are not paid here. -/
def wT (cL : Nat) (T : Tab) (t : Tr) (i : Nat) : Nat := wW T t i + (cL - cEnt) * t.cap

theorem wTOf_std (cL : Nat) (T : Tab) (t : Tr) (i : Nat) : wTOf sCStd cL T t i = wT cL T t i := by
  unfold wTOf wT; rw [wWOf_std]

theorem batchHTI {M : MemPred} {I : SimImpl M} {dead : Prop} {sC : Nat → Nat} (hc : Top.MainAt1 image b) (h1 : TipStmtI I image b dead sC) (h2 : JoinHTI I image b dead sC) {cL : Nat} (hL : cL ≤ cEnt + cHlf) : BatchTopI I image b cL (wTOf sC cL) dead := by
  intro T c t i k x st s plain small hT hM hdead hl hE hi hF hpc hA hm hz he hd
  obtain ⟨a1, a2, -⟩ := cr_le_of sC hF he
  have key : cL * tot st ≤ cr st + (cL - cEnt) * t.cap := by
    have e := tot_hs he
    have x1 : (cL - cEnt) * st.es.length ≤ (cL - cEnt) * t.cap := Nat.mul_le_mul_left _ a1
    have x2 : cL * hs st ≤ (cEnt + cHlf) * hs st := Nat.mul_le_mul_right _ hL
    have x3 : cL * st.es.length ≤ (cEnt + (cL - cEnt)) * st.es.length := Nat.mul_le_mul_right _ (by omega)
    rw [cr, e, mul_add, mul_add]
    rw [add_mul] at x2 x3
    omega
  have w := walk_specI hc plain small hT hM hdead hl h1 h2 t i k x st s hE hi hF hpc hA hm hz he hd
  refine w.mono (by unfold wTOf; omega) fun u y κ m hκ p => ⟨p.node.env, p.node.regs, p.node.mem, p.node.chg, p.node.pc, p.node.at_, p.node.mark, p.ent.t, p.node.node.use, p.hard, ?_⟩
  unfold wTOf; omega

theorem batch_topI {M : MemPred} {I : SimImpl M} (hc : SrAt image b) (h1 : TipStmtI I image b) (h2 : JoinStmtI I image b) {cL : Nat} (hL : cL ≤ cEnt + cHlf) : BatchTopI I image b cL (wT cL) := by
  have h := batchHTI (sC := sCStd) (Or.inl (CodeAt.toCodeAt1 hc.search)) h1 (fun T _ _ => h2 T) hL
  have heq : wTOf sCStd cL = wT cL := by funext T t i; exact wTOf_std cL T t i
  rwa [heq] at h

theorem batchHT (hc : Top.MainAt image b) (h1 : TipStmt image b) (h2 : JoinHT image b) {cL : Nat} (hL : cL ≤ cEnt + cHlf) : BatchTop image b cL (wT cL) := by
  have h := batchHTI (I := SimImpl.plain) (sC := sCStd) hc.to1 h1.toI (fun T hf _ => (h2 T hf).toI) hL
  have heq : wTOf sCStd cL = wT cL := by funext T t i; exact wTOf_std cL T t i
  rw [heq] at h
  exact h.toBatchTop

theorem batch_top (hc : SrAt image b) (h1 : TipStmt image b) (h2 : JoinStmt image b) {cL : Nat} (hL : cL ≤ cEnt + cHlf) : BatchTop image b cL (wT cL) :=
  batchHT (Or.inl hc.search) h1 (fun T _ => h2 T) hL

/-! ### The sum over the tree -/

/-- `wWOf` from the shape alone; `z`: buckets that the top node clears. -/
def wSOf (sC : Nat → Nat) : Tr → Nat → Nat
  | .tip r, z => cEnt * r + wTipOf sC r + 3 * z + 1
  | .join b n l r, z => cEnt * (2 * n) + cHlf * (2 * l.cap) + wJoinOf sC n l.cap + 3 * z + 15 + wSOf sC l 1 + wSOf sC r (2 ^ b)

/-- `wW` from the shape alone; `z`: buckets that the top node clears. -/
def wS : Tr → Nat → Nat
  | .tip r, z => cEnt * r + wTip r + 3 * z + 1
  | .join b n l r, z => cEnt * (2 * n) + cHlf * (2 * l.cap) + wJoin n l.cap + 3 * z + 15 + wS l 1 + wS r (2 ^ b)

theorem wSOf_std : ∀ (t : Tr) (z : Nat), wSOf sCStd t z = wS t z
  | .tip r, z => by simp only [wSOf, wS, wTipOf_std]
  | .join b n l r, z => by simp only [wSOf, wS, wJoinOf_std, wSOf_std l, wSOf_std r]

theorem zW_kids (hT : TabOK T) {i b : Nat} (h1 : 1 ≤ i) (hi : i < T.tip0) (hb : T.bt (2 * i) = b) : zW T (2 * i) = 1 ∧ zW T (2 * i + 1) = 2 ^ b := by
  have e := (hT.bt (2 * i) ⟨by omega, by omega⟩).2.1
  rw [show (2 * i) ^^^ 1 = 2 * i + 1 by rw [Nat.xor_one_of_even (by simp)]] at e
  exact ⟨if_pos (by omega), by rw [zW, if_neg (by omega), e, hb]⟩

theorem wWOf_eq (sC : Nat → Nat) (hT : TabOK T) : ∀ {t : Tr} {i k x : Nat}, Fits T c t i k x → wWOf sC T t i = wSOf sC t (zW T i)
  | .tip _, _, _, _, _ => rfl
  | .join b n l r, i, k, x, f => by
    obtain ⟨f1, f2, -, f4, -, f6, f7⟩ := f
    obtain ⟨z1, z2⟩ := zW_kids hT f1 f2 f4
    rw [wWOf, wSOf, wWOf_eq sC hT f6, wWOf_eq sC hT f7, z1, z2]

theorem wW_eq (hT : TabOK T) {t : Tr} {i k x : Nat} (f : Fits T c t i k x) : wW T t i = wS t (zW T i) := by
  rw [← wWOf_std, ← wSOf_std]; exact wWOf_eq sCStd hT f

/-- Own cycles of the whole second phase below the root, parameterized by sort cost `sC`. -/
def wAllOf (sC : Nat → Nat) (cL : Nat) : Tr → Nat
  | .tip _ => 0
  | .join b _ l r => wSOf sC l 1 + (cL - cEnt) * l.cap + (wSOf sC r (2 ^ b) + (cL - cEnt) * r.cap)

/-- Own cycles of the whole second phase below the root, with the lazy phase at `cL` for an entry. -/
def wAll (cL : Nat) : Tr → Nat
  | .tip _ => 0
  | .join b _ l r => wS l 1 + (cL - cEnt) * l.cap + (wS r (2 ^ b) + (cL - cEnt) * r.cap)

theorem wAllOf_std (cL : Nat) : ∀ t : Tr, wAllOf sCStd cL t = wAll cL t
  | .tip _ => rfl
  | .join b _ l r => by simp only [wAllOf, wAll, wSOf_std]

theorem wAllOf_eq (sC : Nat → Nat) (hT : TabOK T) (cL : Nat) {b n k : Nat} {l r : Tr} (f : Fits T c (.join b n l r) 1 k 0) : wTOf sC cL T l 2 + wTOf sC cL T r 3 = wAllOf sC cL (.join b n l r) := by
  obtain ⟨f1, f2, -, f4, -, f6, f7⟩ := f
  obtain ⟨z1, z2⟩ := zW_kids hT f1 f2 f4
  have a := wWOf_eq sC hT f6
  have b := wWOf_eq sC hT f7
  rw [z1] at a
  rw [z2] at b
  rw [wTOf, wTOf, wAllOf, ← a, ← b]

theorem wAll_eq (hT : TabOK T) (cL : Nat) {b n k : Nat} {l r : Tr} (f : Fits T c (.join b n l r) 1 k 0) : wT cL T l 2 + wT cL T r 3 = wAll cL (.join b n l r) := by
  rw [← wTOf_std, ← wTOf_std, ← wAllOf_std]; exact wAllOf_eq sCStd hT cL f

end ShrincsGolfCandidate.S2769.Machine.Sr.Wk

end E1SrWalkTop

section E1SrTabs

/-! # Physical arrays of the seven real tables

Rows have a common entry stride but two HT rows change cap and mask
at the shallow boundary. Tree 3 also packs both bucket arrays there.
All endpoints are exclusive. -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

/-! ### Rows -/

/-- Word `j` of row `d` of table `k`. -/
def tN (k d j : Nat) : Nat := (msWords.getD (msOffset k + (8 * d + j)) 0).toNat
/-- End of the nodes of depth `d`. -/
def tH (k d : Nat) : Nat := min (2 ^ (d + 1)) (2 * tip0 k)
/-- Match bits. -/
def tB (k d : Nat) : Nat := (tN k d 3 + 1).log2
/-- First entry, lazy bucket and usable bucket of depth `d`. -/
def tE (k d : Nat) : Nat := tN k d 1 * 2 ^ d + tN k d 0
def tL (k d : Nat) : Nat := (2 ^ d * 2 ^ tN k d 5 + tN k d 4) % 2 ^ 64
def tU (k d : Nat) : Nat := (2 ^ d * 2 ^ tN k d 5 + tN k d 7) % 2 ^ 64

def extraRows (k : Nat) : Nat := msCount k / 8 - 2
def bucketEnd (k : Nat) := if k = 3 then srTabHi else RETRY_END
def shortPair (k i : Nat) : Bool :=
  decide (k = 1 ∧ 496 ≤ i ∧ i < 512 ∨ k = 3 ∧ 206 ≤ i ∧ i < 256)
def capAt (k d i : Nat) : Nat :=
  if shortPair k i then min (if k = 1 then 9 else 12) (tN k d 2) else tN k d 2
def bitsAt (k d i : Nat) : Nat :=
  if shortPair k i ∨ tip0 k ≤ i then 0 else tB k d
def bOff (k d i : Nat) : Nat :=
  if k = 3 ∧ d = 7 then (i - 128) * 128 - (i - 206) * 120
  else (i - 2 ^ d) * 2 ^ tN k d 5
def bWidth (k d i : Nat) : Nat :=
  if k = 3 ∧ d = 7 ∧ 206 ≤ i then 8 else 2 ^ tN k d 5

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
  u1 : tU k d + bOff k d (tH k d) ≤ bucketEnd k
  one : d = 1 → tU k d = tL k d
  two : 2 ≤ d → tL k d + bOff k d (tH k d) ≤ tU k d

theorem rowP_iff (k d : Nat) : RowP k d ↔ (tN k d 5 < 64 ∧ tN k d 3 = 2 ^ tB k d - 1 ∧ tB k d ≤ 20 ∧ 1 ≤ tN k d 2 ∧ tN k d 2 ≤ 11264 ∧ (2 ≤ d → 2 * tN k d 2 ≤ 6144) ∧
    (2 ^ d < tip0 k → 48 * tN k d 2 ≤ tN k d 1) ∧ 24 * tN k 0 1 ≤ tN k d 1 ∧ 8 * 2 ^ tB k d ≤ 2 ^ tN k d 5 ∧ tN k d 1 % 8 = 0 ∧ tE k d % 8 = 0 ∧ 2 ^ tN k d 5 % 8 = 0 ∧ tL k d % 8 = 0 ∧
    tU k d % 8 = 0 ∧ 0x190000 ≤ tE k d ∧ tE k d + (tH k d - 2 ^ d) * tN k d 1 ≤ srEntHi ∧ srTabLo ≤ tL k d ∧ tL k d ≤ tU k d ∧ tU k d + bOff k d (tH k d) ≤ bucketEnd k ∧
    (d = 1 → tU k d = tL k d) ∧ (2 ≤ d → tL k d + bOff k d (tH k d) ≤ tU k d)) :=
  ⟨fun ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5, b6, b7, b8, b9, c1, c2, c3⟩ => ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5, b6, b7, b8, b9, c1, c2, c3⟩,
    fun ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5, b6, b7, b8, b9, c1, c2, c3⟩ => ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5, b6, b7, b8, b9, c1, c2, c3⟩⟩
instance (k d : Nat) : Decidable (RowP k d) := decidable_of_iff _ (rowP_iff k d).symm

theorem rows_ok : ∀ k < 7, ∀ d < 11, 1 ≤ d → 2 ^ d < 2 * tip0 k → RowP k d := by decide +kernel
/-- Depth `d` lies before depth `d'`. -/
def RowQ (k d' d : Nat) : Prop := 2 ^ d' < 2 * tip0 k → d < d' → 1 ≤ d →
  tE k d + (tH k d - 2 ^ d) * tN k d 1 ≤ tE k d' ∧ tU k d + bOff k d (tH k d) ≤ tL k d'
instance (k d' d : Nat) : Decidable (RowQ k d' d) := by unfold RowQ; infer_instance
/-- The same for all pairs of depths of one table. -/
def RowsQ (k : Nat) : Prop := ∀ d' < 11, ∀ d < 11, RowQ k d' d
instance (k : Nat) : Decidable (RowsQ k) := by unfold RowsQ; infer_instance
theorem rows_apart : ∀ k < 7, RowsQ k := by decide +kernel
theorem heads_ok : ∀ k < 7, 2 ≤ tip0 k ∧ tip0 k ≤ 1024 ∧ tip0 k % 2 = 0 ∧ 1 ≤ tN k 0 1 ∧ tN k 0 1 < 2 ^ 9 ∧ (tN k 0 2 = 0 ∨ tN k 0 2 = 127) := by decide +kernel
/-- Nonce ranges of the hypertree tables fit the 7-bit `step` field. -/
theorem heads_ht : ∀ k < 4, tN k 0 1 < 2 ^ 7 := by decide +kernel
theorem counts_ok : ∀ k < 7, msCount k = 8 * (2 + extraRows k) ∧
    2 * tip0 k ≤ 2 ^ (2 + extraRows k) := by decide +kernel

/-! ### The table as a `Tab` -/

def msT (k F tb hp : Nat) (x2 : Word) (inp : Inputs) : Tab where
  tip0 := tip0 k
  extra := extraRows k
  R := tN k 0 1
  few := tN k 0 2 == 127
  w d j := msWords.getD (msOffset k + (8 * d + j)) 0
  eb i := tE k i.log2 + (i - 2 ^ i.log2) * tN k i.log2 1
  lb i := tL k i.log2 + bOff k i.log2 i
  ub i := tU k i.log2 + bOff k i.log2 i
  bt i := bitsAt k i.log2 i
  cap i := capAt k i.log2 i
  F := F
  tb := tb
  hp := hp
  x2 := x2
  inputs := inp

variable {k F tb hp : Nat} {x2 : Word} {inp : Inputs}

theorem wordN (k d j : Nat) : msWords.getD (msOffset k + (8 * d + j)) 0 = BitVec.ofNat 64 (tN k d j) := by unfold tN; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The head of the table, as the frame needs it. -/
theorem msT_head (hk : k < 7) : (msT k F tb hp x2 inp).w 0 0 = BitVec.ofNat 64 (tip0 k) ∧ (msT k F tb hp x2 inp).w 0 1 = BitVec.ofNat 64 (tN k 0 1) ∧
    (msT k F tb hp x2 inp).w 0 2 = if (msT k F tb hp x2 inp).few then 127#64 else 0#64 := by
  refine ⟨tip0_tab k hk, wordN k 0 1, (wordN k 0 2).trans ?_⟩
  obtain ⟨-, -, -, -, -, h | h⟩ := heads_ok k hk <;> simp [msT, h]

/-- The words in memory. -/
theorem msT_w (hk : k < 7) {s : MachineState} (h : MsTabAt s (BitVec.ofNat 64 tb) k) : ∀ d < 2 + extraRows k, ∀ j < 8, s.getMem (BitVec.ofNat 64 (tb + 64 * d + 8 * j)) = (msT k F tb hp x2 inp).w d j := fun d hd j hj => by
  have := h (8 * d + j) (by rw [(counts_ok k hk).1]; omega)
  rw [bv_ofNat_add, show tb + 8 * (8 * d + j) = tb + 64 * d + 8 * j by ring] at this
  exact this

/-- A node in its row. -/
theorem nodeRow (hk : k < 7) {i : Nat} (hi : 2 ≤ i ∧ i < 2 * tip0 k) : RowP k i.log2 ∧ 1 ≤ i.log2 ∧ i.log2 < 11 ∧ 2 ^ i.log2 ≤ i ∧ i < tH k i.log2 := by
  have h1 := Nat.log2_self_le (by omega : i ≠ 0)
  have h2 : i < 2 ^ (i.log2 + 1) := Nat.lt_log2_self
  have h3 := (heads_ok k hk).2.1
  have h4 : i.log2 < 11 := (Nat.log2_lt (by omega)).mpr (by omega)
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

theorem capAt_le (k d i : Nat) : capAt k d i ≤ tN k d 2 := by
  unfold capAt; split <;> omega

theorem bucket_slot {k d i j : Nat} (h : 2 ^ d ≤ i) (hij : i < j) :
    bOff k d i + bWidth k d i ≤ bOff k d j := by
  unfold bOff bWidth
  by_cases z : k = 3 ∧ d = 7
  · obtain ⟨rfl, rfl⟩ := z
    have e : 2 ^ tN 3 7 5 = 128 := by decide +kernel
    rw [e]; split_ifs <;> omega
  · rw [if_neg z, if_neg (fun x => z ⟨x.1, x.2.1⟩), if_neg z]
    exact slot (by omega)

/-- Numbers of one node. -/
theorem msT_room (hk : k < 7) {i : Nat} (hi : (msT k F tb hp x2 inp).Nd i) :
    (msT k F tb hp x2 inp).room i ≤ 22528 ∧ 1 ≤ (msT k F tb hp x2 inp).room i ∧ (4 ≤ i → (msT k F tb hp x2 inp).room i ≤ 6144) ∧ 24 * (msT k F tb hp x2 inp).room i ≤ tN k i.log2 1 := by
  obtain ⟨r, h1, h2, h3, h4⟩ := nodeRow hk hi
  have h := heads_ok k hk
  have c1 := r.cap1
  have c2 := r.cap2
  have c5 := r.roomT
  have e : (msT k F tb hp x2 inp).room i = if i < tip0 k then 2 * capAt k i.log2 i else tN k 0 1 := rfl
  rw [e]
  split
  · have c4 := r.room (by omega)
    have bound := capAt_le k i.log2 i
    have pos : 1 ≤ capAt k i.log2 i := by unfold capAt; split_ifs <;> omega
    exact ⟨by omega, by omega, fun g => by
      have := r.cap4 ((Nat.le_log2 (by omega)).mpr (by omega)); omega, by omega⟩
  · omega

theorem msT_bt (hk : k < 7) {i : Nat} (hi : (msT k F tb hp x2 inp).Nd i) :
    8 * 2 ^ (msT k F tb hp x2 inp).bt i ≤ bWidth k i.log2 i := by
  obtain ⟨r, _, _, _, h4⟩ := nodeRow hk hi
  change 8 * 2 ^ bitsAt k i.log2 i ≤ _
  unfold bitsAt bWidth
  have b1 := r.bk
  have := Nat.two_pow_pos (tB k i.log2)
  split
  · split <;> omega
  · rename_i hn
    split
    · obtain ⟨rfl, d, ge⟩ := ‹k = 3 ∧ _›
      unfold tH at h4
      rw [d] at h4
      exact False.elim (hn (Or.inl (by unfold shortPair; exact decide_eq_true (Or.inr ⟨rfl, ge, by omega⟩))))
    · exact b1

/-- **Limits of the work arrays.** -/
theorem msT_lim (hk : k < 7) : Lim (msT k F tb hp x2 inp) := ⟨fun i hi h4 => (msT_room hk hi).2.2.1 h4, fun i hi _ => (capAt_le k i.log2 i).trans (nodeRow hk hi).1.cap2⟩

/-- Where an address of a node is, with the row and the place in it. -/
theorem own_row (hk : k < 7) {i a : Nat} (hi : 1 ≤ i) (h : Own (msT k F tb hp x2 inp) i a) :
    (0x110000 + 32 * i ≤ a ∧ a < 0x110000 + 32 * i + 32) ∨ ((2 ≤ i ∧ i < 2 * tip0 k) ∧
      ((tE k i.log2 + (i - 2 ^ i.log2) * tN k i.log2 1 ≤ a ∧ a < tE k i.log2 + ((i - 2 ^ i.log2) * tN k i.log2 1 + tN k i.log2 1)) ∨
       (tL k i.log2 + bOff k i.log2 i ≤ a ∧ a < tL k i.log2 + (bOff k i.log2 i + bWidth k i.log2 i)) ∨
       (tU k i.log2 + bOff k i.log2 i ≤ a ∧ a < tU k i.log2 + (bOff k i.log2 i + bWidth k i.log2 i)))) := by
  rcases h with h | ⟨hN, h⟩
  · exact Or.inl h
  · have r := (msT_room hk hN).2.2.2
    have b := msT_bt hk hN
    have e1 : (msT k F tb hp x2 inp).eb i = tE k i.log2 + (i - 2 ^ i.log2) * tN k i.log2 1 := rfl
    have e2 : (msT k F tb hp x2 inp).lb i = tL k i.log2 + bOff k i.log2 i := rfl
    have e3 : (msT k F tb hp x2 inp).ub i = tU k i.log2 + bOff k i.log2 i := rfl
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
    have s2 := bucket_slot (k := k) a3 a4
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
  have s2 := bucket_slot (k := k) a3 a4
  have s3 := slot (w := tN k i.log2 1) (show j - 2 ^ i.log2 < tH k i.log2 - 2 ^ i.log2 by omega)
  have s4 := bucket_slot (k := k) b3 b4
  by_contra hne
  have d1 : i.log2 = 1 ∨ 2 ≤ i.log2 := by omega
  rcases Nat.lt_or_gt_of_ne hne with c | c
  · have k1 := slot (w := tN k i.log2 1) (show i - 2 ^ i.log2 < j - 2 ^ i.log2 by omega)
    have k2 := bucket_slot (k := k) a3 c
    rcases d1 with d1 | d1
    · have := one d1; omega
    · have := two d1; omega
  · have k1 := slot (w := tN k i.log2 1) (show j - 2 ^ i.log2 < i - 2 ^ i.log2 by omega)
    have k2 := bucket_slot (k := k) b3 c
    rcases d1 with d1 | d1
    · have := one d1; omega
    · have := two d1; omega

/-- Bytes subtracted from the ordinary bucket address. -/
def correction (k d i : Nat) : Nat :=
  if k = 3 ∧ d = 7 then (i - 206) * 120 else 0

theorem offset_eq {d i : Nat} (h : 2 ^ d ≤ i) :
    bOff k d i + correction k d i = (i - 2 ^ d) * 2 ^ tN k d 5 := by
  unfold bOff correction
  split
  · obtain ⟨rfl, rfl⟩ := ‹k = 3 ∧ d = 7›
    rw [show 2 ^ tN 3 7 5 = 128 by decide +kernel]; omega
  · omega

theorem bucket_addr {d i v : Nat} (r : RowP k d) (h : 2 ^ d ≤ i) :
    (BitVec.ofNat 64 i <<< tN k d 5) + BitVec.ofNat 64 v -
      BitVec.ofNat 64 (correction k d i) =
    BitVec.ofNat 64 ((2 ^ d * 2 ^ tN k d 5 + v) % 2 ^ 64 + bOff k d i) := by
  rw [shiftW r.sh h, ← offset_eq h, ← Nat.add_assoc, ← bv_ofNat_add, BitVec.add_sub_cancel]

theorem bucket_align {d i : Nat} (r : RowP k d) (h : 2 ^ d ≤ i) : bOff k d i % 8 = 0 := by
  have a : (i - 2 ^ d) * 2 ^ tN k d 5 % 8 = 0 := by rw [Nat.mul_mod, r.al3]; simp
  have b := offset_eq (k := k) h
  unfold correction at b; split at b <;> omega

/-- The mask and cap of the shallow leaf pairs override their deep row.
Every nonce entry, including F quarters, uses a zero-bit join. -/
def capWord (k i : Nat) (w : Word) : Word :=
  if shortPair k i then (if k = 1 then 9 else 12) else w
def maskWord (k i : Nat) (w : Word) : Word :=
  if shortPair k i ∨ tip0 k ≤ i then 0 else w

theorem cap_word {i : Nat} :
    capWord k i (BitVec.ofNat 64 (tN k i.log2 2)) = BitVec.ofNat 64 (capAt k i.log2 i) := by
  unfold capWord capAt
  split
  · rename_i h
    rcases of_decide_eq_true h with ⟨rfl, a, b⟩ | ⟨rfl, a, b⟩
    · have e : i.log2 = 8 := (Nat.log2_eq_iff (by omega)).2 ⟨by omega, by omega⟩
      rw [e]; decide +kernel
    · have e : i.log2 = 7 := (Nat.log2_eq_iff (by omega)).2 ⟨by omega, by omega⟩
      rw [e]; decide +kernel
  · rfl

theorem mask_word {d i : Nat} (r : RowP k d) :
    maskWord k i (BitVec.ofNat 64 (tN k d 3)) = BitVec.ofNat 64 (2 ^ bitsAt k d i - 1) := by
  unfold maskWord bitsAt
  split
  · rfl
  · rw [r.bits]

theorem bits_sib {i : Nat} (h : 2 ≤ i) (ev : tip0 k % 2 = 0) :
    bitsAt k (i ^^^ 1).log2 (i ^^^ 1) = bitsAt k i.log2 i := by
  have x : (i ^^^ 1) / 2 = i / 2 := by rw [Nat.xor_div_two]; simp
  have lg : (i ^^^ 1).log2 = i.log2 := by rw [log2_half (by omega : 2 ≤ i ^^^ 1), log2_half h, x]
  have sh : shortPair k (i ^^^ 1) = shortPair k i := by
    unfold shortPair
    apply decide_eq_decide.mpr
    omega
  unfold bitsAt
  simp only [lg, sh, show (tip0 k ≤ i ^^^ 1) = (tip0 k ≤ i) by apply propext; omega]

/-- Arithmetic required by the split-row machine. The two bucket formulas
use the same correction. The state and both scratch arrays are disjoint
when batch recovery is enabled. -/
structure LayoutOK (k : Nat) (T : Tab) : Prop where
  tip : T.tip0 = tip0 k ∧ 2 ≤ T.tip0 ∧ T.tip0 ≤ 1024
  rows : 8 * (2 + T.extra) = msCount k
  depth : ∀ i, T.Nd i → i.log2 < 2 + T.extra
  state : ∀ i, i < 2 * T.tip0 → Tab.sa i + 32 ≤ if k = 3 then 0x118000 else 0x120000
  eb : ∀ i, T.Nd i → T.w i.log2 1 * BitVec.ofNat 64 i + T.w i.log2 0 = BitVec.ofNat 64 (T.eb i) ∧
    T.eb i % 8 = 0 ∧ 0x190000 ≤ T.eb i ∧ T.eb i + 24 * T.room i ≤ srEntHi
  cap : ∀ i, T.Nd i → capWord k i (T.w i.log2 2) = BitVec.ofNat 64 (T.cap i) ∧
    1 ≤ T.room i ∧ T.room i < 2 ^ 16
  bt : ∀ i, T.Nd i → T.bt i ≤ 20 ∧ T.bt (i ^^^ 1) = T.bt i ∧
    maskWord k i (T.w i.log2 3) = BitVec.ofNat 64 (2 ^ T.bt i - 1)
  sh : ∀ i, T.Nd i → (T.w i.log2 5).toNat < 64
  lb : ∀ i, T.Nd i → (BitVec.ofNat 64 i <<< (T.w i.log2 5).toNat) + T.w i.log2 4 -
      BitVec.ofNat 64 (correction k i.log2 i) = BitVec.ofNat 64 (T.lb i) ∧
    T.lb i % 8 = 0 ∧ srTabLo ≤ T.lb i ∧ T.lb i + 8 * 2 ^ T.bt i ≤ bucketEnd k
  ub : ∀ i, T.Nd i → (BitVec.ofNat 64 i <<< (T.w i.log2 5).toNat) + T.w i.log2 7 -
      BitVec.ofNat 64 (correction k i.log2 i) = BitVec.ofNat 64 (T.ub i) ∧
    T.ub i % 8 = 0 ∧ srTabLo ≤ T.ub i ∧ T.ub i + 8 * 2 ^ T.bt i ≤ bucketEnd k
  sep : ∀ i j a, 1 ≤ i → i < 2 * T.tip0 → 1 ≤ j → j < 2 * T.tip0 → Own T i a → Own T j a → i = j
  lu : ∀ i, T.Nd i → 4 ≤ i → T.lb i + 8 * 2 ^ T.bt i ≤ T.ub i

theorem msT_layout (hk : k < 7) : LayoutOK k (msT k F tb hp x2 inp) := by
  obtain ⟨t1, t2, ev, -⟩ := heads_ok k hk
  have eE : ∀ i, (msT k F tb hp x2 inp).eb i = tE k i.log2 + (i - 2 ^ i.log2) * tN k i.log2 1 := fun _ => rfl
  have eL : ∀ i, (msT k F tb hp x2 inp).lb i = tL k i.log2 + bOff k i.log2 i := fun _ => rfl
  have eU : ∀ i, (msT k F tb hp x2 inp).ub i = tU k i.log2 + bOff k i.log2 i := fun _ => rfl
  have eW : ∀ d j, (msT k F tb hp x2 inp).w d j = BitVec.ofNat 64 (tN k d j) := wordN k
  have sh' : ∀ i : Nat, ((msT k F tb hp x2 inp).w i.log2 5).toNat = tN k i.log2 5 := fun _ => rfl
  refine ⟨⟨rfl, t1, t2⟩, (counts_ok k hk).1.symm, fun i hi => ?_, fun i hi => ?_,
    fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_,
    fun _ _ _ a b c d => msT_sep hk a b c d, fun i hi h4 => ?_⟩
  · exact (Nat.log2_lt (by have := hi.1; omega)).mpr (lt_of_lt_of_le hi.2 (counts_ok k hk).2)
  · change i < 2 * tip0 k at hi
    unfold Tab.sa
    split
    · subst k; rw [show tip0 3 = 412 from rfl] at hi; omega
    · omega
  all_goals obtain ⟨r, a1, a2, a3, a4⟩ := nodeRow hk hi
  all_goals have s1 := slot (w := tN k i.log2 1) (show i - 2 ^ i.log2 < tH k i.log2 - 2 ^ i.log2 by omega)
  all_goals have s2 := bucket_slot (k := k) a3 a4
  all_goals have hr := msT_room hk hi
  all_goals have hb := msT_bt hk hi
  · have m1 : (i - 2 ^ i.log2) * tN k i.log2 1 % 8 = 0 := by rw [Nat.mul_mod, r.al1]; simp
    have := r.al2; have := r.e0; have := r.e1
    refine ⟨?_, ?_⟩
    · rw [eW, eW, eE, ← BitVec.ofNat_mul, bv_ofNat_add]
      exact congrArg _ (linW a3)
    · rw [eE]; omega
  · rw [eW]
    exact ⟨cap_word, hr.2.1, by omega⟩
  · rw [eW]
    refine ⟨?_, bits_sib hi.1 ev, mask_word r⟩
    change bitsAt k i.log2 i ≤ 20
    unfold bitsAt; split <;> first | exact r.b20 | decide
  · rw [sh']; exact r.sh
  · have := bucket_align r a3
    have := r.al4; have := r.l0; have := r.lu; have := r.u1
    rw [sh', eW, eL]
    exact ⟨bucket_addr r a3, by omega⟩
  · have := bucket_align r a3
    have := r.al5; have := r.l0; have := r.lu; have := r.u1
    rw [sh', eW, eU]
    exact ⟨bucket_addr r a3, by omega⟩
  · have := r.two ((Nat.le_log2 (by omega)).mpr (by omega))
    rw [eL, eU]; omega

end ShrincsGolfCandidate.S2769.Machine.Sr

end E1SrTabs

section E1SrSum

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Wk

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769.Scheme

set_option maxRecDepth 8000

/-- `entryS`: 34 instructions, `ms_zstate` (3 for each of 16,384 words), `ms_ztab` (10 for each of 132,800 blocks). -/
abbrev cIn : Nat := 1377186

/-- The twin check does not depend on addresses. -/
def twN (k : Nat) : Nat := Top.twC (msT k 0 0 0 0 {}) (2 * tip0 k - 2) 2
theorem twC_eq (k F tb hp : Nat) (x2 : Word) (inp : Inputs) : Top.twC (msT k F tb hp x2 inp) (2 * tip0 k - 2) 2 = twN k := by
  have : ∀ N i, Top.twC (msT k F tb hp x2 inp) N i = Top.twC (msT k 0 0 0 0 {}) N i := fun N => by
    induction N with
    | zero => exact fun _ => rfl
    | succ N ih => intro i; rw [Top.twC, Top.twC, ih]; rfl
  exact this _ _

/-- The tree of table `k`. -/
def tabTr (k : Nat) : Tr := if k < 4 then htShape k else ftsShape k

/-- Lazy-only retries reserve the offer cost separately at the caller. -/
def lazyBase (k : Nat) : Tr → Nat
  | .tip _ => 0
  | .join _ _ l r => 206 * (Z.most l + Z.most r) + 85 * (l.cap + r.cap + 1) +
      13900 * (ShrincsGolfCandidate.S2795.SKIP_K + 1) + (twN k + 74 * tip0 k + 58 * l.cap + 400)

/-- Only the terminal HT layer uses batch recovery. -/
def msSum (k : Nat) (t : Tr) : Nat :=
  if k = 3 then cIn + 140 + wAll 206 t + twN k + 74 * tip0 k + frC t
  else cIn + lazyBase k t + 15

private theorem sum0 : msSum 0 (tabTr 0) + 2000000 ≤ msCyc 0 := by decide +kernel
private theorem sum1 : msSum 1 (tabTr 1) + 2000000 ≤ msCyc 1 := by decide +kernel
private theorem sum2 : msSum 2 (tabTr 2) + 2000000 ≤ msCyc 2 := by decide +kernel
private theorem sum3 : msSum 3 (tabTr 3) + 2000000 ≤ msCyc 3 := by decide +kernel
private theorem sum4 : msSum 4 (tabTr 4) + 2000000 ≤ msCyc 4 := by decide +kernel
private theorem sum5 : msSum 5 (tabTr 5) + 2000000 ≤ msCyc 5 := by decide +kernel
private theorem sum6 : msSum 6 (tabTr 6) + 2000000 ≤ msCyc 6 := by decide +kernel

theorem sum_tab {k : Nat} (hk : k < 7) : msSum k (tabTr k) + 2000000 ≤ msCyc k := by
  interval_cases k
  · exact sum0
  · exact sum1
  · exact sum2
  · exact sum3
  · exact sum4
  · exact sum5
  · exact sum6

theorem case_tab {c : Ctx} {t : Tr} {H k w : Nat} (h : MsCase c t H k w) : k < 7 ∧ t = tabTr k := by
  cases h with
  | ht l _ _ hl _ => exact ⟨by omega, by rw [tabTr, if_pos hl]⟩
  | fts _ _ _ u h4 h6 _ => exact ⟨by omega, by rw [tabTr, if_neg (by omega)]⟩


theorem sum3_ok {c : Ctx} {t : Tr} {H w : Nat} (h : MsCase c t H 3 w)
    (F tb hp : Nat) (x2 : Word) (inp : Inputs) :
    cIn + 140 + wAll 206 t + Top.twC (msT 3 F tb hp x2 inp) (2 * tip0 3 - 2) 2 +
      74 * tip0 3 + frC t + 2000000 ≤ msCyc 3 := by
  rw [twC_eq, (case_tab h).2]
  exact sum3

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

section E1SrHeaders

/-! ### Tree shapes, headers and the split dispatch -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.TopE

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Machine.Sr.Wk ShrincsGolfCandidate.S2769.Machine.Sr.Top
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

/-- Check the table at heap node h. The root cap counts candidate offers. -/
def Chk (q : Nat) : Tr → Nat → Nat → Bool
  | .tip r, _, h => Nat.ble (tip0 q) h && Nat.blt h (2 * tip0 q) && Nat.beq r (tN q 0 1)
  | .join b n l r, d, h => Nat.blt h (tip0 q) &&
      Nat.beq n (if h = 1 then mTop (min q 4) else capAt q d h) &&
      Nat.beq (bitsAt q (d + 1) (2 * h)) b && Nat.beq l.cap r.cap &&
      Chk q l (d + 1) (2 * h) && Chk q r (d + 1) (2 * h + 1)

private theorem chk0 : Chk 0 (tabTr 0) 0 1 = true := by decide +kernel
private theorem chk1 : Chk 1 (tabTr 1) 0 1 = true := by decide +kernel
private theorem chk2 : Chk 2 (tabTr 2) 0 1 = true := by decide +kernel
private theorem chk3 : Chk 3 (tabTr 3) 0 1 = true := by decide +kernel
private theorem chk4 : Chk 4 (tabTr 4) 0 1 = true := by decide +kernel
private theorem chk5 : Chk 5 (tabTr 5) 0 1 = true := by decide +kernel
private theorem chk6 : Chk 6 (tabTr 6) 0 1 = true := by decide +kernel

theorem chk_tab (k : Nat) (hk : k < 7) : Chk k (tabTr k) 0 1 = true := by
  interval_cases k
  exacts [chk0, chk1, chk2, chk3, chk4, chk5, chk6]

theorem lg {d i : Nat} (h : i < 2 ^ d) : (2 ^ d + i).log2 = d := (Nat.log2_eq_iff (by have := Nat.two_pow_pos d; omega)).2 ⟨by omega, by rw [pow_succ]; omega⟩

theorem sits_of {k F tb hp : Nat} {w : Word} {inp : Inputs} :
    ∀ (t : Tr) (d i : Nat), i < 2 ^ d → Chk k t d (2 ^ d + i) = true →
      Sits (msT k F tb hp w inp) t (2 ^ d + i)
  | .tip r, d, i, _, h => by
    simp only [Chk, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  | .join b n l r, d, i, hi, h => by
    simp only [Chk, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
    obtain ⟨⟨⟨⟨⟨h2, h3⟩, h4⟩, h5⟩, hl⟩, hr⟩ := h
    have two : 2 ^ (d + 1) + 2 * i = 2 * (2 ^ d + i) := by rw [pow_succ]; ring
    have two' : 2 ^ (d + 1) + (2 * i + 1) = 2 * (2 ^ d + i) + 1 := by rw [pow_succ]; ring
    have l1 : 2 * i < 2 ^ (d + 1) := by rw [pow_succ]; omega
    have l2 : 2 * i + 1 < 2 ^ (d + 1) := by rw [pow_succ]; omega
    refine ⟨by have := Nat.two_pow_pos d; omega, h2, fun ne => ?_, ?_, h5, ?_, ?_⟩
    · change n = capAt k (2 ^ d + i).log2 _
      rw [lg hi]; rwa [if_neg ne] at h3
    · change bitsAt k (2 * (2 ^ d + i)).log2 _ = b
      rw [← two, lg l1, two]; exact h4
    · rw [← two]; exact sits_of l _ _ l1 (by rw [two]; exact hl)
    · rw [← two']; exact sits_of r _ _ l2 (by rw [two']; exact hr)

theorem sits_tab {k F tb hp : Nat} {w : Word} {inp : Inputs} (hk : k < 7) :
    Sits (msT k F tb hp w inp) (tabTr k) 1 :=
  sits_of _ 0 0 (by decide) (chk_tab k hk)

/-- HT heap indices [tip0, 2^height) are shallow and follow all deep
leaves in staging order. -/
def physical (k j : Nat) : Nat :=
  if j < 2 ^ htHeight k then htDeep k + (j - tip0 k) else j - 2 ^ htHeight k

set_option synthInstance.maxSize 4096 in
theorem ht_rows : ∀ k < 4, tip0 k = htN k ∧ htN k ≤ 1024 ∧
    ∀ d < 11, 2 ^ d < 2 * tip0 k →
      (2 ^ d < tip0 k → 2 ≤ htHeight k - d ∨
        (htHeight k - d = 1 ∧ 2 * (tip0 k - 2 ^ d) ≤ htDeep k)) ∧
      (tip0 k < 2 * 2 ^ d →
        (htHeight k - d = 0 ∧ d = htHeight k ∧ 2 * tip0 k = 2 ^ d + htDeep k ∧ htDeep k ≤ tip0 k) ∨
        (htHeight k - d = 1 ∧ 2 ^ htHeight k = 2 * 2 ^ d ∧
          tip0 k = 2 ^ d + htDeep k / 2 ∧ htDeep k % 2 = 0)) := by decide +kernel

theorem depth_lt {k d : Nat} (hk : k < 4) (h : 2 ^ d < 2 * tip0 k) : d < 11 := by
  obtain ⟨e, b, -⟩ := ht_rows k hk
  exact (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).1 (by omega)

theorem leaf_route {k d i : Nat} (hk : k < 4) (hi : i < 2 ^ d)
    (lo : tip0 k ≤ 2 ^ d + i) (up : 2 ^ d + i < 2 * tip0 k) :
    ((htHeight k - d = 0 ∨ htHeight k - d = 1 ∧ htDeep k ≤ 2 * i) ∧
      leafAtIdx k (htHeight k - d) i = physical k (2 ^ d + i) ∧
      physical k (2 ^ d + i) < htN k) := by
  obtain ⟨e, -, rows⟩ := ht_rows k hk
  have b : 2 ^ d < 2 * tip0 k := by omega
  have a := (rows d (depth_lt hk b) b).2 (by omega)
  unfold physical leafAtIdx
  rcases a with ⟨u, rfl, v, _⟩ | ⟨u, v, w, _⟩ <;> split_ifs <;> omega
theorem hdr_ht : ∀ k < 4, tN k 0 2 = 0 ∧ ∀ d < 11, 2 ^ d < tip0 k → 2 ≤ 2 ^ d → (tN k d 6 + 2 ^ d * 2 ^ 16) % 2 ^ 64 = 2 * 2 ^ 8 + k * 2 ^ 12 + (htHeight k - d - 1) * 2 ^ 28 ∧ htHeight k - d - 1 < 32 := by decide +kernel
theorem shlN (i k : Nat) : (BitVec.ofNat 64 i <<< k : Word) = BitVec.ofNat 64 (2 ^ k * i) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod, Nat.mul_comm]

theorem pack_eq {kind l i h2 n : Nat} (hk : kind < 16) (hl : l < 16) (hi : i < 4096) (hh : h2 < 32) (hn : n < 128) :
    packHdr0 0 kind l i h2 n 0 = BitVec.ofNat 64 (kind * 2 ^ 8 + l * 2 ^ 12 + h2 * 2 ^ 28 + (n * 2 ^ 33 + i * 2 ^ 16)) := by
  unfold packHdr0
  rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hh, Nat.mod_eq_of_lt hn, Nat.zero_mod, Nat.zero_mod]
  congr 1; ring

theorem hdr_eq {A P i n kind l h2 : Nat} (hA : (A + P * 2 ^ 16) % 2 ^ 64 = kind * 2 ^ 8 + l * 2 ^ 12 + h2 * 2 ^ 28) (hk : kind < 16) (hl : l < 16) (hh : h2 < 32) (hP : P ≤ 1024) (hi : i < P) (hn : n < 128) :
    (BitVec.ofNat 64 A + BitVec.ofNat 64 n <<< 33 + BitVec.ofNat 64 (P + i) <<< 16 : Word) = packHdr0 0 kind l i h2 n 0 := by
  rw [pack_eq hk hl (by omega) hh hn, ← hA, shlN, shlN, ad8, ad8, show A + 2 ^ 33 * n + 2 ^ 16 * (P + i) = (A + P * 2 ^ 16) + (n * 2 ^ 33 + i * 2 ^ 16) by ring]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_add_mod]


/-- Internal nodes retain the table bias even on the shallow path. -/
theorem join_ht {k d i : Nat} (hk : k < 4) (hd : d ≠ 0) (hi : i < 2 ^ d)
    (hj : 2 ^ d + i < tip0 k) (tree : Nat) (nds : List (List Node))
    (F tb hp : Nat) (inp : Inputs) :
    IsAsk ((htCtx k tree nds).ask (htHeight k - d) i 0)
      ((msT k F tb hp (BitVec.ofNat 64 tree) inp).hdJ (2 ^ d + i)) (BitVec.ofNat 64 tree) := by
  obtain ⟨e, b, rows⟩ := ht_rows k hk
  have dt := depth_lt (d := d) hk (by omega)
  have nz : 2 ≤ 2 ^ d := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨a, a'⟩ := (hdr_ht k hk).2 d dt (by omega) nz
  have c := (rows d dt (by omega)).1 (by omega)
  have q := hdr_eq (n := 0) a (by decide) (by omega) a' (by omega) hi (by decide)
  rw [show (BitVec.ofNat 64 0 <<< 33 : Word) = 0#64 by decide, BitVec.add_zero, BitVec.add_comm] at q
  change IsAsk _ (BitVec.ofNat 64 (2 ^ d + i) <<< 16 +
    msWords.getD (msOffset k + (8 * (2 ^ d + i).log2 + 6)) 0) _
  rw [lg hi, wordN]
  refine ⟨KIND_H_HT, k, tree, i, htHeight k - d - 1, 0, q, rfl, fun x y => ?_⟩
  simp only [htCtx, if_neg (by omega : ¬ (htHeight k - d = 0 ∨ htHeight k - d = 1 ∧ htDeep k ≤ 2 * i))]
  rfl

theorem leaf_hdr {k lf n : Nat} (hk : k < 4) (hl : lf < 4096) (hn : n < 128) :
    packHdr0 0 KIND_WOTS_LEAF k lf 0 n 0 =
      BitVec.ofNat 64 (256 + k * 4096 + (n * 2 ^ 33 + lf * 2 ^ 16)) := by
  rw [pack_eq (by decide) (by omega) hl (by decide) hn, Nat.zero_mul, Nat.add_zero]
  rfl

/-- The nonce is in the step field of the single three-end call. -/
theorem tip_ht {k d i n : Nat} (hk : k < 4) (hi : i < 2 ^ d)
    (lo : tip0 k ≤ 2 ^ d + i) (up : 2 ^ d + i < 2 * tip0 k) (hn : n < 128)
    (tree : Nat) (nds : List (List Node)) :
    let lf := physical k (2 ^ d + i)
    lf < htN k ∧
    packHdr0 0 KIND_WOTS_LEAF k lf 0 n 0 =
      BitVec.ofNat 64 (256 + k * 4096 + (n * 2 ^ 33 + lf * 2 ^ 16)) ∧
    ∀ x y, (htCtx k tree nds).ask (htHeight k - d) i n x y =
      Fold.wireFoldLeaf k tree lf n (nds.getD lf []) := by
  obtain ⟨c, a, b⟩ := leaf_route hk hi lo up
  have := (ht_rows k hk).2.1
  refine ⟨b, leaf_hdr hk (by omega) hn, fun x y => ?_⟩
  simp only [htCtx, if_pos c, a]

theorem staged_ht {s : MachineState} {k d i : Nat} {nds : List (List Node)}
    (hk : k < 4) (hi : i < 2 ^ d) (lo : tip0 k ≤ 2 ^ d + i) (up : 2 ^ d + i < 2 * tip0 k)
    (ends : EndsAt s k nds) :
    let lf := physical k (2 ^ d + i)
    (nds.getD lf []).length = 3 ∧ ∀ j < 3,
      NodeAt s (BitVec.ofNat 64 (0x70000 + 96 * lf + 32 * j)) ((nds.getD lf []).getD j 0) := by
  have b := (leaf_route hk hi lo up).2.2
  exact ⟨ends.size _ b, ends.mem _ b⟩

/-! ### F headers -/

theorem hdr_fts : ∀ u < 7, 4 ≤ u → tN u 0 2 = 127 ∧ tip0 u = 2 ^ (u + 2) ∧
    (∀ j < 3, tN u (u + j) 6 = 5 * 2 ^ 8 + j * 2 ^ 28) ∧
    ∀ d < u, 2 ≤ 2 ^ d →
      (tN u d 6 + 2 ^ d * 2 ^ 16) % 2 ^ 64 = 6 * 2 ^ 8 + (u - d - 1) * 2 ^ 28 := by
  decide +kernel

theorem owner_word {pos own : Nat} (hp : pos < 2 ^ 40) (ho : own < 2 ^ 16) :
    BitVec.ofNat 64 pos ||| (BitVec.ofNat 64 own <<< 48) = BitVec.ofNat 64 (bgsWord1 pos 0 own) := by
  apply BitVec.eq_of_toNat_eq
  have e : (BitVec.ofNat 64 own <<< 48 : Word).toNat = 2 ^ 48 * own := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  rw [BitVec.toNat_or, e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pos < 2 ^ 64),
    Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt (by omega : pos < 2 ^ 48), BitVec.toNat_ofNat]
  unfold bgsWord1; omega

def ownerHdr (u j x n : Nat) : Word :=
  BitVec.ofNat 64 (tN u (u + j) 6) + (BitVec.ofNat 64 n <<< 33) + (BitVec.ofNat 64 x <<< 16)

theorem owner_hdr {u j x n : Nat} (hu : 4 ≤ u) (hu' : u < 7) (hj : j < 3)
    (hx : x < 4096) (hn : n < 128) :
    ownerHdr u j x n = packHdr0 0 KIND_BGS_NODE 0 x j n 0 := by
  rw [ownerHdr, (hdr_fts u hu' hu).2.2.1 j hj, pack_eq (by decide) (by decide) hx (by omega) hn,
    shlN, shlN, ad8, ad8]
  unfold KIND_BGS_NODE
  apply congrArg (BitVec.ofNat 64)
  ring

/-- A root and its two child levels use the owner in word one, and only
the local index in the header. Each quarter has its own nonce. -/
theorem owner_asks {u pos i n : Nat} (hu : 4 ≤ u) (hu' : u < 7) (hp : pos < 2 ^ 40)
    (hi : i < 2 ^ u) (hn : n < 128) (tops : List (Node × Node)) (ds : List Nat) :
    let c := ftsCtx pos tops ds
    let w := BitVec.ofNat 64 pos ||| (BitVec.ofNat 64 i <<< 48)
    IsAsk (c.ask 2 i 0) (ownerHdr u 0 0 0) w ∧
    (∀ x < 2, IsAsk (c.ask 1 (2 * i + x) 0) (ownerHdr u 1 x 0) w) ∧
    (∀ x < 4, IsAsk (c.ask 0 (4 * i + x) n) (ownerHdr u 2 x n) w) := by
  have h16 : i < 2 ^ 16 := lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) (by omega))
  have o := owner_word hp h16
  refine ⟨⟨KIND_BGS_NODE, 0, bgsWord1 pos 0 i, 0, 0, 0,
    owner_hdr hu hu' (by decide) (by decide) (by decide), o, fun _ _ => rfl⟩,
    fun x hx => ⟨KIND_BGS_NODE, 0, bgsWord1 pos 0 i, x, 1, 0,
      owner_hdr hu hu' (by decide) (by omega) (by decide), o, fun a b => ?_⟩,
    fun x hx => ⟨KIND_BGS_NODE, 0, bgsWord1 pos 0 i, x, 2, n,
      owner_hdr hu hu' (by decide) (by omega) hn, o, fun a b => ?_⟩⟩
  · simp only [ftsCtx, show (2*i+x)/2 = i by omega, show (2*i+x)%2 = x by omega]
    rfl
  · simp only [ftsCtx, show (4*i+x)/4 = i by omega, show (4*i+x)%4 = x by omega]
    rfl

theorem merkle_ask {u d pos i : Nat} (hu : 4 ≤ u) (hu' : u < 7) (hp : pos < 2 ^ 40)
    (hd : 1 ≤ d) (du : d < u) (hi : i < 2 ^ d) (tops : List (Node × Node)) (ds : List Nat) :
    IsAsk ((ftsCtx pos tops ds).ask (u + 2 - d) i 0)
      (BitVec.ofNat 64 (2 ^ d + i) <<< 16 + BitVec.ofNat 64 (tN u d 6)) (BitVec.ofNat 64 pos) := by
  have nz : 2 ≤ 2 ^ d := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hd)
  have bd : 2 ^ d ≤ 1024 := Nat.pow_le_pow_right (by decide) (by omega : d ≤ 10)
  have a := (hdr_fts u hu' hu).2.2.2 d du nz
  have q := hdr_eq (n := 0) (kind := 6) (l := 0) (h2 := u - d - 1) (A := tN u d 6)
    (by rw [a]; omega) (by decide) (by decide) (by omega) bd hi (by decide)
  rw [show (BitVec.ofNat 64 0 <<< 33 : Word) = 0#64 by decide, BitVec.add_zero, BitVec.add_comm] at q
  refine ⟨KIND_BGS_MERKLE, 0, bgsWord1 pos 0 0, i, u - d - 1, 0, q,
    by unfold bgsWord1; congr 1; omega, fun a b => ?_⟩
  rw [show u + 2 - d = u - d - 1 + 3 by omega]
  simp only [ftsCtx, Nat.add_sub_cancel]
  rfl

/-! ### Dispatch arithmetic for the split rows -/

/-- The dispatch compares the number of tips in x20, with no table index. -/
theorem by_tip : ∀ k < 7, (tip0 k = 412 ↔ k = 3) ∧ (tip0 k = 992 ↔ k = 1) := by
  decide +kernel

theorem clear_end {k : Nat} (hk : k < 7) :
    (if tip0 k = 412 then 0xdd3000 else 0x610000) = bucketEnd k := by
  unfold bucketEnd
  simp only [(by_tip k hk).1]

theorem shifted_short {i : Nat} (lo : 206 ≤ i) (_hi : i < 256) (v : Nat) :
    BitVec.ofNat 64 i <<< 3 + (BitVec.ofNat 64 v + 24720#64) =
      (BitVec.ofNat 64 i <<< tN 3 7 5) + BitVec.ofNat 64 v -
        BitVec.ofNat 64 (correction 3 7 i) := by
  rw [show tN 3 7 5 = 7 by decide +kernel, shlN, shlN]
  have z : correction 3 7 i = (i - 206) * 120 := by simp [correction]
  rw [z, ← BitVec.add_assoc, ad8, show (24720#64 : Word) = BitVec.ofNat 64 24720 from rfl, ad8,
    ad8, show 2 ^ 7 * i + v = 2 ^ 3 * i + v + 24720 + (i - 206) * 120 by omega,
    ← ad8 _ ((i - 206) * 120), BitVec.add_sub_cancel]

theorem short_child {i e : Nat} (lo : 103 ≤ i) (hi : i < 128) (he : e < 2) :
    shortPair 3 (2*i+e) = true ∧
    ((2*i+e) * 128) / 16 = (2*i+e) * 8 ∧
    (2*i+e) * 8 + 24720 + correction 3 7 (2*i+e) = (2*i+e) * 128 := by
  simp [shortPair, correction]
  omega

/-- At words 403–407 the shallow branch adds x7 − x11 to both the
index and its field in the header. -/
theorem adjust_leaf {k d i : Nat} (hk : k < 4) (hi : i < 2 ^ d)
    (lo : tip0 k ≤ 2 ^ d + i) (up : 2 ^ d + i < 2 * tip0 k) :
    let x11 := 2 ^ d + i - tip0 k
    (if x11 < i then i + (i - x11) else i) = physical k (2 ^ d + i) ∧
    256 + k*4096 + i*65536 + (i-x11)*65536 =
      256 + k*4096 + physical k (2 ^ d + i)*65536 := by
  obtain ⟨e, -, rows⟩ := ht_rows k hk
  have b : 2 ^ d < 2 * tip0 k := by omega
  have a := (rows d (depth_lt hk b) b).2 (by omega)
  have := leaf_route hk hi lo up
  dsimp only
  unfold physical
  rcases a with ⟨u, rfl, v, _⟩ | ⟨u, v, w, _⟩ <;> split_ifs <;> omega

variable {k F tb hp : Nat} {x2 : Word} {inp : Inputs}

/-- The helper result is the logical table address, including the split row. -/
theorem dispatch_addr (hk : k < 7) (i j : Nat) :
    let T := msT k F tb hp x2 inp
    BitVec.ofNat 64 i <<< (T.shift i).toNat + T.bias i j =
      BitVec.ofNat 64 i <<< (T.w i.log2 5).toNat + T.w i.log2 j -
        BitVec.ofNat 64 (correction k i.log2 i) := by
  dsimp only [Tab.shift, Tab.bias, Tab.packed, msT]
  simp only [(by_tip k hk).1]
  split
  · rename_i h
    obtain ⟨rfl, lo, hi⟩ := h
    have e : i.log2 = 7 := (Nat.log2_eq_iff (by omega)).2 ⟨by omega, by omega⟩
    rw [e, BitVec.add_comm (24720 : Word), wordN 3 7 j]
    exact shifted_short lo hi (tN 3 7 j)
  · rename_i h
    have z : correction k i.log2 i = 0 := by
      unfold correction
      split
      · rename_i u
        have hi : i < 256 := by
          by_cases h0 : i = 0
          · omega
          have := ((Nat.log2_eq_iff h0).mp u.2).2
          omega
        omega
      · rfl
    rw [z, zero_add, BitVec.sub_zero]

theorem dispatch_words (hk : k < 7) (i : Nat) :
    let T := msT k F tb hp x2 inp
    T.capW i = capWord k i (T.w i.log2 2) ∧
      (i < T.tip0 → T.mask i = maskWord k i (T.w i.log2 3)) := by
  dsimp only [Tab.capW, Tab.mask, Tab.packed, capWord, maskWord, shortPair, msT]
  simp only [(by_tip k hk).1, (by_tip k hk).2, decide_eq_true_eq]
  constructor
  · split_ifs <;> first | rfl | omega
  · intro h
    split_ifs <;> first | rfl | omega

/-- Turn the seven finite layout checks into the invariant used by the walks. -/
theorem msT_ok (hk : k < 7)
    (fr : F % 8 = 0 ∧ srTabHi ≤ F ∧ F + 144 ≤ MEMORY_BYTES)
    (ht : tb % 8 = 0 ∧ F + 144 ≤ tb ∧ tb + 8 * msCount k ≤ MEMORY_BYTES)
    (hh : hp % 8 = 0 ∧ 0x1060 ≤ hp ∧ hp + 64 * tip0 k ≤ 0x110000)
    (sep : hp + 64 * tip0 k ≤ 0x70000 ∨ 0x88000 ≤ hp) :
    TabOK (msT k F tb hp x2 inp) := by
  have a := msT_layout (F := F) (tb := tb) (hp := hp) (x2 := x2) (inp := inp) hk
  have z := heads_ok k hk
  have high : bucketEnd k ≤ srTabHi := by unfold bucketEnd; split <;> decide
  refine ⟨a.tip.2, ⟨z.2.2.2.1,z.2.2.2.2.1⟩, fr, ⟨ht.1, ?_⟩, ⟨hh.1, hh.2.2⟩, sep, a.eb,
    fun i hi => ?_, fun i hi => ?_, a.sh, fun i hi => ?_, fun i hi => ?_, a.sep,
    fun i hi h4 => Or.inl (a.lu i hi h4), ?_, hh.2.1, a.depth⟩
  · have := a.rows
    change tb + _ ≤ MEMORY_BYTES
    omega
  · exact ⟨(dispatch_words hk i).1.trans (a.cap i hi).1, (a.cap i hi).2⟩
  · refine ⟨(a.bt i hi).1, (a.bt i hi).2.1, ?_⟩
    split
    · rename_i h
      exact ((dispatch_words hk i).2 h).trans (a.bt i hi).2.2
    · rename_i h
      change bitsAt k i.log2 i = 0
      exact if_pos (Or.inr (Nat.le_of_not_lt h))
  · obtain ⟨e,align,lo,up⟩ := a.lb i hi
    exact ⟨(dispatch_addr hk i 4).trans e, align, lo, up.trans high⟩
  · obtain ⟨e,align,lo,up⟩ := a.ub i hi
    exact ⟨(dispatch_addr hk i 7).trans e, align, lo, up.trans high⟩
  · intro x lo _
    change tb ≤ x at lo
    change ¬ (0x1000 ≤ x ∧ x < 0x1060 ∨ F + 112 ≤ x ∧ x < F + 144) ∧ _
    omega

/-- The nonce row's header bias is shared by deep and shallow leaves. -/
theorem tip_bias : ∀ l < 4, ∀ d < 11, 2 ^ d < 2 * tip0 l → tip0 l < 2 * 2 ^ d →
    (tN l d 6 + 2 ^ d * 65536) % 2 ^ 64 = 512 + l * 4096 := by decide +kernel

theorem tip_word {l d x : Nat} (hl : l < 4) (hx : x < 2 ^ d)
    (lo : tip0 l ≤ 2 ^ d + x) (hi : 2 ^ d + x < 2 * tip0 l) :
    BitVec.ofNat 64 (tN l d 6) + (BitVec.ofNat 64 (2 ^ d + x) <<< 16) + 18446744073709551360#64 =
      BitVec.ofNat 64 (256 + l * 4096 + x * 65536) := by
  have b := tip_bias l hl d (depth_lt hl (by omega)) (by omega) (by omega)
  rw [shlN, show 2 ^ 16 * (2 ^ d + x) = 2 ^ d * 65536 + x * 65536 by ring,
    ← ad8, ← BitVec.add_assoc, ad8]
  have e : BitVec.ofNat 64 (tN l d 6 + 2 ^ d * 65536) = BitVec.ofNat 64 (512 + l * 4096) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, b, Nat.mod_eq_of_lt (by omega)]
  rw [e, ad8, show 512 + l * 4096 + x * 65536 = 256 + l * 4096 + x * 65536 + 256 by omega,
    ← ad8 _ 256, BitVec.add_assoc,
    show (BitVec.ofNat 64 256 + 18446744073709551360#64 : Word) = 0#64 by decide, BitVec.add_zero]

def htInputs (nds : List (List Node)) : Inputs := { ends := nds }

theorem fits_ht {l tree : Nat} {nds : List (List Node)} (hl : l < 4)
    (sizes : ∀ lf < htN l, (nds.getD lf []).length = 3) :
    ∀ (t : Tr) (d x : Nat), x < 2 ^ d →
    Sits (msT l F tb hp (BitVec.ofNat 64 tree) (htInputs nds)) t (2 ^ d + x) →
    Fits (msT l F tb hp (BitVec.ofNat 64 tree) (htInputs nds)) (htCtx l tree nds) t
      (2 ^ d + x) (htHeight l - d) x
  | .tip r, d, x, hx, sit => by
    obtain ⟨lo,hi,hr⟩ := sit
    change tip0 l ≤ 2 ^ d + x at lo
    change 2 ^ d + x < 2 * tip0 l at hi
    refine ⟨lo,hi,hr,rfl,fun n hn => ?_⟩
    have hn' := lt_trans hn (heads_ht l hl)
    obtain ⟨lf, -, query⟩ := tip_ht hl hx lo hi hn' tree nds
    have adjust := (adjust_leaf hl hx lo hi).1
    have tips := (ht_rows l hl).1
    have := (ht_rows l hl).2.1
    refine ⟨?_,l,tree,x,physical l (2 ^ d + x),hl,hn',by omega,rfl,?_,?_,?_,sizes _ lf,query⟩
    · change (tN l 0 2 == 127) = false
      rw [(hdr_ht l hl).1]; rfl
    · change msWords.getD (msOffset l + (8 * (2 ^ d + x).log2 + 6)) 0 + _ + _ = _
      rw [lg hx, wordN]; exact tip_word hl hx lo hi
    · change _ = x + (x - (2 ^ d + x - tip0 l))
      split at adjust <;> omega
    · change _ < tip0 l; omega
  | .join b n u v, d, x, hx, sit => by
    obtain ⟨a,hj,cn,bt,eq,sl,sr⟩ := sit
    have two : 2 ^ (d + 1) + 2 * x = 2 * (2 ^ d + x) := by rw [pow_succ]; ring
    have two' : 2 ^ (d + 1) + (2 * x + 1) = 2 * (2 ^ d + x) + 1 := by rw [pow_succ]; ring
    refine ⟨a,hj,fun ne => ⟨cn ne,join_ht hl ?_ hx hj tree nds F tb hp _⟩,bt,eq,?_,?_⟩
    · intro e; subst d; simp at hx; omega
    · rw [← two, Nat.sub_sub]; exact fits_ht hl sizes u (d+1) _ (by rw [pow_succ]; omega) (two.symm ▸ sl)
    · rw [← two', Nat.sub_sub]; exact fits_ht hl sizes v (d+1) _ (by rw [pow_succ]; omega) (two'.symm ▸ sr)

theorem ht_fits {l tree : Nat} {nds : List (List Node)} (hl : l < 4)
    (sizes : ∀ lf < htN l, (nds.getD lf []).length = 3) :
    Fits (msT l F tb hp (BitVec.ofNat 64 tree) (htInputs nds)) (htCtx l tree nds)
      (htShape l) 1 (htHeight l) 0 := by
  have sit := sits_tab (F := F) (tb := tb) (hp := hp) (w := BitVec.ofNat 64 tree) (inp := htInputs nds)
    (show l < 7 by omega)
  rw [tabTr, if_pos hl] at sit
  exact fits_ht hl sizes _ 0 0 (by decide) sit

end ShrincsGolfCandidate.S2769.Machine.Sr.TopE

end E1SrHeaders
