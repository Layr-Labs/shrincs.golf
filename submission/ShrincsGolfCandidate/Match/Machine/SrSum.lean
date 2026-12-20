-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.Machine.SrLazyTree
import ShrincsGolfCandidate.Match.Machine.SrBatchNeed
import ShrincsGolfCandidate.Match.Machine.SrTopBlk
import ShrincsGolfCandidate.Match.Machine.SrChain
import ShrincsGolfCandidate.Match.Machine.IfaceSign

section E1SrWalk

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Wk

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.MemPreds

set_option maxRecDepth 8000

variable {image : Image} {b : Word} {T : Tab} {c : Ctx}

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
theorem EntN.kid {s u : MachineState} {i : Nat} {st : PSt} (hi : 2 ≤ i) (h : EntN T s i st) (he : EntsAt u (T.eb i) st.es)
    (hm : ∀ j, 2 * i ≤ j → j < 2 * T.tip0 → ∀ a, Own T j a → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)) : EntN T u i st := by
  cases st with
  | tip es => exact ⟨h.1, he, h.2.2⟩
  | join es l r a q =>
    exact ⟨h.1, ⟨he, h.2.1.2⟩, h.2.2.1.frame (by omega) fun j hj => hm j hj.geZ, h.2.2.2.frame (by omega) fun j hj => hm j (by have := Sub.geZ hj; omega)⟩

def hs : PSt → Nat
  | .tip _ => 0
  | .join _ l r s _ => s + hs l + hs r
def cr (st : PSt) : Nat := cEnt * tot st + cHlf * hs st
def wW (T : Tab) : Tr → Nat → Nat
  | .tip r, i => cEnt * r + wTip r + 3 * zW T i + 1
  | .join _ n l r, i => cEnt * (2 * n) + cHlf * (2 * l.cap) + wJoin n l.cap + 3 * zW T i + 15 + wW T l (2 * i) + wW T r (2 * i + 1)

theorem cr_leAt {μ : Nat → Nat} : ∀ {t : Tr} {st : PSt} {i k x : Nat}, Z.FitsM T μ c t i k x → Even t st → st.es.length ≤ t.cap ∧ cr st + 1 ≤ wW T t i ∧ tot st ≤ t.hardAt
  | .tip r, .tip es, i, k, x, _, e => by
    have e : es.length ≤ r := e
    refine ⟨e, ?_, e⟩
    simp only [cr, tot, hs, wW, cEnt, cHlf]; omega
  | .join _ n l r, .join es a b' s q, i, k, x, f, e => by
    obtain ⟨e1, e2, e3, e4, e5⟩ := e
    obtain ⟨-, -, -, -, f5, f6, f7⟩ := f
    obtain ⟨a1, a2, a3⟩ := cr_leAt f6 e4
    obtain ⟨b1, b2, b3⟩ := cr_leAt f7 e5
    refine ⟨e1, ?_, ?_⟩
    · simp only [cr, tot, hs, wW, cEnt, cHlf] at a2 b2 ⊢; omega
    · simp only [tot, Tr.hardAt]; omega
  | .tip _, .join .., _, _, _, _, e => e.elim
  | .join .., .tip _, _, _, _, _, e => e.elim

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

structure Mv (image : Image) (b : Word) (T : Tab) (n p j : Nat) (s t : MachineState) : Prop where
  run : Steps image s n n t
  pc : t.pc = ad b p
  at_ : AtN T t j
  env : Env T t
  regs : RegsPreserved [.x5, .x8, .x9] s t
  mem : ∀ a, t.getMem a = s.getMem a

theorem mv_tip (hc : Top.MainAt image b) (hT : TabOK T) {s : MachineState} {i : Nat} (e : Env T s) (hA : AtN T s i) (hi : T.tip0 ≤ i) (hi2 : i < 2 * T.tip0) (hpc : s.pc = ad b 118) : ∃ t, Mv image b T 1 122 i s t := by
  have h0 := hT.tip0
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨t, h, m⟩ := Top.tD hc s hpc
  rw [hA.1, e.s4, tn (by omega), tn (by omega), if_neg (by omega)] at h
  exact ⟨t, h.run, h.pc, ⟨(h.keep .x8).trans hA.1, (h.keep .x9).trans hA.2⟩, env_mem e h.regs (by decide) m, h.regs.mono (by decide), m⟩

theorem mv_down (hc : Top.MainAt image b) (hT : TabOK T) {s : MachineState} {i : Nat} (e : Env T s) (hA : AtN T s i) (h1 : 1 ≤ i) (hi : i < T.tip0) (hpc : s.pc = ad b 118) : ∃ t, Mv image b T 4 118 (2 * i) s t := by
  have h0 := hT.tip0
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨t, h, m⟩ := Top.tD hc s hpc
  rw [hA.1, e.s4, tn (by omega), tn (by omega), if_pos (by omega)] at h
  obtain ⟨u, h', e8, e9, m'⟩ := Top.tD2 hc t h.pc
  have hh := h.trans h' [.x8, .x9]
  have mm : ∀ a, u.getMem a = s.getMem a := fun a => (m' a).trans (m a)
  refine ⟨u, hh.run, hh.pc, ⟨?_, ?_⟩, env_mem e hh.regs (by decide) mm, hh.regs.mono (by decide), mm⟩
  · rw [e8, h.keep .x8, hA.1, bv_shl_ofNat_eq _ 1 (by omega) (by omega)]; congr 1; ring
  · rw [e9, h.keep .x9, hA.2, show (64#64 : Word) = BitVec.ofNat 64 64 from rfl, ad8, Tab.row, Tab.row, show (2 * i).log2 = i.log2 + 1 from log2_kid (e := 0) h1 (by omega)]; congr 1

theorem mv_right (hc : Top.MainAt image b) (hT : TabOK T) {s : MachineState} {i : Nat} (e : Env T s) (hA : AtN T s (2 * i)) (h1 : 1 ≤ i) (hi : i < T.tip0) (hpc : s.pc = ad b 304) : ∃ t, Mv image b T 3 118 (2 * i + 1) s t := by
  have h0 := hT.tip0
  obtain ⟨t, h, e8, m⟩ := Top.tM hc s hpc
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

theorem mv_up (hc : Top.MainAt image b) (hT : TabOK T) {s : MachineState} {i : Nat} (e : Env T s) (hA : AtN T s (2 * i + 1)) (h1 : 2 ≤ i) (hi : i < T.tip0) (hpc : s.pc = ad b 304) : ∃ t, Mv image b T 8 137 i s t := by
  have h0 := hT.tip0
  obtain ⟨t, h, e8, m⟩ := Top.tM hc s hpc
  have hz : ¬ s.getReg .x8 &&& 1#64 = 0#64 := by
    rw [hA.1]; intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt (by omega), show (1#64 : Word).toNat = 1 from rfl, Nat.and_one_is_mod, show (0#64 : Word).toNat = 0 from rfl] at this
    omega
  rw [if_neg hz] at h
  obtain ⟨u, h', f8, f9, m'⟩ := Top.tM2 hc t h.pc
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

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Wk

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.MemPreds

set_option maxRecDepth 8000

variable {image : Image} {b : Word} {T : Tab} {c : Ctx}

structure Post (T : Tab) (b : Word) (t : Tr) (i : Nat) (s : MachineState) (st : PSt) (u : MachineState) (y : PSt × Nat × List Nat) (m : Nat) : Prop where
  node : PostB T b i (Sub i) s u st.es.length y.1.es y.2.1 y.2.2
  ent : EntN T u i y.1
  le1 : st.es.length ≤ y.2.1
  le2 : y.2.1 ≤ t.cap
  le3 : y.2.2.length ≤ t.cap
  le4 : y.1.es.length ≤ 2 * t.cap
  hard : m + tot st ≤ t.hardAt

theorem Mv.postB {n p j i rd nF : Nat} {S R : Nat → Prop} {s t u : MachineState} {es : List PEnt} {us : List Nat} (h : Mv image b T n p j s t) (hp : PostB T b i S t u rd es nF us)
    (hS : ∀ j, S j → R j) : PostB T b i R s u rd es nF us :=
  ⟨hp.env, (h.regs.mono (by decide)).trans hp.regs (fun _ h => h) (fun _ h => h), fun a ha => (hp.mem a ha).trans (h.mem a),
    fun a a1 a2 a3 a4 => (hp.chg a a1 a2 a3 fun j b1 b2 b3 => a4 j b1 b2 (hS j b3)).trans (h.mem _), hp.pc, hp.at_, hp.mark, hp.node⟩

theorem markZ_mem {s t : MachineState} (h : MarkZ s) (hm : ∀ a, t.getMem a = s.getMem a) : MarkZ t := fun i hi => (hm _).trans (h i hi)

abbrev JoinHT := JoinStmtHT

theorem walk_specAt (μ : Tab → Nat → Nat) (hc : Top.MainAt image b) (plain : Signer.Plain c) (small : T.tip0 ≤ 512) (hT : TabOK T) (hL : Lim T) (h1 : TipStmt image b)
    (h2 : ∀ T : Tab, T.few = false → JoinAtWith (μ T) image b T) : ∀ (t : Tr) (i k x : Nat) (st : PSt) (s : MachineState),
    Env T s → T.Nd i → Z.FitsM T (μ T) c t i k x → s.pc = ad b 118 → AtN T s i → MarkZ s → LazyAt T s t i st.es.length st → Even t st → Pd t st →
    Amt image s (batchP c t k x st) (wW T t i - cr st) fun u y _ m => Post T b t i s st u y m
  | .tip r, i, k, x, .tip es, s, hE, hi, hF, hpc, hA, hm, hz, he, _ => by
    change Fits T c (.tip r) i k x at hF
    obtain rfl : r = T.R := hF.2.2.1
    have he' : es.length ≤ T.R := he
    obtain ⟨t, mv⟩ := mv_tip hc hT hE hA hF.1 hF.2.1 hpc
    have key := h1 T c i k x es t plain small hT hL mv.env hi hF mv.pc mv.at_ (markZ_mem hm mv.mem) (NodeL.frameZ hi (fun a _ => mv.mem _) hz.1) he'
    have e : wW T (.tip T.R) i - cr (.tip es) = 1 + (cEnt * (T.R - es.length) + wTip T.R + 3 * zW T i) := by
      simp only [wW, cr, tot, hs, cEnt, cHlf]; omega
    rw [e, batchP]
    refine Amt.steps mv.run le_rfl le_rfl (key.bind le_rfl fun u es' κ m hκ ⟨q1, q2, q3⟩ => Amt.pure ?_)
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
    change 1 ≤ i at g1
    change i < T.tip0 at g2
    change i ≠ 1 → n = T.cap i ∧ IsAsk (c.ask k x 0) (T.hdJ i) T.x2 at g3
    change μ T (2*i) = β at g4
    obtain ⟨d1, d2, d3⟩ := hd
    obtain ⟨z1, z2, z3, z4, z5, z6, z7⟩ := hz
    have i2 := hi.1
    obtain ⟨rfl, hask⟩ := g3 (by omega)
    have z1 := z1 (by omega)
    rw [← e2, min_self] at z6
    rw [← e3, min_self] at z7
    have ll : 2*i < 2*T.tip0 := g6.ltZ
    have lr : 2*i+1 < 2*T.tip0 := g7.ltZ
    have il : T.Nd (2 * i) := ⟨by omega, ll⟩
    have ir : T.Nd (2 * i + 1) := ⟨by omega, lr⟩
    obtain ⟨cl1, cl2, cl3⟩ := cr_leAt (T := T) (μ := μ T) g6 e4
    obtain ⟨cr1, cr2, cr3⟩ := cr_leAt (T := T) (μ := μ T) g7 e5
    obtain ⟨s1, v1⟩ := mv_down hc hT hE hA (by omega) g2 hpc
    have w1 := Amt.inv (walk_specAt μ hc plain small hT hL h1 h2 tl (2 * i) (k - 1) (2 * x) l s1 v1.env il g6 v1.pc v1.at_ (markZ_mem hm v1.mem) (Z.frameM hT (μ := μ T) g6 (by omega) (fun _ _ _ a _ => v1.mem _) z6) e4 d2)
      (batch_pre tl (k - 1) (2 * x) l)
    set M := wW T (.join β (T.cap i) tl tr) i - cr (.join es l r a q) with hM
    have hM' : M + (cEnt * es.length + cHlf * a) + cr l + cr r = cEnt * (2 * T.cap i) + cHlf * (2 * tl.cap) + wJoin (T.cap i) tl.cap + 3 * zW T i + 15 + wW T tl (2 * i) + wW T tr (2 * i + 1) := by
      rw [hM]; simp only [wW, cr, tot, hs, cEnt, cHlf] at cl2 cr2 ⊢; omega
    simp only [cEnt, cHlf] at hM'
    rw [batchP_join, show M = 4 + (M - 4) by omega]
    refine Amt.steps v1.run le_rfl le_rfl (w1.bind (by omega) fun u1 L κ1 m1 hκ1 ⟨p1, pre1⟩ => ?_)
    obtain ⟨s2, v2⟩ := mv_right hc hT p1.node.env p1.node.at_ (by omega) g2 p1.node.pc
    have f1 : ∀ j, 1 ≤ j → j < 2 * T.tip0 → ¬ Sub (2 * i) j → ∀ a, Own T j a → s2.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun j j1 j2 j3 a ha =>
      (v2.mem _).trans ((chg_own hT small p1.node.chg j1 j2 j3 a ha).trans (v1.mem _))
    have w2 := Amt.inv (walk_specAt μ hc plain small hT hL h1 h2 tr (2 * i + 1) (k - 1) (2 * x + 1) r s2 v2.env ir g7 v2.pc v2.at_ (markZ_mem p1.node.mark v2.mem)
      (Z.frameM hT (μ := μ T) g7 (by omega) (fun j hj j2 => f1 j (by have := Sub.geZ hj; omega) j2 fun h => Sub.neZ (by omega) h hj) z7) e5 d3) (batch_pre tr (k - 1) (2 * x + 1) r)
    rw [show M - 4 - κ1 = 3 + (M - 7 - κ1) by omega]
    refine Amt.steps v2.run le_rfl le_rfl (w2.bind (by omega) fun u2 R κ2 m2 hκ2 ⟨p2, pre2⟩ => ?_)
    obtain ⟨s3, v3⟩ := mv_up hc hT p2.node.env p2.node.at_ i2 g2 p2.node.pc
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
    have w3 := h2 T (Z.stagedM hT (μ := μ T) g6) c i k x tl.cap L.1 R.1 L.2.1 R.2.1 L.2.2 R.2.2 es a q s3 plain small hT hL v3.env hi g2 hask v3.pc v3.at_ (markZ_mem p2.node.mark v3.mem) (NodeL.frameZ hi f3 z1)
      ((f3 _ (Or.inl ⟨by omega, by omega⟩)).trans z2) wt (d1.mono l1 r1) (by rw [← e2, min_eq_left l1]; exact nl) (by rw [← e3, min_eq_left r1]; exact nr) l2 (by omega) p1.le4 p1.le3 a64
    rw [g4] at w3
    simp only [cEnt, cHlf] at w3
    rw [show M - 7 - κ1 - κ2 = 8 + (M - 15 - κ1 - κ2) by omega]
    refine Amt.steps v3.run le_rfl le_rfl (w3.bind (by omega) fun u y κ3 m3 hκ3 ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ => Amt.pure ?_)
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

theorem walk_spec (hc : Top.MainAt image b) (plain : Signer.Plain c) (small : T.tip0 ≤ 512) (hT : TabOK T) (hL : Lim T) (h1 : TipStmt image b) (h2 : JoinHT image b) : ∀ (t : Tr) (i k x : Nat) (st : PSt) (s : MachineState),
    Env T s → T.Nd i → Fits T c t i k x → s.pc = ad b 118 → AtN T s i → MarkZ s → LazyAt T s t i st.es.length st → Even t st → Pd t st →
    Amt image s (batchP c t k x st) (wW T t i - cr st) fun u y _ m => Post T b t i s st u y m :=
  walk_specAt Tab.bt hc plain small hT hL h1 h2

theorem tot_hs : ∀ {t : Tr} {st : PSt}, Even t st → tot st = st.es.length + hs st
  | .tip _, .tip _, _ => rfl
  | .join .., .join .., e => by
    have a := tot_hs e.2.2.2.1
    have b := tot_hs e.2.2.2.2
    have := e.2.1; have := e.2.2.1
    simp only [tot, hs, PSt.es]; omega
  | .tip _, .join .., e => e.elim
  | .join .., .tip _, e => e.elim

def wT (cL : Nat) (T : Tab) (t : Tr) (i : Nat) : Nat := wW T t i + (cL - cEnt) * t.cap

def wS : Tr → Nat → Nat
  | .tip r, z => cEnt * r + wTip r + 3 * z + 1
  | .join b n l r, z => cEnt * (2 * n) + cHlf * (2 * l.cap) + wJoin n l.cap + 3 * z + 15 + wS l 1 + wS r (2 ^ b)

def wAll (cL : Nat) : Tr → Nat
  | .tip _ => 0
  | .join b _ l r => wS l 1 + (cL - cEnt) * l.cap + (wS r (2 ^ b) + (cL - cEnt) * r.cap)

end ShrincsGolfCandidate.S2769.Machine.Sr.Wk

end E1SrWalkTop

section E1SrTabs

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

def tN (k d j : Nat) : Nat := (msWords.getD (msOffset k + (8 * d + j)) 0).toNat
def tH (k d : Nat) : Nat := min (2 ^ (d + 1)) (2 * tip0 k)
def tB (k d : Nat) : Nat := (tN k d 3 + 1).log2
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
def RowQ (k d' d : Nat) : Prop := 2 ^ d' < 2 * tip0 k → d < d' → 1 ≤ d →
  tE k d + (tH k d - 2 ^ d) * tN k d 1 ≤ tE k d' ∧ tU k d + bOff k d (tH k d) ≤ tL k d'
instance (k d' d : Nat) : Decidable (RowQ k d' d) := by unfold RowQ; infer_instance
def RowsQ (k : Nat) : Prop := ∀ d' < 11, ∀ d < 11, RowQ k d' d
instance (k : Nat) : Decidable (RowsQ k) := by unfold RowsQ; infer_instance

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

def correction (k d i : Nat) : Nat :=
  if k = 3 ∧ d = 7 then (i - 206) * 120 else 0

def capWord (k i : Nat) (w : Word) : Word :=
  if shortPair k i then (if k = 1 then 9 else 12) else w
def maskWord (k i : Nat) (w : Word) : Word :=
  if shortPair k i ∨ tip0 k ≤ i then 0 else w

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

end ShrincsGolfCandidate.S2769.Machine.Sr

end E1SrTabs

section E1SrSum

namespace ShrincsGolfCandidate.S2769.Machine.SFit

open ShrincsGolfCandidate.S2769.Scheme

def sortCost (c : Nat) :=
  let k := if c ≤ 1 then 0 else (c-1).log2+1
  18*c*k + 24*(c+k) + 64

def sortNode (batch : Bool) (c : Nat) :=
  sortCost c + if batch then 2 * sortCost (2*c) else 0

def sortTree (batch : Bool) : Tr → Nat
  | .tip r => sortNode batch r
  | .join _ n l r => sortNode batch n + sortTree batch l + sortTree batch r

def sortBelow (batch : Bool) : Tr → Nat
  | .tip _ => 0
  | .join _ _ l r => sortTree batch l + sortTree batch r

end ShrincsGolfCandidate.S2769.Machine.SFit

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Wk

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769.Scheme

set_option maxRecDepth 8000

def tabTr (k : Nat) : Tr := if k < 4 then htShape k else ftsShape k

def msSum (k : Nat) (t : Tr) : Nat :=
  if k = 3 then (130 + 512 + 14 * 32) * t.hard + SFit.sortBelow true t + 8000000
  else if k < 4 then 322 * t.lazyHard (fun _ => 1) (htHeight k) + SFit.sortBelow false t + 130
  else 192 * t.lazyHard (fun _ => 1) (k+3) + 194 * t.lazyHard ftsWeight (k+3) +
    SFit.sortBelow false t

def listBudget (k : Nat) :=
  if k < 4 then SFit.lists k else if k = 4 then 32320820 else if k = 5 then 36126996 else 44415636

private theorem sum0 : msSum 0 (tabTr 0) + 2000000 = listBudget 0 := by rfl
private theorem sum1 : msSum 1 (tabTr 1) + 2000000 = listBudget 1 := by rfl
private theorem sum2 : msSum 2 (tabTr 2) + 2000000 = listBudget 2 := by rfl
private theorem sum3 : msSum 3 (tabTr 3) + 2000000 = listBudget 3 := by rfl
private theorem sum4 : msSum 4 (tabTr 4) + 2000000 = listBudget 4 := by rfl
private theorem sum5 : msSum 5 (tabTr 5) + 2000000 = listBudget 5 := by rfl
private theorem sum6 : msSum 6 (tabTr 6) + 2000000 = listBudget 6 := by rfl

theorem sum_tab {k : Nat} (hk : k < 7) : msSum k (tabTr k) + 2000000 = listBudget k := by
  interval_cases k
  exacts [sum0, sum1, sum2, sum3, sum4, sum5, sum6]

end ShrincsGolfCandidate.S2769.Machine.Sr.Wk

end E1SrSum

section E1SrHeaders

namespace ShrincsGolfCandidate.S2769.Machine.Sr.TopE

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Machine.Sr.Wk ShrincsGolfCandidate.S2769.Machine.Sr.Top
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

def searchTips (k : Nat) := if k < 4 then tip0 k else Survive.fTips k

def shortJoin (k d h : Nat) : Bool :=
  htHeight k - d == 2 && decide (htDeep k ≤ 4 * (h - 2^d))

def limit (k d h : Nat) :=
  if 4 ≤ k then Survive.fLimit k d
  else if tip0 k ≤ h then mNonce k else if d = 0 then mTop k
  else if shortJoin k d h then mCap k (htHeight k) else mCap k d

def modulus (k d h : Nat) :=
  if 4 ≤ k then Survive.fMod k d
  else if tip0 k ≤ h then 0
  else if htHeight k - d = 1 ∨ shortJoin k d h then mModTip k
  else if htHeight k - d = 3 ∧ htDeep k ≤ 8 * (h - 2^d) then mMod k (htHeight k - 1)
  else mMod k (d+1)

def searchTab (k F tb hp : Nat) (w : Word) (inp : Inputs) : Tab :=
  { msT k F tb hp w inp with
    tip0 := searchTips k
    R := mNonce (min k 4)
    cap := fun i => limit k i.log2 i
    bt := fun i => modulus k (i/2).log2 (i/2) }

def Chk (q : Nat) : Tr → Nat → Nat → Bool
  | .tip r, _, h => Nat.ble (searchTips q) h && Nat.blt h (2 * searchTips q) &&
      Nat.beq r (mNonce (min q 4))
  | .join b n l r, d, h => Nat.blt h (searchTips q) &&
      Nat.beq n (limit q d h) && Nat.beq (modulus q d h) b && Nat.beq l.cap r.cap &&
      Chk q l (d + 1) (2 * h) && Chk q r (d + 1) (2 * h + 1)

private theorem chk0 : Chk 0 (tabTr 0) 0 1 = true := by rfl
private theorem chk1 : Chk 1 (tabTr 1) 0 1 = true := by rfl
private theorem chk2 : Chk 2 (tabTr 2) 0 1 = true := by rfl
private theorem chk3 : Chk 3 (tabTr 3) 0 1 = true := by rfl
private theorem chk4 : Chk 4 (tabTr 4) 0 1 = true := by rfl
private theorem chk5 : Chk 5 (tabTr 5) 0 1 = true := by rfl
private theorem chk6 : Chk 6 (tabTr 6) 0 1 = true := by rfl

theorem chk_tab (k : Nat) (hk : k < 7) : Chk k (tabTr k) 0 1 = true := by
  interval_cases k
  exacts [chk0, chk1, chk2, chk3, chk4, chk5, chk6]

theorem lg {d i : Nat} (h : i < 2 ^ d) : (2 ^ d + i).log2 = d := (Nat.log2_eq_iff (by have := Nat.two_pow_pos d; omega)).2 ⟨by omega, by rw [pow_succ]; omega⟩

theorem sits_of {k F tb hp : Nat} {w : Word} {inp : Inputs} :
    ∀ (t : Tr) (d i : Nat), i < 2 ^ d → Chk k t d (2 ^ d + i) = true →
      Sits (searchTab k F tb hp w inp) t (2 ^ d + i)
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
    refine ⟨by have := Nat.two_pow_pos d; omega, h2, fun _ => ?_, ?_, h5, ?_, ?_⟩
    · change n = limit k (2 ^ d + i).log2 _
      rw [lg hi]
      exact h3
    · change modulus k (2 * (2 ^ d + i) / 2).log2 (2 * (2 ^ d + i) / 2) = b
      rw [show 2 * (2 ^ d + i) / 2 = 2 ^ d + i by omega, lg hi]
      exact h4
    · rw [← two]; exact sits_of l _ _ l1 (by rw [two]; exact hl)
    · rw [← two']; exact sits_of r _ _ l2 (by rw [two']; exact hr)

theorem sits_tab {k F tb hp : Nat} {w : Word} {inp : Inputs} (hk : k < 7) :
    Sits (searchTab k F tb hp w inp) (tabTr k) 1 :=
  sits_of _ 0 0 (by decide) (chk_tab k hk)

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
    Sits (searchTab l F tb hp (BitVec.ofNat 64 tree) (htInputs nds)) t (2 ^ d + x) →
    Fits (searchTab l F tb hp (BitVec.ofNat 64 tree) (htInputs nds)) (htCtx l tree nds) t
      (2 ^ d + x) (htHeight l - d) x
  | .tip r, d, x, hx, sit => by
    obtain ⟨lo,hi,hr⟩ := sit
    refine ⟨lo,hi,hr,rfl,fun n hn => ?_⟩
    change searchTips l ≤ 2 ^ d + x at lo
    change 2 ^ d + x < 2 * searchTips l at hi
    rw [searchTips, if_pos hl] at lo hi
    change n < mNonce (min l 4) at hn
    rw [min_eq_left hl.le] at hn
    have hn' := lt_trans hn (mNonce_lt l hl)
    obtain ⟨lf, -, query⟩ := tip_ht hl hx lo hi hn' tree nds
    have adjust := (adjust_leaf hl hx lo hi).1
    have tips := (ht_rows l hl).1
    have := (ht_rows l hl).2.1
    refine ⟨?_,l,tree,x,physical l (2 ^ d + x),hl,hn',by omega,rfl,?_,?_,?_,sizes _ lf,query⟩
    · change (tN l 0 2 == 127) = false
      rw [(hdr_ht l hl).1]; rfl
    · change msWords.getD (msOffset l + (8 * (2 ^ d + x).log2 + 6)) 0 + _ + _ = _
      rw [lg hx, wordN]; exact tip_word hl hx lo hi
    · change _ = x + (x - (2 ^ d + x - searchTips l))
      rw [searchTips, if_pos hl]
      split at adjust <;> omega
    · change _ < searchTips l
      rw [searchTips, if_pos hl]
      omega
  | .join b n u v, d, x, hx, sit => by
    obtain ⟨a,hj,cn,bt,eq,sl,sr⟩ := sit
    have two : 2 ^ (d + 1) + 2 * x = 2 * (2 ^ d + x) := by rw [pow_succ]; ring
    have two' : 2 ^ (d + 1) + (2 * x + 1) = 2 * (2 ^ d + x) + 1 := by rw [pow_succ]; ring
    have hj' : 2 ^ d + x < tip0 l := by
      change 2 ^ d + x < searchTips l at hj
      rwa [searchTips, if_pos hl] at hj
    refine ⟨a,hj,fun ne => ⟨cn ne,join_ht hl ?_ hx hj' tree nds F tb hp (htInputs nds)⟩,bt,eq,?_,?_⟩
    · intro e; subst d; simp at hx; omega
    · rw [← two, Nat.sub_sub]; exact fits_ht hl sizes u (d+1) _ (by rw [pow_succ]; omega) (two.symm ▸ sl)
    · rw [← two', Nat.sub_sub]; exact fits_ht hl sizes v (d+1) _ (by rw [pow_succ]; omega) (two'.symm ▸ sr)

theorem ht_fits {l tree : Nat} {nds : List (List Node)} (hl : l < 4)
    (sizes : ∀ lf < htN l, (nds.getD lf []).length = 3) :
    Fits (searchTab l F tb hp (BitVec.ofNat 64 tree) (htInputs nds)) (htCtx l tree nds)
      (htShape l) 1 (htHeight l) 0 := by
  have sit := sits_tab (F := F) (tb := tb) (hp := hp) (w := BitVec.ofNat 64 tree) (inp := htInputs nds)
    (show l < 7 by omega)
  rw [tabTr, if_pos hl] at sit
  exact fits_ht hl sizes _ 0 0 (by decide) sit

end ShrincsGolfCandidate.S2769.Machine.Sr.TopE

end E1SrHeaders
