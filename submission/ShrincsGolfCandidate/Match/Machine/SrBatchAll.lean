-- PiHiker, modified 2026-12-15. Use the existing NodeL invariant to bound the high field before sorting.
-- Based on @rayonx PR 942 and PiHiker PR 940, Layr-Labs/shrincs.golf (Apache-2.0).
import ShrincsGolfCandidate.Match.Machine.SrLazyEnd
import ShrincsGolfCandidate.Match.Machine.SrBatchX
import ShrincsGolfCandidate.Match.Machine.SrRead
import ShrincsGolfCandidate.Match.Machine.SrSum

section E1SrMore

/-!
# Tree search, second phase: `m2_join` to `m2_full` is `moreP`

**CHANGE for SrJoin:** `MoreStmt` (SrBatchNode) does not hold for `st ≥ 2 ^ 64`: the program keeps `st` in one word, so it would begin to read the children again. `more_stmt` proves
`MoreStmtB`, which is `MoreStmt` with the last hypothesis `st < 2 ^ 64`. `JoinStmt` needs the same hypothesis; in `walk_spec` it follows from `Even` (`l.es.length = (st + 1) / 2`)
and the room of the child.

`more_stmt : JoinHashAt image b T 53 → BatchAt image b patch → MoreStmtB image b T`. `MV` is the state at `m2_more` (140). One round makes an entry (`ask_step`), reads an entry of a child
(`read_step`), or counts a half-step whose list is at its end (`skip_step`).
-/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

private theorem waitB {T : Tab} {u v : MachineState} {i st : Nat} {q : List (Nat × Nat)}
    (h : ∀ a, v.getMem a = u.getMem a) : WaitAt T u i st q → WaitAt T v i st q :=
  fun ⟨y, ps, w1, w2, w3, w4⟩ =>
    ⟨y, ps, w1, (h _).trans w2, (h _).trans w3, w4.congr (fun _ _ => by unfold fld lw; rw [h])⟩

/-- `MoreStmt` with `st < 2 ^ 64`. -/
def MoreStmtB (image : Image) (b : Word) (T : Tab) : Prop :=
  ∀ (c : Ctx) (i k x rd : Nat) (l r : PSt) (nl nr : Nat) (es : List PEnt) (st : Nat) (q : List (Nat × Nat)) (s : MachineState),
    Signer.Plain c → TabOK T → Env T s → T.Nd i → i < T.tip0 → IsAsk (c.ask k x 0) (T.hdJ i) T.x2 → s.pc = ad b 137 → AtN T s i →
    NodeL T s i rd es → s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 st → WaitAt T s i st q → MoreI (T.cap i) nl nr es st q →
    s.getMem (BitVec.ofNat 64 (Tab.sa (2 * i) + 8)) = BitVec.ofNat 64 nl → s.getMem (BitVec.ofNat 64 (Tab.sa (2 * i + 1) + 8)) = BitVec.ofNat 64 nr → nl ≤ l.es.length → nr ≤ r.es.length →
    NodeK T s (2 * i) (min ((st + 1) / 2) nl) l.es → NodeK T s (2 * i + 1) (min (st / 2) nr) r.es → st < 2 ^ 64 →
    Amt image s (moreP c (T.bt (2 * i)) (T.cap i) k x l r (l.es.take nl) (r.es.take nr) (T.cap i + nl + nr) es st q) (137 * (T.cap i - es.length) + cHlf * (nl + nr - st) + 27) fun u F _ m =>
      u.pc = ad b 168 ∧ Env T u ∧ RegsPreserved allClob s u ∧ MemEqOutside (MR T i) s u ∧ AtS T u i F.length ∧ NodeL T u i rd F ∧ (∃ st' q', MoreI (T.cap i) nl nr F st' q') ∧
      F.length = es.length + m ∧ EntsAt u (T.eb (2 * i)) l.es ∧ SameF 48 s u (T.eb (2 * i)) l.es.length ∧ EntsAt u (T.eb (2 * i + 1)) r.es ∧ SameF 48 s u (T.eb (2 * i + 1)) r.es.length

/-- Backend-parameterized `MoreStmtB`. -/
def MoreStmtBI {M : MemPred} (I : SimImpl M) (image : Image) (b : Word) (T : Tab) : Prop :=
  ∀ (c : Ctx) (i k x rd : Nat) (l r : PSt) (nl nr : Nat) (es : List PEnt) (st : Nat) (q : List (Nat × Nat)) (s : MachineState),
    Signer.Plain c → TabOK T → TabM M T → Env T s → T.Nd i → i < T.tip0 → IsAsk (c.ask k x 0) (T.hdJ i) T.x2 → s.pc = ad b 137 → AtN T s i →
    NodeL T s i rd es → s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 st → WaitAt T s i st q → MoreI (T.cap i) nl nr es st q →
    s.getMem (BitVec.ofNat 64 (Tab.sa (2 * i) + 8)) = BitVec.ofNat 64 nl → s.getMem (BitVec.ofNat 64 (Tab.sa (2 * i + 1) + 8)) = BitVec.ofNat 64 nr → nl ≤ l.es.length → nr ≤ r.es.length →
    NodeK T s (2 * i) (min ((st + 1) / 2) nl) l.es → NodeK T s (2 * i + 1) (min (st / 2) nr) r.es → st < 2 ^ 64 →
    AmtI I image s (moreP c (T.bt (2 * i)) (T.cap i) k x l r (l.es.take nl) (r.es.take nr) (T.cap i + nl + nr) es st q) (137 * (T.cap i - es.length) + cHlf * (nl + nr - st) + 27) fun u F _ m =>
      u.pc = ad b 168 ∧ Env T u ∧ RegsPreserved allClob s u ∧ MemEqOutside (MR T i) s u ∧ AtS T u i F.length ∧ NodeL T u i rd F ∧ (∃ st' q', MoreI (T.cap i) nl nr F st' q') ∧
      F.length = es.length + m ∧ EntsAt u (T.eb (2 * i)) l.es ∧ SameF 48 s u (T.eb (2 * i)) l.es.length ∧ EntsAt u (T.eb (2 * i + 1)) r.es ∧ SameF 48 s u (T.eb (2 * i + 1)) r.es.length

variable {M : MemPred} {image : Image} {b : Word} {patch : BitVec 32} {T : Tab} {c : Ctx}

/-! ### Lists -/

theorem getD_take {es : List PEnt} {n j : Nat} (h : j < n) : (es.take n).getD j default = es.getD j default := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos h]

theorem inB_take {β n m x : Nat} {es : List PEnt} (h : m ≤ n) : inB β (es.take n) (List.range m) x = inB β es (List.range m) x :=
  List.filter_congr fun j hj => by rw [getD_take (by have := List.mem_range.mp hj; omega)]

/-- The partners that `ms_read` finds. -/
theorem newP_read {β nl nr st : Nat} {X Y : List PEnt} (hl : nl ≤ X.length) (hr : nr ≤ Y.length) (h : st / 2 < if st % 2 = 0 then nl else nr) :
    newP β (X.take nl) (Y.take nr) st = (inB β (if st % 2 = 0 then Y else X) (List.range (if st % 2 = 0 then min (st / 2) nr else min (st / 2 + 1) nl))
      (((if st % 2 = 0 then X else Y).getD (st / 2) default).v.toNat % 2 ^ β)).map fun k => if st % 2 = 0 then (st / 2, k) else (k, st / 2) := by
  have a1 : (X.take nl).length = nl := by rw [List.length_take]; omega
  have a2 : (Y.take nr).length = nr := by rw [List.length_take]; omega
  by_cases c : st % 2 = 0
  · simp only [if_pos c] at h
    rw [newP_eq _ _ _ _ (by rw [if_pos c]; omega)]
    simp only [if_pos c, a2]
    rw [getD_take h, inB_take (by omega)]
  · simp only [if_neg c] at h
    rw [newP_eq _ _ _ _ (by rw [if_neg c]; omega)]
    simp only [if_neg c, a1]
    rw [getD_take h, inB_take (by omega)]

theorem newP_skip {β nl nr st : Nat} {X Y : List PEnt} (h : ¬ st / 2 < if st % 2 = 0 then nl else nr) : newP β (X.take nl) (Y.take nr) st = [] := by
  unfold newP
  by_cases c : st % 2 = 0
  · simp only [if_pos c] at h ⊢
    rw [List.getElem?_eq_none (by rw [List.length_take]; omega)]
  · simp only [if_neg c] at h ⊢
    rw [List.getElem?_eq_none (by rw [List.length_take]; omega)]

/-! ### The state at `m2_more` -/

/-- Both children. `s0`: state at `m2_join`. -/
structure KV (T : Tab) (i nl nr : Nat) (X Y : List PEnt) (s0 s : MachineState) (st : Nat) : Prop where
  cl : s.getMem (BitVec.ofNat 64 (Tab.sa (2 * i) + 8)) = BitVec.ofNat 64 nl
  cr : s.getMem (BitVec.ofNat 64 (Tab.sa (2 * i + 1) + 8)) = BitVec.ofNat 64 nr
  kl : NodeK T s (2 * i) (min ((st + 1) / 2) nl) X
  kr : NodeK T s (2 * i + 1) (min (st / 2) nr) Y
  ul : SameF 48 s0 s (T.eb (2 * i)) X.length
  ur : SameF 48 s0 s (T.eb (2 * i + 1)) Y.length

structure MV (T : Tab) (i rd nl nr : Nat) (X Y : List PEnt) (s0 s : MachineState) (es : List PEnt) (st : Nat) (q : List (Nat × Nat)) : Prop where
  env : Env T s
  at_ : AtS T s i es.length
  regs : RegsPreserved allClob s0 s
  mem : MemEqOutside (MR T i) s0 s
  node : NodeL T s i rd es
  wst : s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 st
  wait : WaitAt T s i st q
  mi : MoreI (T.cap i) nl nr es st q
  kv : KV T i nl nr X Y s0 s st

theorem own_eb {s t : MachineState} {j n : Nat} (hj : T.Nd j) (hn : n ≤ T.room j) (h : ∀ a, Own T j a → ¬ (Tab.sa j + 8 ≤ a ∧ a < Tab.sa j + 32) → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a))
    (hT : TabOK T) : Eqr s t (T.eb j) (T.eb j + 24 * n) := fun a h1 h2 => h a (Or.inr ⟨hj, Or.inl ⟨h1, by omega⟩⟩) (by
  have := (hT.eb j hj).2.2.1; have := hj.2; have := hT.tip0.2; unfold Tab.sa; omega)
theorem own_lb {s t : MachineState} {j : Nat} (hj : T.Nd j) (h : ∀ a, Own T j a → ¬ (Tab.sa j + 8 ≤ a ∧ a < Tab.sa j + 32) → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a))
    (hT : TabOK T) : Eqr s t (T.lb j) (T.lb j + 8 * 2 ^ T.bt j) := fun a h1 h2 => h a (Or.inr ⟨hj, Or.inr (Or.inl ⟨h1, h2⟩)⟩) (by
  have := hT.lb j hj; have := hj.2; have := hT.tip0.2; unfold Tab.sa; omega)
theorem own_sa (T : Tab) (j : Nat) {z : Nat} (hz : z < 32) : Own T j (Tab.sa j + z) := Or.inl ⟨by omega, by omega⟩

/-- Node `j` without the words 1 to 3 of its state. -/
theorem NodeL.frM (hT : TabOK T) {s t : MachineState} {j rd : Nat} {es : List PEnt} (hj : T.Nd j)
    (h : ∀ a, Own T j a → ¬ (Tab.sa j + 8 ≤ a ∧ a < Tab.sa j + 32) → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)) (hN : NodeL T s j rd es) : NodeL T t j rd es :=
  hN.congr (h _ (own_sa T j (z := 0) (by omega)) (by omega)) (own_eb hj hN.room h hT) (own_lb hj h hT)
theorem NodeK.frM (hT : TabOK T) {s t : MachineState} {j rd : Nat} {es : List PEnt} (hj : T.Nd j)
    (h : ∀ a, Own T j a → ¬ (Tab.sa j + 8 ≤ a ∧ a < Tab.sa j + 32) → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)) (hN : NodeK T s j rd es) : NodeK T t j rd es :=
  hN.congr (h _ (own_sa T j (z := 0) (by omega)) (by omega)) (own_eb hj hN.room h hT) (own_lb hj h hT)

theorem KV.fr (hT : TabOK T) {i nl nr st : Nat} {X Y : List PEnt} {s0 s t : MachineState} (h1 : 1 ≤ i) (h2 : i < T.tip0) (h : KV T i nl nr X Y s0 s st)
    (hm : ∀ j, j = 2 * i ∨ j = 2 * i + 1 → ∀ a, Own T j a → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)) : KV T i nl nr X Y s0 t st := by
  have n1 : T.Nd (2 * i) := ⟨by omega, by omega⟩
  have n2 : T.Nd (2 * i + 1) := ⟨by omega, by omega⟩
  have g1 := hm _ (Or.inl rfl)
  have g2 := hm _ (Or.inr rfl)
  exact ⟨(g1 _ (own_sa T _ (by omega))).trans h.cl, (g2 _ (own_sa T _ (by omega))).trans h.cr, h.kl.frM hT n1 fun a ha _ => g1 a ha, h.kr.frM hT n2 fun a ha _ => g2 a ha,
    fun k hk => (fld_congr (own_eb n1 h.kl.room (fun a ha _ => g1 a ha) hT) hk).trans (h.ul k hk), fun k hk => (fld_congr (own_eb n2 h.kr.room (fun a ha _ => g2 a ha) hT) hk).trans (h.ur k hk)⟩

theorem mr_trans {i : Nat} {s0 s t : MachineState} {rs : List (Nat × Nat)} (h : MemEqOutside (MR T i) s0 s) (h' : MemEqOutside rs s t) (hr : ∀ r ∈ rs, ∃ r' ∈ MR T i, r'.1 ≤ r.1 ∧ r.2 ≤ r'.2) :
    MemEqOutside (MR T i) s0 t := fun a ha => (h' a fun r hm => by
  obtain ⟨r', h1, h2, h3⟩ := hr r hm
  have := ha r' h1
  omega).trans (h a ha)

/-- Registers that the rounds keep. -/
abbrev KM : List Reg := [.x2, .x18, .x19, .x20, .x21, .x22, .x23, .x8, .x9, .x24, .x25]

/-- Only temporary registers changed. -/
theorem MV.tmp {i rd nl nr st : Nat} {X Y es : List PEnt} {q : List (Nat × Nat)} {s0 s t : MachineState} (hT : TabOK T) (hi : T.Nd i) (h2 : i < T.tip0) (h : MV T i rd nl nr X Y s0 s es st q)
    {cl : List Reg} (hr : RegsPreserved cl s t) (k1 : ∀ r ∈ cl, r ∈ allClob) (k2 : ∀ r ∈ KM, r ∉ cl) (hm : ∀ a, t.getMem a = s.getMem a) : MV T i rd nl nr X Y s0 t es st q := by
  have g : ∀ r ∈ KM, t.getReg r = s.getReg r := fun r hx => hr r (k2 r hx)
  refine ⟨Env.frameB hT h.env (fun r hx => g r (by revert r; decide)) fun _ _ _ _ => hm _, ⟨⟨(g _ (by decide)).trans h.at_.1.1, (g _ (by decide)).trans h.at_.1.2⟩, (g _ (by decide)).trans h.at_.2.1, (g _ (by decide)).trans h.at_.2.2⟩,
    fun r hx => (hr r fun c => hx (k1 r c)).trans (h.regs r hx), fun a ha => (hm a).trans (h.mem a ha), h.node.frM hT hi fun _ _ _ => hm _, (hm _).trans h.wst, waitB hm h.wait, h.mi,
    h.kv.fr hT (by have := hi.1; omega) h2 fun _ _ _ _ => hm _⟩

/-! ### An entry -/

/-- `m2_pair` (164) to `m2_more`. -/
theorem ask_step {I : SimImpl M} (joinHash : JoinHashAtI I image b T 53) (plain : Signer.Plain c) {dead : Prop} (hb : BatchAt image b patch dead) (hT : TabOK T) (hM : TabM M T) {i rd nl nr st k x : Nat} {l r : PSt} {es : List PEnt} {p : Nat × Nat} {q : List (Nat × Nat)} {s0 s : MachineState} (hi : T.Nd i) (h2 : i < T.tip0)
    (hq : IsAsk (c.ask k x 0) (T.hdJ i) T.x2) (hl : nl ≤ l.es.length) (hr : nr ≤ r.es.length) (h : MV T i rd nl nr l.es r.es s0 s es st (p :: q)) (hn : es.length < T.cap i) (hpc : s.pc = ad b 164) :
    AmtI I image s (askP c k x l r p) 120 fun t e _ m => m = 1 ∧ ixs e = p ∧ t.pc = ad b 140 ∧ MV T i rd nl nr l.es r.es s0 t (es ++ [e]) st q := by
  unfold Signer.Plain at plain
  simp only [askP, plain, pure_bind]
  have hMem : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨F8, F0, F1⟩ := hT.F
  have t2 := hT.tip0.2
  have i2 := hi.1
  have n1 : T.Nd (2 * i) := ⟨by omega, by omega⟩
  have n2 : T.Nd (2 * i + 1) := ⟨by omega, by omega⟩
  have cl := hT.cap _ n1
  have cr := hT.cap _ n2
  have ci := hT.cap _ hi
  have el := hT.eb _ n1
  have er := hT.eb _ n2
  have ei := hT.eb _ hi
  have ll := h.kv.kl.room
  have lr := h.kv.kr.room
  have rm : T.room i = 2 * T.cap i := if_pos h2
  have hsa : Tab.sa i + 32 ≤ 0x190000 ∧ 0x110000 ≤ Tab.sa i := by unfold Tab.sa; omega
  have rng : ∀ r' ∈ p :: q, r'.1 < T.room (2 * i) ∧ r'.2 < T.room (2 * i + 1) := fun r' hr' => by
    have := h.mi.rng r' (List.mem_append_right _ hr'); omega
  have pr := h.mi.rng p (List.mem_append_right _ List.mem_cons_self)
  have hat := h.at_
  -- ms_pair
  obtain ⟨s1, r1, q1, ra1, g1, m1⟩ := callB (M := M) hb 164 573 0x664000ef#32 _ rfl rfl (by decide) s hpc
  obtain ⟨s2, ⟨k2, y2, l2, l2', r2⟩, x10, x11, q2, g2, m2⟩ := shared_pair_specM hb.toSrCold hT hM s1 i st p q q1 (by omega) h2 ((g1 _ (by decide)).trans hat.2.1) ((m1 _).trans h.wst) (waitB m1 h.wait)
  rw [ra1, adEven1 hb.search] at q2
  have G2 : RegsPreserved [.x1, .x5, .x6, .x10, .x11] s s2 := g1.trans g2 (by decide) (by decide)
  have M2 : ∀ a, s2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  -- ms_next_pair
  obtain ⟨s4, r4, q4, ra4, g4, m4⟩ := callB (M := M) hb 165 583 0x688000ef#32 _ rfl rfl (by decide) s2 q2
  have G4 : RegsPreserved [.x1, .x5, .x6, .x10, .x11] s s4 := G2.trans g4 (fun _ h => h) (by decide)
  have M4 : ∀ a, s4.getMem a = s.getMem a := fun a => (m4 a).trans (M2 a)
  have E4 : Env T s4 := Env.frameB hT h.env (fun r hr => G4 r (by revert r; decide)) fun a _ _ _ => M4 _
  obtain ⟨s5, ⟨k5, y5, l5, l5', r5⟩, q5, ra5, a10, a11, W5, f1, f2, g5, m5⟩ := Z.next_qM hb.toSrCold hT hM s4 i st p q q4 E4 (by omega) h2
    ⟨(G4 _ (by decide)).trans hat.1.1, (G4 _ (by decide)).trans hat.1.2⟩ ((G4 _ (by decide)).trans hat.2.1) ((M4 _).trans h.wst) (waitB M4 h.wait) (rng p List.mem_cons_self).1 (rng p List.mem_cons_self).2
    ((g4 _ (by decide)).trans x10) ((g4 _ (by decide)).trans x11)
  have G5 : RegsPreserved [.x1, .x5, .x6, .x10, .x11, .x28, .x29] s s5 := G4.trans g5 (by decide) (fun _ h => h)
  have S5 : ∀ a < MEMORY_BYTES, ¬ Scr T a → ¬ (Tab.sa i + 24 ≤ a ∧ a < Tab.sa i + 32) → s5.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha h h' =>
    (outB m5 ha (by unfold Scr at h; simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩)).trans (M4 _)
  have E5 : Env T s5 := Env.frameB hT h.env (fun r hr => G5 r (by revert r; decide)) fun a ha h h' => S5 a ha h (by omega)
  have val : ∀ {e0 : Nat} {es : List PEnt} {j : Nat}, 0x190000 ≤ e0 → e0 + 24 * j + 24 ≤ srTabLo → j < es.length → EntsAt s e0 es → Val s5 (e0 + 24 * j) (es.getD j default).v :=
    fun {e0 es j} h1 h2 h3 h => by
      obtain ⟨⟨z1, z2, z3⟩, _⟩ := h j h3
      exact ⟨(S5 _ (by omega) (by unfold Scr; omega) (by omega)).trans z1, (S5 _ (by omega) (by unfold Scr; omega) (by omega)).trans z2, z3⟩
  have H := joinHash hT hM s5 q5 E5 hi (log2_lt hT hi) ⟨(G5 _ (by decide)).trans hat.1.1, (G5 _ (by decide)).trans hat.1.2⟩ hq a10 a11
    (by omega) (by omega)
    ⟨hM.okLo (by omega) (by omega), hM.okLo (by omega) (by omega)⟩
    ⟨hM.okLo (by omega) (by omega), hM.okLo (by omega) (by omega)⟩
    (val el.2.2.1 (by omega) (by omega) h.kv.kl.ents) (val er.2.2.1 (by omega) (by omega) h.kv.kr.ents)
  have big := (MSteps.trans (MSteps.trans (r1.trans r2) r4) r5)
  refine AmtI.steps (k1 := 45) (K := 75) big (by omega) (by omega) ?_
  refine AmtI.bind H (by decide) ?_
  rintro t a k' m hk' ⟨hm, pt, b10, b11, _, gt, mt⟩
  rw [ra5, adEven1 hb.search] at pt
  have Mt : ∀ a < MEMORY_BYTES, ¬ ((0x1000 ≤ a ∧ a < 0x1060) ∨ (T.F + 120 ≤ a ∧ a < T.F + 128)) → t.getMem (BitVec.ofNat 64 a) = s5.getMem (BitVec.ofNat 64 a) := fun a ha h =>
    outB mt ha (by simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩)
  obtain ⟨t', ⟨k7, y7, l7, l7', r7⟩, q7, ra7, c12, g7, m7⟩ := shared_next_endM hb.toSrCold hT hM t _ pt ((gt _ (by decide)).trans E5.sp) ((Mt _ (by omega) (by omega)).trans f2)
  rw [ra4, adEven1 hb.search] at q7
  -- ms_append
  obtain ⟨u, r8, q8, ra8, g8, m8⟩ := callB (M := M) hb 166 420 0x3f8000ef#32 _ rfl rfl (by decide) t' q7
  have Gu : RegsPreserved ([.x1, .x28, .x29] ++ batchHashRegs) s u := fun r hr => by
    have key : ∀ x ∈ [Reg.x1] ++ [Reg.x1, .x12] ++ batchHashRegs ++ [.x1, .x5, .x6, .x10, .x11, .x28, .x29], x ∈ [Reg.x1, .x28, .x29] ++ batchHashRegs := by decide
    have hr : r ∉ [Reg.x1] ++ [Reg.x1, .x12] ++ batchHashRegs ++ [.x1, .x5, .x6, .x10, .x11, .x28, .x29] := fun h => hr (key r h)
    rw [List.mem_append, List.mem_append, List.mem_append, not_or, not_or, not_or] at hr
    rw [g8 r hr.1.1.1, g7 r hr.1.1.2, gt r hr.1.2, G5 r hr.2]
  have Mu : ∀ a, u.getMem a = t.getMem a := fun a => (m8 a).trans (m7 a)
  have Su : ∀ a < MEMORY_BYTES, ¬ Scr T a → ¬ (Tab.sa i + 24 ≤ a ∧ a < Tab.sa i + 32) → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha h h' =>
    (Mu _).trans ((Mt a ha (by unfold Scr at h; omega)).trans (S5 a ha h h'))
  have scr : ∀ {j a : Nat}, j < 2 * T.tip0 → Own T j a → a < MEMORY_BYTES ∧ ¬ Scr T a := fun hj ha => by have := Own.rangeB hT hj ha; unfold Scr; omega
  have Eu : Env T u := Env.frameB hT h.env (fun r hr => Gu r (by revert r; decide)) fun a ha h h' => Su a ha h (by omega)
  have Nu : NodeL T u i rd es := h.node.frM hT hi fun a ha hx => Su a (scr hi.2 ha).1 (scr hi.2 ha).2 (by omega)
  have Wu : WaitAt T u i st q := W5.frameZ (nl := 2 ^ 16) (nr := 2 ^ 16) (fun r' hr' => by have := rng r' (List.mem_cons_of_mem _ hr'); omega) (fun a h1 h2 => (Mu _).trans (Mt a (by omega) (by omega)))
    (fun j hj => (Mu _).trans (Mt _ (by omega) (by omega))) (fun j hj => (Mu _).trans (Mt _ (by omega) (by omega)))
  obtain ⟨v, ⟨k9, y9, l9, l9', r9⟩, A9, -, N9, R9⟩ := shared_append_specM hb.toSrCold hT hM u i rd es ⟨merkleNodeOf a, p.1, p.2, 0⟩ q8 Eu hi
    ⟨⟨(Gu _ (by decide)).trans hat.1.1, (Gu _ (by decide)).trans hat.1.2⟩, (Gu _ (by decide)).trans hat.2.1, (Gu _ (by decide)).trans hat.2.2⟩ Nu (by omega)
    ((g8 _ (by decide)).trans ((g7 _ (by decide)).trans b10)) ((g8 _ (by decide)).trans ((g7 _ (by decide)).trans b11)) (merkle_hiBit_zero (inMerkle_merkleNodeOf a))
    ((g8 _ (by decide)).trans (c12.trans ((Mt _ (by omega) (by omega)).trans f1))) (by dsimp only; omega) (by dsimp only; omega)
  obtain ⟨q9, g9, m9⟩ := R9
  rw [ra8, adEven1 hb.search] at q9
  obtain ⟨w, z1, m10⟩ := u167 (M := M) hb.search v q9
  refine (AmtI.steps (I := I) (k1 := 22) (K := 0) (((r7.trans r8).trans r9).trans z1.run) (by omega) (by omega) (AmtI.pure ?_)).mono (by omega) fun _ _ _ _ _ h => h
  have Gw : RegsPreserved ([Reg.x1, .x28, .x29, .x13, .x25] ++ batchHashRegs) s w := fun r hr => by
    have key : ∀ x ∈ [Reg.x5, .x6, .x13, .x25] ++ ([.x1, .x28, .x29] ++ batchHashRegs), x ∈ [Reg.x1, .x28, .x29, .x13, .x25] ++ batchHashRegs := by decide
    have hr : r ∉ [Reg.x5, .x6, .x13, .x25] ++ ([.x1, .x28, .x29] ++ batchHashRegs) := fun h => hr (key r h)
    rw [List.mem_append, not_or] at hr
    rw [z1.regs r List.not_mem_nil, g9 r hr.1, Gu r hr.2]
  have keepW : ∀ r, w.getReg r = v.getReg r := fun r => z1.regs r List.not_mem_nil
  -- memory of `append`
  have Sw : ∀ a < MEMORY_BYTES, ¬ (T.eb i ≤ a ∧ a < T.eb i + 24 * T.room i) → ¬ (Tab.sa i ≤ a ∧ a < Tab.sa i + 8) → w.getMem (BitVec.ofNat 64 a) = u.getMem (BitVec.ofNat 64 a) := fun a ha h h' =>
    (m10 _).trans (outB m9 ha (by simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩))
  have kid : ∀ j, j = 2 * i ∨ j = 2 * i + 1 → ∀ a, Own T j a → w.getMem (BitVec.ofNat 64 a) = u.getMem (BitVec.ofNat 64 a) ∧ u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun j hj a ha => by
    have no : ¬ Own T i a := fun c => by have := hT.sep i j a (by omega) (by omega) (by omega) (by omega) c ha; omega
    have hs := scr (by omega) ha
    exact ⟨Sw a hs.1 (fun c => no (Or.inr ⟨hi, Or.inl c⟩)) (fun c => no (Or.inl ⟨by omega, by omega⟩)), Su a hs.1 hs.2 fun c => no (Or.inl ⟨by omega, by omega⟩)⟩
  refine ⟨by omega, rfl, z1.pc, ?_⟩
  have memU : MemEqOutside (MR T i) s0 w := by
    refine mr_trans (mr_trans (mr_trans (mr_trans h.mem (fun a _ => M4 a : MemEqOutside [] s s4) (by simp)) m5 ?_) mt ?_) (rs := [(T.eb i + 24 * es.length, T.eb i + 24 * es.length + 24), (Tab.sa i, Tab.sa i + 8)])
      (fun a ha => (m10 a).trans ((m9 a ha).trans (Mu a))) ?_
    · intro r' hr'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · exact ⟨(T.F + 112, T.F + 144), by simp, by dsimp only; omega, by dsimp only; omega⟩
      · exact ⟨(Tab.sa i, Tab.sa i + 32), by simp, by dsimp only; omega, by dsimp only; omega⟩
    · intro r' hr'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · exact ⟨(0x1000, 0x1060), by simp, by dsimp only; omega, by dsimp only; omega⟩
      · exact ⟨(T.F + 112, T.F + 144), by simp, by dsimp only; omega, by dsimp only; omega⟩
    · intro r' hr'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · exact ⟨(T.eb i, T.eb i + 24 * T.room i), by simp, by dsimp only; omega, by dsimp only; omega⟩
      · exact ⟨(Tab.sa i, Tab.sa i + 32), by simp, by dsimp only; omega, by dsimp only; omega⟩
  refine ⟨Env.frameB hT Eu (fun r hr => (keepW r).trans (g9 r (by revert r; decide))) fun a ha h h' => Sw a ha (by omega) (by omega), ?_, fun r hr => (Gw r fun h => hr ((by decide : ∀ x ∈ [Reg.x1, .x28, .x29, .x13, .x25] ++ batchHashRegs, x ∈ allClob) r h)).trans (h.regs r hr),
    memU, N9.frM hT hi fun _ _ _ => m10 _, (Sw _ (by omega) (by omega) (by omega)).trans ((Su _ (by omega) (by unfold Scr; omega) (by omega)).trans h.wst), ?_, h.mi.ask hn rfl,
    h.kv.fr hT (by omega) h2 fun j hj a ha => (kid j hj a ha).1.trans (kid j hj a ha).2⟩
  · rw [List.length_append]
    exact ⟨⟨(keepW _).trans A9.1.1, (keepW _).trans A9.1.2⟩, (keepW _).trans A9.2.1, (keepW _).trans A9.2.2⟩
  · exact Wu.frameZ (nl := T.room (2 * i)) (nr := T.room (2 * i + 1)) (fun r' hr' => rng r' (List.mem_cons_of_mem _ hr')) (fun a h1 h2 => Sw a (by omega) (by omega) (by omega))
      (fun j hj => (kid _ (Or.inl rfl) _ (Or.inr ⟨n1, Or.inl ⟨by omega, by omega⟩⟩)).1) (fun j hj => (kid _ (Or.inr rfl) _ (Or.inr ⟨n2, Or.inl ⟨by omega, by omega⟩⟩)).1)

/-! ### A half-step -/

/-- `m2_read` (159) to `m2_more`: child `C` (entries `E`, the next one is `j`), sibling `D` (entries `G`). -/
theorem read_core {dead : Prop} (hb : BatchAt image b patch dead) (hT : TabOK T) (hM : TabM M T) (hdead : T.tip0 ≠ 412 → dead) {i rd st j rg : Nat} {es E G : List PEnt} {s : MachineState} (hi : T.Nd i) (h2 : i < T.tip0) (env : Env T s) (hat : AtS T s i es.length)
    (node : NodeL T s i rd es) (wst : s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 st) (x10 : s.getReg .x10 = BitVec.ofNat 64 j) (x6 : s.getReg .x6 = BitVec.ofNat 64 (st % 2))
    (kc : NodeK T s (2 * i + st % 2) j E) (hj : j < E.length) (kd : NodeK T s (2 * i + (st + 1) % 2) rg G) (hpc : s.pc = ad b 159) :
    ∃ t, RunM M image s t 114 ∧ t.pc = ad b 140 ∧ Env T t ∧ AtS T t i es.length ∧ RegsPreserved allClob s t ∧ NodeL T t i rd es ∧ t.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 (st + 1) ∧
      WaitAt T t i (st + 1) ((inB (T.bt (2 * i + st % 2)) G (List.range rg) ((E.getD j default).v.toNat % 2 ^ T.bt (2 * i + st % 2))).map fun k => if st % 2 = 0 then (j, k) else (k, j)) ∧
      NodeK T t (2 * i + st % 2) (j + 1) E ∧ SameF 48 s t (T.eb (2 * i + st % 2)) E.length ∧ NodeK T t (2 * i + (st + 1) % 2) rg G ∧ SameF 48 s t (T.eb (2 * i + (st + 1) % 2)) G.length ∧
      t.getMem (BitVec.ofNat 64 (Tab.sa (2 * i) + 8)) = s.getMem (BitVec.ofNat 64 (Tab.sa (2 * i) + 8)) ∧
      t.getMem (BitVec.ofNat 64 (Tab.sa (2 * i + 1) + 8)) = s.getMem (BitVec.ofNat 64 (Tab.sa (2 * i + 1) + 8)) ∧
      MemEqOutside [(T.F + 112, T.F + 144), (T.eb (2 * i + st % 2), T.eb (2 * i + st % 2) + 24 * T.room (2 * i + st % 2)),
        (T.lb (2 * i + st % 2), T.lb (2 * i + st % 2) + 8 * 2 ^ T.bt (2 * i + st % 2)), (Tab.sa i, Tab.sa i + 32)] s t := by
  have hMem : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨F8, F0, F1⟩ := hT.F
  have t2 := hT.tip0.2
  have i2 := hi.1
  obtain ⟨nc, nd, -, -, -, -, -⟩ := sib hT (by omega : 1 ≤ i) h2 st
  have m1 := Nat.mod_lt st (by omega : 0 < 2)
  have ec := hT.eb _ nc
  have lc := hT.lb _ nc
  have hsa : ∀ j, Tab.sa j = 0x110000 + 32 * j := fun _ => rfl
  obtain ⟨s1, r1, y8, y9, m1'⟩ := u159 (M := M) hb.search s hpc
  obtain ⟨s2, r2, q2, ra2, g2, m2⟩ := callB (M := M) hb 162 601 0x6dc000ef#32 _ rfl rfl (by decide) s1 r1.pc
  have G2 : RegsPreserved [.x1, .x8, .x9] s s2 := r1.regs.trans g2 (by decide) (by decide)
  have M2 : ∀ a, s2.getMem a = s.getMem a := fun a => (m2 a).trans (m1' a)
  have E2 : Env T s2 := Env.frameB hT env (fun r hr => G2 r (by revert r; decide)) fun a _ _ _ => M2 _
  have A2 : AtN T s2 (2 * i + st % 2) := by
    refine ⟨?_, ?_⟩
    · rw [g2 _ (by decide), y8, hat.1.1, x6, shl1, ad8]
    · rw [g2 _ (by decide), y9, hat.1.2, row_kid (by omega) m1]; exact ad8 _ 64
  obtain ⟨t, ⟨k3, l3, a3, b3, r3⟩, A3, K3, U3, D3, -, w3, W3, p3, g3, m3⟩ := shared_read_specBM hb.toSrCold hT hM hdead s2 i _ _ st j rg es.length E G q2 E2 (by omega) h2 rfl rfl A2 ((G2 _ (by decide)).trans x10)
    ((M2 _).trans node.cnt) ((M2 _).trans wst) (kc.frM hT nc fun _ _ _ => M2 _) hj (kd.frM hT nd fun _ _ _ => M2 _)
  rw [ra2, adEven1 hb.search] at p3
  obtain ⟨u, z, m4⟩ := u163 (M := M) hb.search t p3
  have kr := kc.room
  have keep : ∀ r, u.getReg r = t.getReg r := fun r => z.regs r List.not_mem_nil
  have Mu : ∀ a < MEMORY_BYTES, ¬ Scr T a → ¬ (T.eb (2 * i + st % 2) ≤ a ∧ a < T.eb (2 * i + st % 2) + 24 * T.room (2 * i + st % 2)) →
      ¬ (T.lb (2 * i + st % 2) ≤ a ∧ a < T.lb (2 * i + st % 2) + 8 * 2 ^ T.bt (2 * i + st % 2)) → ¬ (Tab.sa i + 8 ≤ a ∧ a < Tab.sa i + 32) →
      u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha h1 h2 h3 h4 =>
    (m4 _).trans ((outB m3 ha (by unfold Scr at h1; simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, by omega, by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩)).trans (M2 _))
  have scr : ∀ {j a : Nat}, j < 2 * T.tip0 → Own T j a → a < MEMORY_BYTES ∧ ¬ Scr T a := fun hj ha => by have := Own.rangeB hT hj ha; unfold Scr; omega
  have oth : ∀ n, 1 ≤ n → n < 2 * T.tip0 → n ≠ 2 * i + st % 2 → ∀ a, Own T n a → ¬ (Tab.sa i + 8 ≤ a ∧ a < Tab.sa i + 32) → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun n h1 h3 h4 a ha h5 => by
    have no : ¬ Own T (2 * i + st % 2) a := fun c => h4 (hT.sep _ _ a h1 h3 (by omega) nc.2 ha c)
    exact Mu a (scr h3 ha).1 (scr h3 ha).2 (fun c => no (Or.inr ⟨nc, Or.inl c⟩)) (fun c => no (Or.inr ⟨nc, Or.inr (Or.inl c)⟩)) h5
  refine ⟨u, ⟨_, _, ?_, ?_, ((r1.run.trans r2).trans r3).trans z.run⟩, z.pc, ?_, ⟨⟨(keep _).trans A3.1.1, (keep _).trans A3.1.2⟩, (keep _).trans A3.2.1, (keep _).trans A3.2.2⟩, ?_,
    node.frM hT hi (oth i (by omega) hi.2 (by omega)), (m4 _).trans w3, waitB m4 W3, K3.frM hT nc fun _ _ _ => m4 _, ?_, D3.frM hT nd fun _ _ _ => m4 _, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · exact Env.frameB hT env (fun r hr => (keep r).trans ((g3 r (by revert r; decide)).trans (G2 r (by revert r; decide)))) fun a ha h h' => Mu a ha h (by omega) (by omega) (by rw [hsa]; omega)
  · intro r hr
    rw [keep, g3 r fun h => hr ((by decide : ∀ x ∈ [Reg.x5, .x6, .x7, .x8, .x9, .x10, .x13, .x14, .x15, .x24, .x25, .x28, .x29, .x30, .x31], x ∈ allClob) r h),
      G2 r fun h => hr ((by decide : ∀ x ∈ [Reg.x1, .x8, .x9], x ∈ allClob) r h)]
  · intro k hk
    have a := U3 k hk
    unfold fld lw at a ⊢
    rw [m4, a, M2]
  · intro k hk
    refine fld_congr (own_eb nd kd.room (fun a ha _ => oth _ (by omega) nd.2 (by omega) a ha fun c => ?_) hT) hk
    have := hT.sep i _ a (by omega) hi.2 (by omega) nd.2 (Or.inl ⟨by omega, by omega⟩) ha
    omega
  · exact Mu _ (by rw [hsa]; omega) (by unfold Scr; rw [hsa]; omega) (by rw [hsa]; omega) (by rw [hsa]; omega) (by rw [hsa, hsa]; omega)
  · exact Mu _ (by rw [hsa]; omega) (by unfold Scr; rw [hsa]; omega) (by rw [hsa]; omega) (by rw [hsa]; omega) (by rw [hsa, hsa]; omega)
  · intro a ha
    simp only [List.forall_mem_cons] at ha
    rw [m4, m3 a (by simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, by omega, by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩), M2]

/-- `m2_side` with an entry left: a half-step of `moreP`. -/
theorem read_step {dead : Prop} (hb : BatchAt image b patch dead) (hT : TabOK T) (hM : TabM M T) (hdead : T.tip0 ≠ 412 → dead) {i rd nl nr st : Nat} {X Y es : List PEnt} {s0 s : MachineState} (hi : T.Nd i) (h2 : i < T.tip0) (hl : nl ≤ X.length) (hr : nr ≤ Y.length)
    (h : MV T i rd nl nr X Y s0 s es st []) (x10 : s.getReg .x10 = BitVec.ofNat 64 (st / 2)) (x6 : s.getReg .x6 = BitVec.ofNat 64 (st % 2)) (hlt : st / 2 < if st % 2 = 0 then nl else nr) (hpc : s.pc = ad b 159) :
    ∃ t, RunM M image s t 114 ∧ t.pc = ad b 140 ∧ MV T i rd nl nr X Y s0 t es (st + 1) (newP (T.bt (2 * i)) (X.take nl) (Y.take nr) st) := by
  have F0 := hT.F
  have i2 := hi.1
  have a1 : (X.take nl).length = nl := by rw [List.length_take]; omega
  have a2 : (Y.take nr).length = nr := by rw [List.length_take]; omega
  have mi : MoreI (T.cap i) nl nr es (st + 1) (newP (T.bt (2 * i)) (X.take nl) (Y.take nr) st) := by
    have := MoreI.read (b := T.bt (2 * i)) (X := X.take nl) (Y := Y.take nr) (n := T.cap i) (es := es) (s := st) (by rw [a1, a2]; exact h.mi)
    rwa [a1, a2] at this
  have kv := h.kv
  rcases Nat.mod_two_eq_zero_or_one st with c | c
  · have d : (st + 1) % 2 = 1 := by omega
    rw [if_pos c] at hlt
    obtain ⟨t, r1, p1, e1, A1, g1, N1, w1, W1, K1, U1, D1, V1, c1, c2, m1⟩ := read_core hb hT hM hdead (j := st / 2) (rg := min (st / 2) nr) (E := X) (G := Y) hi h2 h.env h.at_ h.node h.wst x10 x6
      (by rw [c]; have := kv.kl; rwa [show min ((st + 1) / 2) nl = st / 2 by omega] at this) (by omega) (by rw [d]; exact kv.kr) hpc
    rw [c] at W1 K1 U1 m1
    rw [d] at D1 V1
    refine ⟨t, r1, p1, e1, A1, fun r hx => (g1 r hx).trans (h.regs r hx), mr_trans h.mem m1 ?_, N1, w1, ?_, mi, c1.trans kv.cl, c2.trans kv.cr, ?_, ?_, fun k hk => (U1 k hk).trans (kv.ul k hk),
      fun k hk => (V1 k hk).trans (kv.ur k hk)⟩
    · intro r hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> exact ⟨_, by simp, le_rfl, le_rfl⟩
    · rw [newP_read hl hr (by rw [if_pos c]; exact hlt)]
      simp only [if_pos c] at W1 ⊢
      exact W1
    · rw [show min ((st + 1 + 1) / 2) nl = st / 2 + 1 by omega]; exact K1
    · rw [show min ((st + 1) / 2) nr = min (st / 2) nr by omega]; exact D1
  · have d : (st + 1) % 2 = 0 := by omega
    have c' : ¬ st % 2 = 0 := by omega
    rw [if_neg c'] at hlt
    obtain ⟨t, r1, p1, e1, A1, g1, N1, w1, W1, K1, U1, D1, V1, c1, c2, m1⟩ := read_core hb hT hM hdead (j := st / 2) (rg := min ((st + 1) / 2) nl) (E := Y) (G := X) hi h2 h.env h.at_ h.node h.wst x10 x6
      (by rw [c]; have := kv.kr; rwa [show min (st / 2) nr = st / 2 by omega] at this) (by omega) (by rw [d]; exact kv.kl) hpc
    have eb : T.bt (2 * i + 1) = T.bt (2 * i) := by have := (sib hT (by omega : 1 ≤ i) h2 0).2.2.2.1; simpa using this
    rw [c] at W1 K1 U1 m1
    rw [d] at D1 V1
    refine ⟨t, r1, p1, e1, A1, fun r hx => (g1 r hx).trans (h.regs r hx), mr_trans h.mem m1 ?_, N1, w1, ?_, mi, c1.trans kv.cl, c2.trans kv.cr, ?_, ?_, fun k hk => (V1 k hk).trans (kv.ul k hk),
      fun k hk => (U1 k hk).trans (kv.ur k hk)⟩
    · intro r hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> exact ⟨_, by simp, le_rfl, le_rfl⟩
    · rw [newP_read hl hr (by rw [if_neg c']; exact hlt)]
      rw [eb, show (st + 1) / 2 = st / 2 + 1 by omega] at W1
      simp only [if_neg c'] at W1 ⊢
      simpa only [one_ne_zero, if_false] using W1
    · rw [show min ((st + 1 + 1) / 2) nl = min ((st + 1) / 2) nl by omega]; exact D1
    · rw [show min ((st + 1) / 2) nr = st / 2 + 1 by omega]; exact K1

/-- `m2_side` (156) with the list at its end: the half-step only counts. -/
theorem skip_step {dead : Prop} (hb : BatchAt image b patch dead) (hT : TabOK T) (hM : TabM M T) {i rd nl nr st : Nat} {X Y es : List PEnt} {s0 s : MachineState} (hi : T.Nd i) (h2 : i < T.tip0)
    (h : MV T i rd nl nr X Y s0 s es st []) (x5 : s.getReg .x5 = BitVec.ofNat 64 st) (hge : ¬ st / 2 < if st % 2 = 0 then nl else nr) (hpc : s.pc = ad b 156) :
    ∃ t, RunM M image s t 3 ∧ t.pc = ad b 140 ∧ MV T i rd nl nr X Y s0 t es (st + 1) [] := by
  have hMem : MEMORY_BYTES = 2 ^ 24 := rfl
  have F0 := hT.F
  have i2 := hi.1
  have t2 := hT.tip0.2
  have hsa : Tab.sa i = 0x110000 + 32 * i := rfl
  have e8 : s.getReg .x24 + 8#64 = BitVec.ofNat 64 (Tab.sa i + 8) := by rw [h.at_.2.1]; exact ad8 _ 8
  obtain ⟨t, r1, -, m1⟩ := u156 (M := M) hb.search s hpc (by rw [e8]; exact hM.okLo (by omega) (by omega))
  rw [e8] at m1
  have Mt : ∀ a < MEMORY_BYTES, a ≠ Tab.sa i + 8 → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha hne => by rw [m1, if_neg (ne' (by omega) (by omega) hne)]
  have g : ∀ r ∈ KM, t.getReg r = s.getReg r := fun r hx => r1.regs r ((by decide : ∀ r ∈ KM, r ∉ [Reg.x5]) r hx)
  have kv : KV T i nl nr X Y s0 t st := h.kv.fr hT (by omega) h2 fun j hj a ha => Mt a (by have := Own.rangeB hT (by omega) ha; omega) fun c => by
    have := hT.sep i j a (by omega) hi.2 (by omega) (by omega) (Or.inl ⟨by omega, by omega⟩) ha; omega
  have hk : min ((st + 1 + 1) / 2) nl = min ((st + 1) / 2) nl ∧ min ((st + 1) / 2) nr = min (st / 2) nr := by split_ifs at hge <;> omega
  obtain ⟨e, ps, w0, w1, w2, -⟩ := h.wait
  have ps0 : ps = [] := by cases ps with | nil => rfl | cons => simp at w0
  subst ps0
  refine ⟨t, ⟨3, 3, le_rfl, le_rfl, r1.run⟩, r1.pc, Env.frameB hT h.env (fun r hx => g r (by revert r; decide)) fun a ha _ _ => Mt a ha (by omega),
    ⟨⟨(g _ (by decide)).trans h.at_.1.1, (g _ (by decide)).trans h.at_.1.2⟩, (g _ (by decide)).trans h.at_.2.1, (g _ (by decide)).trans h.at_.2.2⟩,
    fun r hx => (r1.regs r fun c => hx ((by decide : ∀ r ∈ [Reg.x5], r ∈ allClob) r c)).trans (h.regs r hx), mr_trans h.mem (rs := [(Tab.sa i + 8, Tab.sa i + 16)]) (fun a ha => ?_) ?_,
    h.node.frM hT hi fun a ha hx => Mt a (by have := Own.rangeB hT hi.2 ha; omega) (by omega), ?_, ⟨e, [], rfl, (Mt _ (by omega) (by omega)).trans w1, (Mt _ (by omega) (by omega)).trans w2, trivial⟩,
    ⟨h.mi.len, h.mi.nodup, fun p hp => by have := h.mi.rng p hp; omega⟩, ⟨kv.cl, kv.cr, by rw [hk.1]; exact kv.kl, by rw [hk.2]; exact kv.kr, kv.ul, kv.ur⟩⟩
  · rw [m1, if_neg]
    rintro rfl
    have := ha _ (List.mem_singleton.mpr rfl)
    rw [tn (by omega)] at this
    dsimp only at this
    omega
  · intro r hm
    rw [List.mem_singleton.mp hm]
    exact ⟨(Tab.sa i, Tab.sa i + 32), by simp, by dsimp only; omega, by dsimp only; omega⟩
  · rw [m1, if_pos rfl, x5]; exact ad8 _ 1

/-! ### The loop -/

/-- What `m2_full` gets. -/
def MQ (T : Tab) (b : Word) (i rd nl nr n0 : Nat) (X Y : List PEnt) (s0 u : MachineState) (F : List PEnt) (m : Nat) : Prop :=
  u.pc = ad b 168 ∧ F.length = n0 + m ∧ ∃ st q, MV T i rd nl nr X Y s0 u F st q

theorem more_loop {I : SimImpl M} {dead : Prop} (joinHash : JoinHashAtI I image b T 53) (plain : Signer.Plain c) (hb : BatchAt image b patch dead) (hT : TabOK T) (hM : TabM M T) (hdead : T.tip0 ≠ 412 → dead) {i rd nl nr k x : Nat} {l r : PSt} {s0 : MachineState} (hi : T.Nd i) (h2 : i < T.tip0) (hq : IsAsk (c.ask k x 0) (T.hdJ i) T.x2)
    (hl : nl ≤ l.es.length) (hr : nr ≤ r.es.length) : ∀ (f : Nat) (es : List PEnt) (st : Nat) (q : List (Nat × Nat)) (s : MachineState), left (T.cap i) nl nr es st ≤ f → st < 2 ^ 64 → s.pc = ad b 140 →
    MV T i rd nl nr l.es r.es s0 s es st q →
    AmtI I image s (moreP c (T.bt (2 * i)) (T.cap i) k x l r (l.es.take nl) (r.es.take nr) f es st q) (137 * (T.cap i - es.length) + 154 * (nl + nr - st) + 24)
      fun u F _ m => MQ T b i rd nl nr es.length l.es r.es s0 u F m := by
  have hMem : MEMORY_BYTES = 2 ^ 24 := rfl
  have F0 := hT.F
  have i2 := hi.1
  have t2 := hT.tip0.2
  have tb := hT.tb
  have hsa : ∀ j, Tab.sa j = 0x110000 + 32 * j := fun _ => rfl
  have ci := hT.cap i hi
  have rm : T.room i = 2 * T.cap i := if_pos h2
  have n1 : T.Nd (2 * i) := ⟨by omega, by omega⟩
  have n2 : T.Nd (2 * i + 1) := ⟨by omega, by omega⟩
  have c1 := hT.cap _ n1
  have c2 := hT.cap _ n2
  have a1 : (l.es.take nl).length = nl := by rw [List.length_take]; omega
  have a2 : (r.es.take nr).length = nr := by rw [List.length_take]; omega
  intro f
  induction f with
  | zero =>
    intro es st q s hf hs hpc h
    have hlen := h.mi.len
    unfold left at hf
    obtain ⟨t, r1, m1⟩ := u140 hb hT hM hdead hi s hpc h.env h.at_.1
    obtain ⟨n₁,k₁,l₁,b₁,exec1⟩ := r1.run
    have r1' := r1.pc
    rw [h.at_.2.2, tn (by omega), tn (by omega), if_neg (by omega)] at r1'
    exact (AmtI.steps (I := I) (k1 := 15) (K := 0) exec1 (l₁.trans b₁) b₁ (AmtI.pure ⟨r1', rfl, st, q, h.tmp hT hi h2 r1.regs (by decide) (by decide) m1⟩)).mono (by omega) fun _ _ _ _ _ h => h
  | succ f ih =>
    intro es st q s hf hs hpc h
    have hlen := h.mi.len
    unfold left at hf
    obtain ⟨t, r1, m1⟩ := u140 hb hT hM hdead hi s hpc h.env h.at_.1
    obtain ⟨n₁,k₁,l₁,b₁,exec1⟩ := r1.run
    have r1' := r1.pc
    have h1 := h.tmp hT hi h2 r1.regs (by decide) (by decide) m1
    rw [h.at_.2.2, tn (by omega), tn (by omega)] at r1'
    by_cases hn : T.cap i ≤ es.length
    · rw [show moreP c (T.bt (2 * i)) (T.cap i) k x l r (l.es.take nl) (r.es.take nr) (f + 1) es st q = pure es by cases q <;> rw [moreP, if_pos hn]]
      rw [if_neg (by omega)] at r1'
      exact (AmtI.steps (I := I) (k1 := 15) (K := 0) exec1 (l₁.trans b₁) b₁ (AmtI.pure ⟨r1', rfl, st, q, h1⟩)).mono (by omega) fun _ _ _ _ _ h => h
    rw [if_pos (by omega)] at r1'
    have e24 : t.getReg .x24 + 24#64 = BitVec.ofNat 64 (Tab.sa i + 24) := by rw [h1.at_.2.1]; exact ad8 _ 24
    have e8 : ∀ {v : MachineState}, v.getReg .x24 = BitVec.ofNat 64 (Tab.sa i) → v.getReg .x24 + 8#64 = BitVec.ofNat 64 (Tab.sa i + 8) := fun hv => by rw [hv]; exact ad8 _ 8
    have h24 := hsa i
    obtain ⟨u, r2, -, m2⟩ := u142 (M := M) hb.search t r1' (by rw [e24]; exact hM.okLo (by omega) (by omega))
    have r2' := r2.pc
    rw [e24] at r2'
    have h3 := h1.tmp hT hi h2 r2.regs (by decide) (by decide) m2
    cases q with
    | cons p q =>
      rw [moreP, if_neg hn]
      obtain ⟨e, j, ps, hp, -, -, w24, -, -⟩ := h1.wait.cons
      have pr := h.mi.rng p (List.mem_append_right _ List.mem_cons_self)
      have hj : j < 2 ^ 16 := by
        have q1 := h.kv.kl.room; have q2 := h.kv.kr.room
        rw [hp] at pr; split_ifs at pr <;> (dsimp only at pr; omega)
      rw [w24, if_neg (ne' (by omega) (by omega) (by omega) : BitVec.ofNat 64 (j + 1) ≠ BitVec.ofNat 64 0)] at r2'
      have H := ask_step (c := c) joinHash plain hb hT hM hi h2 hq hl hr h3 (by omega) r2'
      refine (AmtI.steps (I := I) (k1 := 17) (K := 137 * (T.cap i - es.length) + 154 * (nl + nr - st) + 7) (exec1.trans r2.run) (by omega) (by omega) ?_).mono (by omega) fun _ _ _ _ _ h => h
      refine AmtI.bind H (by omega) fun v e' k' m hk ⟨hm, _, pv, hv⟩ => ?_
      have ll : (es ++ [e']).length = es.length + 1 := by simp
      refine (ih (es ++ [e']) st q v (by unfold left; omega) hs pv hv).mono (by omega) fun y F _ m' _ ⟨z1, z2, z3⟩ => ⟨z1, by omega, z3⟩
    | nil =>
      obtain ⟨e, ps, w0, -, w24, -⟩ := h1.wait
      have ps0 : ps = [] := by cases ps with | nil => rfl | cons => simp at w0
      subst ps0
      rw [w24, if_pos (show BitVec.ofNat 64 (hd1 []) = 0#64 from rfl)] at r2'
      have row6 : u.getReg .x22 + u.getReg .x8 <<< 6 = BitVec.ofNat 64 (Tab.sa (2 * i)) := by
        rw [h3.env.s6, h3.at_.1.1, show BitVec.ofNat 64 i <<< 6 = BitVec.ofNat 64 (64 * i) from by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega, ad8]
        unfold Tab.sa; congr 1; ring
      have b8 : BitVec.ofNat 64 (Tab.sa (2 * i)) + 8#64 = BitVec.ofNat 64 (Tab.sa (2 * i) + 8) := ad8 _ 8
      have b40 : BitVec.ofNat 64 (Tab.sa (2 * i)) + 40#64 = BitVec.ofNat 64 (Tab.sa (2 * i + 1) + 8) := (ad8 _ 40).trans (by rw [hsa, hsa]; congr 1)
      have q1 := h.kv.kl.room
      have q2 := h.kv.kr.room
      have s1 := hsa (2 * i)
      have s2 := hsa (2 * i + 1)
      obtain ⟨v, r3, x5, -, x7, x28, -, m3⟩ := u144 (M := M) hb.search u r2' (by rw [row6, b40]; exact hM.okLo (by omega) (by omega)) (by rw [row6, b8]; exact hM.okLo (by omega) (by omega))
        (by rw [e8 h3.at_.2.1]; exact hM.okLo (by omega) (by omega))
      have r3' := r3.pc
      have h4 := h3.tmp hT hi h2 r3.regs (by decide) (by decide) m3
      rw [e8 h3.at_.2.1, h3.wst] at r3' x5
      rw [row6, b8, h3.kv.cl] at r3' x7
      rw [row6, b40, h3.kv.cr] at x28
      rw [b40, h3.kv.cr, ad8, tn (by omega : nl + nr ≤ _)] at r3'
      rw [moreP, if_neg hn, a1, a2]
      have tst : (BitVec.ofNat 64 st).toNat = st := by rw [BitVec.toNat_ofNat]; omega
      rw [tst] at r3'
      have R3 := (exec1.trans r2.run).trans r3.run
      by_cases hlt : st < nl + nr
      · rw [if_pos hlt] at r3' ⊢
        -- half-step
        obtain ⟨y, r4, x6, x10, m4⟩ := u151 (M := M) hb.search v r3'
        have h5 := h4.tmp hT hi h2 r4.regs (by decide) (by decide) m4
        have r4' := r4.pc
        rw [x5, and1] at r4' x6
        have x10' : y.getReg .x10 = BitVec.ofNat 64 (st / 2) := by
          rw [x10, x5]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ushiftRight, tst, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]; omega
        -- the length of the list to read
        have side : ∃ z, ∃ n ≤ 4, MSteps M image v n n z ∧ z.pc = ad b 155 ∧ RegsPreserved [.x6, .x7, .x10] v z ∧ (∀ a, z.getMem a = v.getMem a) ∧ z.getReg .x6 = y.getReg .x6 ∧ z.getReg .x10 = y.getReg .x10 ∧
            z.getReg .x7 = BitVec.ofNat 64 (if st % 2 = 0 then nl else nr) := by
          rcases Nat.mod_two_eq_zero_or_one st with o | o
          · rw [o, if_pos rfl] at r4'
            exact ⟨y, 3, by omega, r4.run, r4', fun r hx => r4.regs r fun h => hx ((by decide : ∀ r ∈ [Reg.x6, .x10], r ∈ [Reg.x6, .x7, .x10]) r h), m4, rfl, rfl, by rw [if_pos o, r4.regs _ (by decide), x7]⟩
          · rw [o, if_neg (by decide)] at r4'
            obtain ⟨z, r5, z7, m5⟩ := u154 (M := M) hb.search y r4'
            exact ⟨z, 4, le_rfl, r4.run.trans r5.run, r5.pc, r4.regs.trans r5.regs (by decide) (by decide), fun a => (m5 a).trans (m4 a), r5.regs _ (by decide), r5.regs _ (by decide),
              by rw [if_neg (by omega), z7, r4.regs _ (by decide), x28]⟩
        obtain ⟨z, n, hn4, r5, p5, g5, m5, z6, z10, z7⟩ := side
        obtain ⟨a, r6, m6⟩ := u155 (M := M) hb.search z p5
        have h6 := (h4.tmp hT hi h2 g5 (by decide) (by decide) m5).tmp hT hi h2 r6.regs (by decide) (by decide) m6
        have r6' := r6.pc
        have hside : (if st % 2 = 0 then nl else nr) ≤ MEMORY_BYTES := by split_ifs <;> omega
        rw [z10, x10', z7, tn (by omega), tn hside] at r6'
        have keep : ∀ r, a.getReg r = z.getReg r := fun r => r6.regs r List.not_mem_nil
        have fin : ∀ (K : Nat) (w : MachineState) (q' : List (Nat × Nat)), K ≤ 114 → RunM M image a w K → w.pc = ad b 140 → MV T i rd nl nr l.es r.es s0 w es (st + 1) q' →
            AmtI I image s (moreP c (T.bt (2 * i)) (T.cap i) k x l r (l.es.take nl) (r.es.take nr) f es (st + 1) q') (137 * (T.cap i - es.length) + 154 * (nl + nr - st) + 24)
              fun u F _ m => MQ T b i rd nl nr es.length l.es r.es s0 u F m := fun K w q' hK ⟨n', k', b1, b2, b3⟩ pw hw =>
          (AmtI.steps (I := I) (k1 := 143) (((R3.trans r5).trans r6.run).trans b3) (by omega) (by omega) (ih es (st + 1) q' w (by unfold left; omega) (by omega) pw hw)).mono (by omega) fun _ _ _ _ _ h => h
        by_cases hs' : st / 2 < if st % 2 = 0 then nl else nr
        · rw [if_pos hs'] at r6'
          obtain ⟨w, b1, b2, b3⟩ := read_step hb hT hM hdead hi h2 hl hr h6 ((keep _).trans (z10.trans x10')) ((keep _).trans (z6.trans x6)) hs' r6'
          exact fin 114 w _ le_rfl b1 b2 b3
        · rw [if_neg hs'] at r6'
          obtain ⟨w, b1, b2, b3⟩ := skip_step hb hT hM hi h2 h6 ((keep _).trans ((g5 _ (by decide)).trans x5)) hs' r6'
          rw [newP_skip hs']
          exact fin 3 w _ (by omega) b1 b2 b3
      · rw [if_neg hlt] at r3' ⊢
        exact (AmtI.steps (I := I) (k1 := 24) (K := 0) R3 (by omega) (by omega) (AmtI.pure ⟨r3', rfl, st, [], h4⟩)).mono (by omega) fun _ _ _ _ _ h => h

/-- **`m2_join` to `m2_full` is `moreP`** (`AmtI`). -/
theorem more_stmtI {I : SimImpl M} {dead : Prop} (joinHash : JoinHashAtI I image b T 53) (hb : BatchAt image b patch dead) (hdead : T.tip0 ≠ 412 → dead) : MoreStmtBI I image b T := by
  intro c i k x rd l r nl nr es st q s plain hT hM hE hi h2 hq hpc hA hN hst hW hMo hl hr h1 h1' kl kr hst64
  have F0 := hT.F
  have i2 := hi.1
  have t2 := hT.tip0.2
  have hsa : Tab.sa i = 0x110000 + 32 * i := rfl
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  have e5 : s.getReg .x22 + s.getReg .x8 <<< 5 = BitVec.ofNat 64 (Tab.sa i) := by
    rw [hE.s6, hA.1, show BitVec.ofNat 64 i <<< 5 = BitVec.ofNat 64 (32 * i) from by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega, ad8]
    rfl
  obtain ⟨t, r1, -, x24, x25, m1⟩ := u137 (M := M) hb.search s hpc (by rw [e5]; exact hM.okLo (by omega) (by omega))
  rw [e5] at x24 x25
  have g : ∀ r ∈ [Reg.x2, .x18, .x19, .x20, .x21, .x22, .x23, .x8, .x9], t.getReg r = s.getReg r := fun r hx => r1.regs r ((by decide : ∀ r ∈ [Reg.x2, .x18, .x19, .x20, .x21, .x22, .x23, .x8, .x9], r ∉ [Reg.x5, .x24, .x25]) r hx)
  have V : MV T i rd nl nr l.es r.es s t es st q := ⟨Env.frameB hT hE (fun r hx => g r (by revert r; decide)) fun _ _ _ _ => m1 _,
    ⟨⟨(g _ (by decide)).trans hA.1, (g _ (by decide)).trans hA.2⟩, x24, x25.trans hN.cnt⟩, fun r hx => r1.regs r fun c => hx ((by decide : ∀ r ∈ [Reg.x5, .x24, .x25], r ∈ allClob) r c), fun a _ => m1 a,
    hN.frM hT hi fun _ _ _ => m1 _, (m1 _).trans hst, waitB m1 hW, hMo,
    KV.fr (s := s) hT (by omega) h2 ⟨hl, hr, kl, kr, fun _ _ => rfl, fun _ _ => rfl⟩ fun _ _ _ _ => m1 _⟩
  refine (AmtI.steps (I := I) (k1 := 3) (K := 137 * (T.cap i - es.length) + 154 * (nl + nr - st) + 24) (Q := fun u F _ m => MQ T b i rd nl nr es.length l.es r.es s u F m) r1.run le_rfl le_rfl (more_loop (c := c) (k := k) (x := x) joinHash plain hb hT hM hdead hi h2 hq h1 h1' (T.cap i + nl + nr) es st q t (by unfold left; omega) hst64 r1.pc V)).mono (by change _ ≤ 137 * _ + 154 * _ + 27; omega) ?_
  rintro u F _ m _ ⟨z1, z2, st', q', z⟩
  exact ⟨z1, z.env, z.regs, z.mem, z.at_, z.node, ⟨st', q', z.mi⟩, z2, z.kv.kl.ents, z.kv.ul, z.kv.kr.ents, z.kv.ur⟩

/-- **`m2_join` to `m2_full` is `moreP`.** -/
theorem more_stmt (joinHash : JoinHashAt image b T 53) (hb : BatchAt image b patch) : MoreStmtB image b T :=
  fun c i k x rd l r nl nr es st q s plain hT =>
    more_stmtI joinHash.toI hb (fun _ => trivial) c i k x rd l r nl nr es st q s plain hT (tabM_any T)

end ShrincsGolfCandidate.S2769.Machine.Sr

end E1SrMore

section E1SrUse

/-!
# Tree search, second phase at one node: the usable entries, and the nonce node

The tail checks twins, clears usable buckets and links usable entries.
Each tip fit supplies the HT condition for the signer's twin dispatch.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

/-- `m2_lists` to `m2_next`: node `i` has the entries `es` in memory (`s9` of them), the first `nF` are its complete list, the parent has read `rd`; `MS_ES` holds the `s10` used entries `out`.
Only the frame words 112 to 143, the work arrays from `MS_SA` on, the entries and the usable buckets of `i` change. -/
def TailStmt (image : Image) (b : Word) (T : Tab) : Prop :=
  ∀ (i rd nF : Nat) (es : List PEnt) (out : List Nat) (s : MachineState), TabOK T → Env T s → T.Nd i → s.pc = ad b 271 → AtN T s i → MarkZ s →
    s.getReg .x25 = BitVec.ofNat 64 es.length → s.getReg .x26 = BitVec.ofNat 64 out.length → NodeL T s i rd es → s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 nF →
    rd ≤ nF → nF ≤ es.length → es.length ≤ 22528 → Arr s aES out → out.length ≤ 11264 → (∀ j ∈ out, j < es.length) → out.Nodup →
    ∃ t, Run image s t (tailC es.length out.length + 3 + 3 * zW T i) ∧ PostB T b i (fun j => j = i) s t rd es nF (loneP es out) ∧
      MemEqOutside [(T.F + 112, T.F + 144), (0x146000, 0x172000), (0x58c000, 0x5b8000), (T.eb i, T.eb i + 24 * T.room i), (T.ub i, T.ub i + 8 * 2 ^ T.bt i)] s t

/-- Memory-predicated `TailStmt`. -/
def TailStmtM (M : MemPred) (image : Image) (b : Word) (T : Tab) : Prop :=
  ∀ (i rd nF : Nat) (es : List PEnt) (out : List Nat) (s : MachineState), TabOK T → TabM M T → Env T s → T.Nd i → s.pc = ad b 271 → AtN T s i → MarkZ s →
    s.getReg .x25 = BitVec.ofNat 64 es.length → s.getReg .x26 = BitVec.ofNat 64 out.length → NodeL T s i rd es → s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 nF →
    rd ≤ nF → nF ≤ es.length → es.length ≤ 22528 → Arr s aES out → out.length ≤ 11264 → (∀ j ∈ out, j < es.length) → out.Nodup →
    ∃ t, RunM M image s t (tailC es.length out.length + 3 + 3 * zW T i) ∧ PostB T b i (fun j => j = i) s t rd es nF (loneP es out) ∧
      MemEqOutside [(T.F + 112, T.F + 144), (0x146000, 0x172000), (0x58c000, 0x5b8000), (T.eb i, T.eb i + 24 * T.room i), (T.ub i, T.ub i + 8 * 2 ^ T.bt i)] s t

/-- Backend-parameterized `TailStmt` (`AmtI`), parameterized by sort cost `sC`. -/
def TailStmtI {M : MemPred} (I : SimImpl M) (image : Image) (b : Word) (T : Tab) (sC : Nat → Nat := sCStd) : Prop :=
  ∀ (i rd nF : Nat) (es : List PEnt) (out : List Nat) (s : MachineState), TabOK T → TabM M T → Env T s → T.Nd i → s.pc = ad b 271 → AtN T s i → MarkZ s →
    s.getReg .x25 = BitVec.ofNat 64 es.length → s.getReg .x26 = BitVec.ofNat 64 out.length → NodeL T s i rd es → s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 nF →
    rd ≤ nF → nF ≤ es.length → es.length ≤ 22528 → Arr s aES out → out.length ≤ 11264 → (∀ j ∈ out, j < es.length) → out.Nodup →
    AmtI I image s (pure ()) (tailCOf sC es.length out.length + 3 + 3 * zW T i) fun t _ _ m => m = 0 ∧
      PostB T b i (fun j => j = i) s t rd es nF (loneP es out) ∧
      MemEqOutside [(T.F + 112, T.F + 144), (0x146000, 0x172000), (0x58c000, 0x5b8000), (T.eb i, T.eb i + 24 * T.room i), (T.ub i, T.ub i + 8 * 2 ^ T.bt i)] s t

theorem TailStmtM.toI {M : MemPred} {I : SimImpl M} {image : Image} {b : Word} {T : Tab}
    (h : TailStmtM M image b T) : TailStmtI I image b T := by
  intro i rd nF es out s hT hM hE hi hpc hA hmk r25 r26 hN hnF h1 h2 h17 harr h92 hlt hnd
  obtain ⟨t, ⟨n, k, hnk, hk, hr⟩, hP, hO⟩ := h i rd nF es out s hT hM hE hi hpc hA hmk r25 r26 hN hnF h1 h2 h17 harr h92 hlt hnd
  rw [tailCOf_std]
  exact (AmtI.steps (I := I) (k1 := tailC es.length out.length + 3 + 3 * zW T i) (K := 0) hr (by omega) hk (AmtI.pure ⟨rfl, hP, hO⟩)).mono (by omega) fun _ _ _ _ _ x => x

variable {M : MemPred} {image : Image} {b : Word} {patch : BitVec 32} {T : Tab} {c : Ctx}

/-! ### Runs and frames -/

theorem Run.tr {s t u : MachineState} {K K' : Nat} (h : Run image s t K) (h' : Run image t u K') : Run image s u (K + K') := by
  obtain ⟨n, k, a1, a2, a3⟩ := h
  obtain ⟨n', k', b1, b2, b3⟩ := h'
  exact ⟨_, _, by omega, by omega, a3.trans b3⟩
theorem Run.mn {s t : MachineState} {K K' : Nat} (h : Run image s t K) (hK : K ≤ K') : Run image s t K' := by
  obtain ⟨n, k, a1, a2, a3⟩ := h
  exact ⟨n, k, a1, by omega, a3⟩
theorem Stp.toRun {n p : Nat} {cl : List Reg} {s t : MachineState} (h : Stp image b n p cl s t) : Run image s t n := ⟨n, n, le_rfl, le_rfl, h.run⟩
theorem Run.one {s t : MachineState} (h : Steps image s 1 1 t) : Run image s t 1 := ⟨1, 1, le_rfl, le_rfl, h⟩

theorem RunM.tr {s t u : MachineState} {K K' : Nat} (h : RunM M image s t K) (h' : RunM M image t u K') : RunM M image s u (K + K') := by
  obtain ⟨n, k, a1, a2, a3⟩ := h
  obtain ⟨n', k', b1, b2, b3⟩ := h'
  exact ⟨_, _, by omega, by omega, a3.trans b3⟩
theorem RunM.mn {s t : MachineState} {K K' : Nat} (h : RunM M image s t K) (hK : K ≤ K') : RunM M image s t K' := by
  obtain ⟨n, k, a1, a2, a3⟩ := h
  exact ⟨n, k, a1, by omega, a3⟩
theorem StpM.toRun {n p : Nat} {cl : List Reg} {s t : MachineState} (h : StpM M image b n p cl s t) : RunM M image s t n := ⟨n, n, le_rfl, le_rfl, h.run⟩
theorem RunM.one {s t : MachineState} (h : MSteps M image s 1 1 t) : RunM M image s t 1 := ⟨1, 1, le_rfl, le_rfl, h⟩

/-- All that the second phase at a nonce node writes. -/
abbrev FrN (T : Tab) (i : Nat) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (T.F + 112, T.F + 144), (0x130000, 0x190000), (0x58c000, 0x5b8000), (T.eb i, T.eb i + 24 * T.room i), (T.ub i, T.ub i + 8 * 2 ^ T.bt i), (Tab.sa i, Tab.sa i + 32)]

/-- Smaller ranges. -/
theorem out_mono {rs rs' : List (Nat × Nat)} {s t : MachineState} (h : MemEqOutside rs s t) (hr : ∀ r ∈ rs, r.2 ≤ r.1 ∨ ∃ r' ∈ rs', r'.1 ≤ r.1 ∧ r.2 ≤ r'.2) : MemEqOutside rs' s t := fun a ha =>
  h a fun r hm => by
    rcases hr r hm with h | ⟨r', h1, h2⟩
    · omega
    · have := ha r' h1; omega

theorem env_frN (hT : TabOK T) {i : Nat} (hi : T.Nd i) {s t : MachineState} (h : MemEqOutside (FrN T i) s t) (e : Env T s)
    (hr : ∀ r ∈ [Reg.x2, .x18, .x19, .x20, .x21, .x22, .x23], t.getReg r = s.getReg r) : Env T t :=
  Env.frameB hT e hr fun a ha h1 h2 => outB h ha (by
    have h3 := hT.eb i hi
    have h4 := hT.ub i hi
    have h5 := hT.tip0.2
    have h6 := hi.2
    have hsa : 0x110000 ≤ Tab.sa i ∧ Tab.sa i + 32 ≤ 0x120000 := by unfold Tab.sa; omega
    unfold Scr at h1
    simp only [List.forall_mem_cons]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩)

theorem post_frN (hT : TabOK T) {i : Nat} (hi : T.Nd i) {s t : MachineState} (h : MemEqOutside (FrN T i) s t) :
    MemEqOutside (WrB T) s t ∧ ChgB T (fun j => j = i) s t ∧ (MarkZ s → MarkZ t) := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hES : aES = 0x130000 := rfl
  have h3 := hT.eb i hi
  have h4 := hT.ub i hi
  have h5 := hT.tip0.2
  have h6 := hi.2
  have h7 := hT.F
  have hmk : aMK = 0x124000 := rfl
  have hsa : 0x110000 ≤ Tab.sa i ∧ Tab.sa i + 32 ≤ 0x120000 := by unfold Tab.sa; omega
  refine ⟨fun a ha => h a ?_, fun a ha h1 h2 h8 => outB h ha ?_, fun hm j hj => (outB h (by omega) ?_).trans (hm j hj)⟩
  · have a0 := ha (0x1000, 0x1060) (by simp)
    have a1 := ha (0x110000, srTabHi) (by simp)
    have a2 := ha (T.F + 112, T.F + 144) (by simp)
    dsimp only at a0 a1 a2
    simp only [List.forall_mem_cons]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩
  · have o := h8 i (le_trans (by decide) hi.1) h6 rfl
    have o1 : ¬ (T.eb i ≤ a ∧ a < T.eb i + 24 * T.room i) := fun x => o (Or.inr ⟨hi, Or.inl x⟩)
    have o2 : ¬ (T.ub i ≤ a ∧ a < T.ub i + 8 * 2 ^ T.bt i) := fun x => o (Or.inr ⟨hi, Or.inr (Or.inr x)⟩)
    have o3 : ¬ (Tab.sa i ≤ a ∧ a < Tab.sa i + 32) := fun x => o (Or.inl x)
    unfold Scr at h1
    simp only [List.forall_mem_cons]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩
  · simp only [List.forall_mem_cons]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩

/-! ### Twins -/

theorem or48' {m : Nat} (h : m < 2 ^ 48) : 2 ^ 48 ||| m = 2 ^ 48 + m := by
  have := Nat.two_pow_add_eq_or_of_lt h 1
  rw [Nat.mul_one] at this; exact this.symm
theorem or48 {w : Nat} (h : w < 2 ^ 49) : w ||| 2 ^ 48 = 2 ^ 48 + w % 2 ^ 48 := by
  have h0 : w % 2 ^ 48 < 2 ^ 48 := Nat.mod_lt _ (by decide)
  by_cases c : w < 2 ^ 48
  · rw [Nat.mod_eq_of_lt c, Nat.or_comm, or48' c]
  · have e : w = 2 ^ 48 ||| w % 2 ^ 48 := by rw [or48' h0]; omega
    conv_lhs => rw [e]
    rw [Nat.or_comm, ← Nat.or_assoc, Nat.or_self, or48' h0]

/-- Equal keys are equal values. -/
theorem key_iff {s : MachineState} {eb : Nat} {es : List PEnt} (h : EntsAt s eb es) {x y : Nat} (hx : x < es.length) (hy : y < es.length) :
    keyAt s eb x = keyAt s eb y ↔ (es.getD x default).v = (es.getD y default).v := by
  obtain ⟨⟨a0, a1, a2⟩, _⟩ := h x hx
  obtain ⟨⟨b0, b1, b2⟩, _⟩ := h y hy
  unfold keyAt
  rw [a0, a1, b0, b1]
  constructor
  · intro e
    have l1 := (nodeLo1 (es.getD x default).v).isLt
    have l2 := (nodeLo1 (es.getD y default).v).isLt
    exact node_eq_of_parts (BitVec.eq_of_toNat_eq (by omega)) (BitVec.eq_of_toNat_eq (by omega)) (a2.trans b2.symm)
  · intro e; rw [e]

theorem dup_iff {s : MachineState} {eb : Nat} {es : List PEnt} (h : EntsAt s eb es) {j : Nat} (hj : j < es.length) : Dup (keyAt s eb) es.length j ↔ Twin es j := by
  have g : ∀ x (hx : x < es.length), (es.map PEnt.v)[x]'(by simpa using hx) = (es.getD x default).v := fun x hx => by
    rw [List.getElem_map, List.getD_eq_getElem _ _ hx]
  unfold Twin
  rw [show (1 < (es.map PEnt.v).count (es.getD j default).v) ↔ 2 ≤ (es.map PEnt.v).count (es.getD j default).v from Iff.rfl, ← List.duplicate_iff_two_le_count,
    List.duplicate_iff_exists_distinct_get]
  constructor
  · rintro ⟨y, hy, hne, hk⟩
    have hk := (key_iff h hy hj).mp hk
    rcases Nat.lt_or_gt_of_ne hne with hl | hl
    · exact ⟨⟨y, by simpa using hy⟩, ⟨j, by simpa using hj⟩, hl, by rw [List.get_eq_getElem, g y hy]; exact hk.symm, by rw [List.get_eq_getElem, g j hj]⟩
    · exact ⟨⟨j, by simpa using hj⟩, ⟨y, by simpa using hy⟩, hl, by rw [List.get_eq_getElem, g j hj], by rw [List.get_eq_getElem, g y hy]; exact hk.symm⟩
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩, hl, e1, e2⟩
    have hx : x < es.length := by simpa using hx
    have hy : y < es.length := by simpa using hy
    have hl : x < y := hl
    rw [List.get_eq_getElem, g x hx] at e1
    rw [List.get_eq_getElem, g y hy] at e2
    by_cases c : x = j
    · exact ⟨y, hy, by omega, (key_iff h hy hj).mpr e2.symm⟩
    · exact ⟨x, hx, c, (key_iff h hx hj).mpr e1.symm⟩

theorem count_pos {es : List PEnt} {j : Nat} (hj : j < es.length) : 0 < (es.map PEnt.v).count (es.getD j default).v :=
  List.count_pos_iff.mpr (List.mem_map.mpr ⟨es.getD j default, by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj, rfl⟩)

theorem lone_snoc {es : List PEnt} (d : List Nat) {j : Nat} (hj : j < es.length) [Decidable (Twin es j)] : loneP es (d ++ [j]) = if Twin es j then loneP es d else loneP es d ++ [j] := by
  have h0 := count_pos hj
  unfold loneP
  rw [List.filter_append]
  by_cases h : Twin es j
  · have h' : 1 < (es.map PEnt.v).count (es.getD j default).v := h
    rw [if_pos h, List.filter_singleton, show ((es.map PEnt.v).count (es.getD j default).v == 1) = false from beq_false_of_ne (by omega), cond_false, List.append_nil]
  · have h' : ¬ 1 < (es.map PEnt.v).count (es.getD j default).v := h
    rw [if_neg h, List.filter_singleton, show ((es.map PEnt.v).count (es.getD j default).v == 1) = true from beq_iff_eq.mpr (by omega), cond_true]

/-! ### `m2_use` -/

/-- Before the next used entry; `d`: entries done. `s0`: the state before the loop. -/
structure UI (T : Tab) (b : Word) (i β : Nat) (es : List PEnt) (out : List Nat) (s0 s : MachineState) (d : List Nat) : Prop where
  pc : s.pc = ad b 292
  x11 : s.getReg .x11 = BitVec.ofNat 64 (aES + 8 * d.length)
  regs : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x28, .x29, .x30] s0 s
  ents : EntsAt s (T.eb i) es
  us : ∀ j < es.length, j ∉ d → (fld 48 s (T.eb i) j = 0 ↔ ¬ Twin es j)
  bk : Bkts 48 s (T.ub i) (T.eb i) β es (loneP es d)
  f32 : SameF 32 s0 s (T.eb i) es.length
  fr : MemEqOutside [(T.ub i, T.ub i + 8 * 2 ^ T.bt i), (T.eb i, T.eb i + 24 * T.room i)] s0 s

/-- What the loop does not change. -/
structure UC (T : Tab) (i β : Nat) (es : List PEnt) (out : List Nat) (s : MachineState) : Prop where
  env : Env T s
  nd : T.Nd i
  at_ : AtN T s i
  le : β ≤ T.bt i
  room : es.length ≤ T.room i
  arr : Arr s aES out
  len : out.length ≤ 11264
  lt : ∀ j ∈ out, j < es.length
  nodup : out.Nodup
  x12 : s.getReg .x12 = BitVec.ofNat 64 (aES + 8 * out.length)
  x13 : s.getReg .x13 = BitVec.ofNat 64 (T.eb i)
  x14 : s.getReg .x14 = BitVec.ofNat 64 48
  x15 : s.getReg .x15 = T.bias i 7
  x31 : s.getReg .x31 = BitVec.ofNat 64 (2 ^ β - 1)

theorem shr48 (w : Word) : w >>> 48 = 0#64 ↔ w.toNat / 2 ^ 48 % 2 ^ 16 = 0 := by
  have := w.isLt
  rw [← BitVec.toNat_inj, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  change _ = 0 ↔ _
  omega

open Classical in
theorem use_step {dead : Prop} (hc : BatchAt image b patch dead) (hT : TabOK T) (hM : TabM M T) (hL : LinkSpecBM image b T M) {i β : Nat} {es : List PEnt} {out : List Nat} {s0 s : MachineState} {d r : List Nat} {j : Nat}
    (C : UC T i β es out s0) (h : UI T b i β es out s0 s d) (ho : out = d ++ j :: r) : ∃ t, RunM M image s t 52 ∧ UI T b i β es out s0 t (d ++ [j]) := by
  have hMem : MEMORY_BYTES = 2 ^ 24 := rfl
  have hES : aES = 0x130000 := rfl
  have e0 := hT.eb i C.nd
  have u0 := hT.ub i C.nd
  have F0 := hT.F
  have hlen : d.length < out.length := by rw [ho]; simp
  have hl9 := C.len
  have hrm := C.room
  have hj : j < es.length := C.lt j (by rw [ho]; simp)
  have hnd : j ∉ d := fun hd => by
    have := C.nodup
    rw [ho, List.nodup_append] at this
    exact this.2.2 j hd j List.mem_cons_self rfl
  have far : ∀ x, x < MEMORY_BYTES → (x < 0x190000 ∨ srTabHi ≤ x) → s.getMem (BitVec.ofNat 64 x) = s0.getMem (BitVec.ofNat 64 x) := fun x hx h' => outB h.fr hx (by
    simp only [List.forall_mem_cons]
    exact ⟨by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩)
  have w10 : s.getMem (s.getReg .x11) = BitVec.ofNat 64 j := by
    rw [h.x11, far _ (by omega) (Or.inl (by omega)), C.arr d.length hlen]
    congr 1
    simp only [ho]; rw [List.getElem_append_right le_rfl]; simp
  have k : ∀ r ∉ [Reg.x1, .x5, .x6, .x7, .x10, .x11, .x28, .x29, .x30], s.getReg r = s0.getReg r := h.regs
  have ew : s.getReg .x13 + ((((s.getMem (s.getReg .x11)) <<< 1) + s.getMem (s.getReg .x11)) <<< 3) + 16#64 = BitVec.ofNat 64 (T.eb i + 24 * j + 16) := by
    rw [w10, t24, k _ (by decide), C.x13, ad8, ad8]
  obtain ⟨s1, t1, m1⟩ := u292 (M := M) hc.search s h.pc
  rw [h.x11, k .x12 (by decide), C.x12, tn (by omega), tn (by omega), if_pos (by omega)] at t1
  have k1 : ∀ r, s1.getReg r = s.getReg r := fun r => t1.regs r (by simp)
  obtain ⟨s2, t2, -, a10, a11, m2⟩ := u293 (M := M) hc.search s1 t1.pc (by simp only [k1, m1, ew]; exact hM.okLo (by omega) (by omega)) (by rw [k1, h.x11]; exact hM.okLo (by omega) (by omega))
  simp only [k1, m1, ew] at t2 a10 a11
  rw [w10] at a10
  rw [h.x11, ad8] at a11
  have K2 : RegsPreserved [.x5, .x10, .x11] s s2 := fun r hr => (t2.regs r hr).trans (k1 r)
  have M2 : ∀ a, s2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  have X11 : s2.getReg .x11 = BitVec.ofNat 64 (aES + 8 * (d ++ [j]).length) := by rw [a11]; congr 1; simp; ring
  have ef : ∀ f x, fld f s2 (T.eb i) x = fld f s (T.eb i) x := fun f x => by unfold fld lw; rw [M2]
  have ents2 : EntsAt s2 (T.eb i) es := EntsAt.congr (fun a _ _ => M2 _) h.ents
  have bk2 : Bkts 48 s2 (T.ub i) (T.eb i) β es (loneP es d) := fun x hx => ⟨(M2 _).trans (h.bk x hx).1, Chain.congr (fun k _ => ef 48 k) (h.bk x hx).2⟩
  have regs2 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x28, .x29, .x30] s0 s2 := h.regs.trans K2 (fun _ h => h) (by decide)
  have tw := h.us j hj hnd
  unfold fld lw at tw
  rw [if_congr (shr48 _) rfl rfl, if_congr tw rfl rfl] at t2
  by_cases c : Twin es j
  · -- a twin
    rw [if_neg (not_not.mpr c)] at t2
    refine ⟨s2, (t1.toRun.tr t2.toRun).mn (by omega), t2.pc, X11, regs2, ents2, fun x hx hn => ?_, ?_, fun x hx => (ef 32 x).trans (h.f32 x hx), fun a ha => (M2 a).trans (h.fr a ha)⟩
    · rw [ef]; exact h.us x hx fun h' => hn (List.mem_append_left _ h')
    · rw [lone_snoc d hj, if_pos c]; exact bk2
  · -- ms_link
    rw [if_pos c] at t2
    obtain ⟨s3, r3, q3, ra3, g3, m3⟩ := callB (M := M) hc 302 434 0x210000ef#32 _ rfl rfl (by decide) s2 t2.pc
    have M3 : ∀ a, s3.getMem a = s.getMem a := fun a => (m3 a).trans (M2 a)
    have k3 : ∀ r ∉ [Reg.x1, .x5, .x6, .x7, .x10, .x11, .x28, .x29, .x30], s3.getReg r = s0.getReg r :=
      (regs2.trans g3 (fun _ h => h) (by decide) : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x28, .x29, .x30] s0 s3)
    have ef3 : ∀ f x, fld f s3 (T.eb i) x = fld f s (T.eb i) x := fun f x => by unfold fld lw; rw [M3]
    have E3 : Env T s3 := Env.frameB hT C.env (fun r hr => k3 r (by revert r; decide)) fun a ha _ h' => (M3 _).trans (far a ha (by omega))
    have ld : ∀ x ∈ loneP es d, x ∈ d := fun x hx => List.mem_of_mem_filter hx
    have hp : 2 ^ β ≤ 2 ^ T.bt i := Nat.pow_le_pow_right (by decide) C.le
    obtain ⟨s4, r4, -, en4, bk4, f4, f4', q4, g4, o4⟩ := hL s3 i j 48 (T.ub i) β es (loneP es d) q3 E3 C.nd ⟨(k3 _ (by decide)).trans C.at_.1, (k3 _ (by decide)).trans C.at_.2⟩ C.le
      (Or.inr ⟨rfl, rfl, (k3 _ (by decide)).trans C.x15⟩) ((k3 _ (by decide)).trans C.x14) ((k3 _ (by decide)).trans C.x13) ((k3 _ (by decide)).trans C.x31)
      ((g3 _ (by decide)).trans a10) (EntsAt.congr (fun a _ _ => M3 _) h.ents) C.room hj (fun x hx => C.lt x (by rw [ho]; exact List.mem_append_left _ (ld x hx)))
      ((C.nodup.sublist (by rw [ho]; exact List.sublist_append_left _ _)).filter _) (fun hx => hnd (ld j hx)) ((ef3 48 j).trans ((h.us j hj hnd).mpr c))
      (fun x hx => ⟨(M3 _).trans (h.bk x hx).1, Chain.congr (fun k _ => ef3 48 k) (h.bk x hx).2⟩)
    rw [ra3, adEven1 hc.search] at q4
    obtain ⟨s5, t5, m5⟩ := u303 (M := M) hc.search s4 q4
    have k5 : ∀ r, s5.getReg r = s4.getReg r := fun r => t5.regs r (by simp)
    have ef5 : ∀ f x, fld f s5 (T.eb i) x = fld f s4 (T.eb i) x := fun f x => by unfold fld lw; rw [m5]
    refine ⟨s5, ((((t1.toRun.tr t2.toRun).tr (RunM.one r3)).tr r4).tr t5.toRun).mn (by omega), t5.pc, ?_, fun r hr => ?_, EntsAt.congr (fun a _ _ => m5 _) en4, fun x hx hn => ?_, ?_,
      fun x hx => ?_, fun a ha => ?_⟩
    · rw [k5, g4 _ (by decide), g3 _ (by decide)]; exact X11
    · rw [k5, g4 r (fun h => hr ((by decide : ∀ x ∈ [Reg.x5, .x6, .x7, .x10, .x28, .x29, .x30], x ∈ [Reg.x1, .x5, .x6, .x7, .x10, .x11, .x28, .x29, .x30]) r h)), k3 r hr]
    · rw [ef5, f4' x hx (fun h' => hn (List.mem_append_left _ (ld x h'))), ef3]; exact h.us x hx fun h' => hn (List.mem_append_left _ h')
    · rw [lone_snoc d hj, if_neg c]
      exact fun x hx => ⟨(m5 _).trans (bk4 x hx).1, Chain.congr (fun k _ => ef5 48 k) (bk4 x hx).2⟩
    · rw [ef5, f4 32 (Or.inl rfl) (by decide) x hx, ef3]; exact h.f32 x hx
    · have a1 := ha _ List.mem_cons_self
      have a2 := ha (T.eb i, T.eb i + 24 * T.room i) (by simp)
      dsimp only at a1 a2
      rw [m5, o4 a (by simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩), M3]
      exact h.fr a ha

theorem use_loop {dead : Prop} (hc : BatchAt image b patch dead) (hT : TabOK T) (hM : TabM M T) (hL : LinkSpecBM image b T M) {i β : Nat} {es : List PEnt} {out : List Nat} {s0 : MachineState} (C : UC T i β es out s0) :
    ∀ (r d : List Nat) (s : MachineState), UI T b i β es out s0 s d → out = d ++ r → ∃ t, RunM M image s t (52 * r.length) ∧ UI T b i β es out s0 t out
  | [], d, s, h, ho => ⟨s, ⟨0, 0, le_rfl, Nat.zero_le _, MSteps.refl s⟩, by rw [List.append_nil] at ho; rw [ho] at h ⊢; exact h⟩
  | j :: r, d, s, h, ho => by
    obtain ⟨t, r1, h1⟩ := use_step hc hT hM hL C h ho
    obtain ⟨u, r2, h2⟩ := use_loop hc hT hM hL C r (d ++ [j]) t h1 (by rw [ho]; simp)
    exact ⟨u, (r1.tr r2).mn (by rw [List.length_cons]; omega), h2⟩

/-! ### `m2_lists` to `m2_next` -/

/-- The mask of the usable buckets: one bucket for a left child. -/
theorem mask_spec {dead : Prop} (hc : BatchAt image b patch dead) (hT : TabOK T) (hM : TabM M T) (hdead : T.tip0 ≠ 412 → dead) {i : Nat} (hi : T.Nd i) (s : MachineState) (e : Env T s) (hA : AtN T s i) (hpc : s.pc = ad b 273) :
    ∃ t β, RunM M image s t 21 ∧ t.pc = ad b 278 ∧ β ≤ T.bt i ∧ β = (if i % 2 = 0 then 0 else T.bt i) ∧ t.getReg .x31 = BitVec.ofNat 64 (2 ^ β - 1) ∧ RegsPreserved [.x1,.x5,.x31] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have hMem : MEMORY_BYTES = 2 ^ 24 := rfl
  have hES : aES = 0x130000 := rfl
  have i2 := hi.2
  have t2 := hT.tip0.2
  obtain ⟨s2, r2, p2, y31, g2, m2⟩ : ∃ s2, RunM M image s s2 16 ∧ s2.pc = ad b 276 ∧ s2.getReg .x31 = BitVec.ofNat 64 (2 ^ T.bt i - 1) ∧ RegsPreserved [.x1,.x31] s s2 ∧ ∀ a, s2.getMem a = s.getMem a := by
    obtain ⟨s1, t1, x31, m1⟩ := u273 (M := M) hc.search s hpc
    rw [hA.1, e.s4, tn (by omega), tn (by omega)] at t1
    have hb := (hT.bt i hi).2.2
    by_cases c' : i < T.tip0
    · rw [if_pos c'] at t1 hb
      have w3 := rowW hT e hi (k := 3) (by omega)
      have v3 := hM.okRow hT hi (k := 3) (by omega)
      rw [← ad8, ← hA.2, ← t1.keep .x9] at w3 v3
      obtain ⟨s2, t2', m2, y31⟩ := Row.loadCall1 (M := M) (i := 275) hc.search (by decide) rfl rfl (Row.maskHop hc.toSrCold)
        (by unfold ad; rw [BitVec.add_assoc]; rfl) (Row.mask hc.fix) t1.pc v3 (by rw [t1.keep .x20, e.s4, tn (by omega)]; exact hdead)
      rw [t1.keep .x20, t1.keep .x8, e.s4, hA.1, tn (by omega), tn (by omega), m1,
        show s.getMem (s1.getReg .x9 + BitVec.ofNat 64 24) = _ from w3] at y31
      exact ⟨s2, t1.toRun.tr t2'.run, t2'.pc, y31.trans hb,
        t1.regs.trans t2'.regs (by decide) (fun _ h => h), fun a => (m2 a).trans (m1 a)⟩
    · rw [if_neg c'] at t1 hb
      exact ⟨s1, t1.toRun.mn (by omega), t1.pc, by rw [x31, hb]; rfl, t1.regs.mono (by decide), m1⟩
  obtain ⟨s3, r3, p3, g3, -, z31, m3⟩ := u276 (M := M) hc.search s2 p2
  have hx8 : s2.getReg .x8 = BitVec.ofNat 64 i := (g2 .x8 (by decide)).trans hA.1
  rw [y31, hx8, and1] at z31
  have g23 : RegsPreserved [.x1,.x5,.x31] s s3 := g2.trans g3 (by decide) (by decide)
  have m23 : ∀ a, s3.getMem a = s.getMem a := fun a => (m3 a).trans (m2 a)
  by_cases c : i % 2 = 0
  · refine ⟨s3, 0, r2.tr r3, p3, Nat.zero_le _, (if_pos c).symm, ?_, g23, m23⟩
    rw [z31, c]; simp
  · refine ⟨s3, T.bt i, r2.tr r3, p3, le_rfl, (if_neg c).symm, ?_, g23, m23⟩
    have h1 : i % 2 = 1 := by omega
    rw [z31, h1]; simp

theorem inB_zero {es : List PEnt} (L : List Nat) : inB 0 es L 0 = L := by unfold inB; simp [Nat.mod_one]

open Classical in
theorem tail_specI {I : SimImpl M} {sC : Nat → Nat} {δ : Nat} {dead : Prop}
    (walk : WalkCold image b T δ dead) (hso : SortOps I image b sC)
    (hc : BatchAt image b patch dead) (hdead : T.tip0 ≠ 412 → dead)
    (hL : ∀ T, TabOK T → TabM M T → LinkSpecBM image b T M) : TailStmtI I image b T sC := by
  intro i rd nF es out s hT hM hE hi hpc hA hmk r25 r26 hN hnF h1 h2 h17 harr h92 hlt hnd
  have hMem : MEMORY_BYTES = 2 ^ 24 := rfl
  have hES : aES = 0x130000 := rfl
  have i2 := hi.2
  have tp := hT.tip0.2
  have F0 := hT.F
  have e0 := hT.eb i hi
  have u0 := hT.ub i hi
  have l0 := hT.lb i hi
  have hr := hN.room
  have hp0 : 0 < 2 ^ T.bt i := by positivity
  have hsa : 0x110000 ≤ Tab.sa i ∧ Tab.sa i + 32 ≤ 0x120000 := by unfold Tab.sa; omega
  have hd_le : δ ≤ 3 := by rcases walk.path with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> omega
  -- ms_twins
  obtain ⟨s1, r1, q1, ra1, g1, m1⟩ := callB (M := M) hc 271 495 0x380000ef#32 _ rfl rfl (by decide) s hpc
  have E1 : Env T s1 := Env.frameB hT hE (fun r hr => g1 r (by revert r; decide)) fun a _ _ _ => m1 _
  have htw_run := walkTwinsI walk hso hT hM E1 hi ⟨(g1 _ (by decide)).trans hA.1, (g1 _ (by decide)).trans hA.2⟩ q1 ((g1 _ (by decide)).trans r25) hr h17 (fun j hj => by
      have hu := hN.us j hj
      have hw := (s.getMem (BitVec.ofNat 64 (T.eb i + 24 * j + 16))).isLt
      unfold fld lw at hu
      unfold lw
      rw [m1]
      rcases hu with hz | ⟨ho, -⟩ <;> omega)
  have htw_bd : 14 + δ + sC es.length ≤ sC es.length + 17 := by omega
  have htw_amt : AmtI I image s1 (pure ()) (sC es.length + 17)
      (fun s2 _ _ m => m = 0 ∧
        (∀ j < es.length, s2.getMem (BitVec.ofNat 64 (T.eb i + 24 * j)) = s1.getMem (BitVec.ofNat 64 (T.eb i + 24 * j)) ∧
          s2.getMem (BitVec.ofNat 64 (T.eb i + 24 * j + 8)) = s1.getMem (BitVec.ofNat 64 (T.eb i + 24 * j + 8)) ∧
          s2.getMem (BitVec.ofNat 64 (T.eb i + 24 * j + 16)) = s1.getMem (BitVec.ofNat 64 (T.eb i + 24 * j + 16)) ||| if Dup (keyAt s1 (T.eb i)) es.length j then tbit else 0#64) ∧
        Ret s1 s2 leafClob [(T.F + 120, T.F + 128), (MS_SA, MS_HN), (MS_SB, 0x5b8000), (T.eb i, T.eb i + 24 * es.length)]) :=
    I.conseq htw_run htw_bd fun s2 _ c ⟨hcc, hcb, _, _, w2, ret2⟩ hst =>
      ⟨max c.steps c.cycles, max_le (hst.trans htw_bd) (hcc.trans htw_bd), le_max_left _ _, by rw [hcb]; omega, hcb, w2, ret2⟩
  rw [show (pure () : OracleComp HashSpec Unit) = pure () >>= fun _ => pure () by simp]
  refine (AmtI.steps (I := I) (k1 := 1)
    (K := (sC es.length + 17) + (52 * out.length + 86 + 3 * zW T i))
    r1 le_rfl le_rfl (AmtI.bind htw_amt (Nat.le_add_right _ _) ?_)).mono (by unfold tailCOf; omega) fun _ _ _ _ _ x => x
  rintro s2 _ k2 m2 _ ⟨rfl, w2, q2, g2, o2⟩
  rw [ra1, adEven1 hc.search] at q2
  simp only [m1] at w2
  have O2 : MemEqOutside [(T.F + 112, T.F + 144), (0x146000, 0x172000), (0x58c000, 0x5b8000), (T.eb i, T.eb i + 24 * es.length)] s s2 := fun a ha => by
    have a1 := ha _ List.mem_cons_self
    have a2 := ha (0x146000, 0x172000) (by simp)
    have a5 := ha (0x58c000, 0x5b8000) (by simp)
    have a3 := ha (T.eb i, T.eb i + 24 * es.length) (by simp)
    dsimp only at a1 a2 a3 a5
    rw [o2 a (by simp only [List.forall_mem_cons, MS_SA, MS_HN, MS_SB]; exact ⟨by omega, by omega, by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩), m1]
  have far2 : ∀ x, x < MEMORY_BYTES → (x < 0x146000 ∨ srTabLo ≤ x ∧ x < srTabHi) → s2.getMem (BitVec.ofNat 64 x) = s.getMem (BitVec.ofNat 64 x) := fun x hx h => outB O2 hx (by
    simp only [List.forall_mem_cons]
    exact ⟨by omega, by omega, by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩)
  have G2 : RegsPreserved (.x1 :: leafClob) s s2 := fun r hr => (g2 r (fun h => hr (List.mem_cons_of_mem _ h))).trans (g1 r (fun h => hr (by rw [List.mem_singleton.mp h]; exact List.mem_cons_self)))
  have E2 : Env T s2 := Env.frameB hT hE (fun r hr => G2 r (by revert r; decide)) fun a ha h h' => outB O2 ha (by
    unfold Scr at h
    simp only [List.forall_mem_cons]
    exact ⟨by omega, by omega, by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩)
  -- the last words of the entries
  have lws : ∀ j < es.length, lw s2 (T.eb i) j % 2 ^ 48 = lw s (T.eb i) j % 2 ^ 48 ∧ (fld 48 s2 (T.eb i) j = 0 ↔ ¬ Twin es j) := fun j hj => by
    have h3 := (w2 j hj).2.2
    have hu := hN.us j hj
    have hlt := (s.getMem (BitVec.ofNat 64 (T.eb i + 24 * j + 16))).isLt
    have hd : Dup (keyAt s1 (T.eb i)) es.length j ↔ Twin es j := dup_iff (EntsAt.congr (fun a _ _ => m1 _) hN.ents) hj
    unfold fld lw at hu ⊢
    rw [h3]
    by_cases c : Twin es j
    · rw [if_pos (hd.mpr c), BitVec.toNat_or, show tbit.toNat = 2 ^ 48 from rfl, or48 (by rcases hu with h | h <;> omega)]
      refine ⟨by omega, ⟨fun h => by omega, fun h => absurd c h⟩⟩
    · rw [if_neg (fun h => c (hd.mp h)), BitVec.or_zero]
      refine ⟨rfl, fun _ => c, fun _ => ?_⟩
      rcases hu with h | h
      · exact h
      · exact absurd h.2 c
  have f32 : ∀ j < es.length, fld 32 s2 (T.eb i) j = fld 32 s (T.eb i) j := fun j hj => by have := (lws j hj).1; unfold fld; omega
  have ents2 : EntsAt s2 (T.eb i) es := fun j hj => by
    obtain ⟨⟨a0, a1, a2⟩, a3, a4⟩ := hN.ents j hj
    exact ⟨⟨(w2 j hj).1.trans a0, (w2 j hj).2.1.trans a1, a2⟩, by have := (lws j hj).1; omega, a4⟩
  -- ms_base
  obtain ⟨s3, r3, q3, ra3, g3, m3⟩ := callB (M := M) hc 272 361 0x164000ef#32 _ rfl rfl (by decide) s2 q2
  have G3 : RegsPreserved (.x1 :: leafClob) s s3 := G2.trans g3 (fun _ h => h) (by decide)
  have E3 : Env T s3 := Env.frameB hT E2 (fun r hr => g3 r (by revert r; decide)) fun a _ _ _ => m3 _
  obtain ⟨s4, r4, x13, q4, g4, m4⟩ := sharedBaseM hc.toSrCold hT hM hi (rowW hT E3 hi (by omega)) (rowW hT E3 hi (by omega)) ⟨(G3 _ (by decide)).trans hA.1, (G3 _ (by decide)).trans hA.2⟩ q3
  rw [ra3, adEven1 hc.search] at q4
  have G4 : RegsPreserved (.x1 :: leafClob) s s4 := G3.trans g4 (fun _ h => h) (by decide)
  have M4 : ∀ a, s4.getMem a = s2.getMem a := fun a => (m4 a).trans (m3 a)
  have E4 : Env T s4 := Env.frameB hT E2 (fun r hr => (g4 r (by revert r; decide)).trans (g3 r (by revert r; decide))) fun a _ _ _ => M4 _
  -- the mask
  obtain ⟨s5, β, r5, q5, hβ, eβ, x31, g5, m5⟩ := mask_spec hc hT hM hdead hi s4 E4 ⟨(G4 _ (by decide)).trans hA.1, (G4 _ (by decide)).trans hA.2⟩ q4
  have G5 : RegsPreserved (.x1 :: leafClob) s s5 := G4.trans g5 (fun _ h => h) (by decide)
  have M5 : ∀ a, s5.getMem a = s2.getMem a := fun a => (m5 a).trans (M4 a)
  have E5 : Env T s5 := Env.frameB hT E2 (fun r hr => by rw [G5 r (by revert r; decide), G2 r (by revert r; decide)]) fun a _ _ _ => M5 _
  have y9 : s5.getReg .x9 = BitVec.ofNat 64 (T.row i) := (G5 _ (by decide)).trans hA.2
  have hp : 2 ^ β ≤ 2 ^ T.bt i := Nat.pow_le_pow_right (by decide) hβ
  have hp1 : 0 < 2 ^ β := by positivity
  have hb20 : 2 ^ T.bt i ≤ 2 ^ 20 := Nat.pow_le_pow_right (by decide) (hT.bt i hi).1
  -- clear the buckets
  have w5 := rowW hT E5 hi (k := 5) (by omega)
  have v5 := hM.okRow hT hi (k := 5) (by omega)
  have w7 := rowW hT E5 hi (k := 7) (by omega)
  have v7 := hM.okRow hT hi (k := 7) (by omega)
  rw [← ad8, ← y9] at w5 v5 w7 v7
  obtain ⟨s6,t6,y5,y6,m6⟩ : ∃ t, Row.Path M image b 25 284 [.x1,.x5,.x6,.x7,.x28] s5 t ∧
      t.getReg .x5 = BitVec.ofNat 64 (T.ub i) ∧
      t.getReg .x6 = BitVec.ofNat 64 (T.ub i) + (s5.getReg .x31 <<< 3) ∧
      ∀ a, t.getMem a = s5.getMem a := by
    obtain ⟨u,h,m,v⟩ := Row.shiftCall1 (M := M) (i := 278) hc.toSrCold hc.search (by decide) rfl rfl
      (by unfold ad; rw [BitVec.add_assoc]; rfl) q5 v5
    have inum := hi.2
    have it := hT.tip0.2
    have x8 : s5.getReg .x8 = BitVec.ofNat 64 i := (G5 _ (by decide)).trans hA.1
    rw [E5.s4, x8, tn (by omega), tn (by omega), show s5.getMem (s5.getReg .x9 + 40#64) = _ from w5] at v
    change u.getReg .x6 = T.shift i at v
    obtain ⟨w,k,y,n⟩ := u279raw (M := M) hc.search u h.pc
    rw [h.keep .x8,x8,v,Nat.mod_eq_of_lt (shiftLt hT hi)] at y
    obtain ⟨z,l,o,zb⟩ := Row.biasCall1 (M := M) (i := 280) hc.search (by decide) rfl rfl (Row.ub6Hop hc.toSrCold)
      (by unfold ad; rw [BitVec.add_assoc]; rfl) (Row.ub6 hc.fix) k.pc (by rw [k.keep .x9,h.keep .x9]; exact v7)
    rw [k.keep .x20,k.keep .x8,h.keep .x20,h.keep .x8,E5.s4,x8,tn (by omega),tn (by omega),
      n,m,k.keep .x9,h.keep .x9,show s5.getMem (s5.getReg .x9 + 56#64) = _ from w7] at zb
    change z.getReg .x6 = T.bias i 7 at zb
    obtain ⟨t,r,r5,r6,p⟩ := u281raw (M := M) hc.search z l.pc
    rw [l.keep .x5,y,zb,u0.1] at r5 r6
    rw [l.keep .x31,k.keep .x31,h.keep .x31] at r6
    exact ⟨t, ((h.trans (Row.pathOf k) [.x5,.x6,.x7]).trans l [.x1,.x5,.x6,.x7,.x28]).trans
      (Row.pathOf r) [.x1,.x5,.x6,.x7,.x28], r5, r6, fun a => by rw [p,o,n,m]⟩
  rw [x31, bv_shl_ofNat_eq _ 3 (by decide) (by omega), ad8, Nat.mul_comm] at y6
  obtain ⟨s7, t7, z7, o7⟩ := ztS hM.lo hc.search (2 ^ β - 1) t6.pc y5 y6 u0.2.1 (by omega)
  rw [show 2 ^ β - 1 + 1 = 2 ^ β by omega] at t7 z7 o7
  have O7 : MemEqOutside [(T.ub i, T.ub i + 8 * 2 ^ T.bt i)] s2 s7 := fun a ha => by rw [outMono o7 le_rfl (by omega) a ha, m6, M5]
  -- registers of ms_link
  have G7 : RegsPreserved (.x1 :: leafClob) s s7 := (G5.trans t6.regs (fun _ h => h) (by decide)).trans t7.regs (fun _ h => h) (by decide)
  have E7 : Env T s7 := Env.frameB hT E2 (fun r hr => by rw [G7 r (by revert r; decide), G2 r (by revert r; decide)]) fun a ha _ h => outB O7 ha (by
    simp only [List.forall_mem_cons]; exact ⟨by omega, fun _ h => absurd h List.not_mem_nil⟩)
  have w7' := rowW hT E7 hi (k := 7) (by omega)
  have v7' := hM.okRow hT hi (k := 7) (by omega)
  rw [← ad8, ← hA.2, ← G7 .x9 (by decide)] at w7' v7'
  obtain ⟨s8,t8,b11,b12,b14,b15,m8⟩ : ∃ t, Row.Path M image b 16 292 [.x1,.x11,.x12,.x14,.x15,.x28] s7 t ∧
      t.getReg .x11 = 1245184#64 ∧ t.getReg .x12 = (s7.getReg .x26 <<< 3) + 1245184#64 ∧
      t.getReg .x14 = 48#64 ∧ t.getReg .x15 = T.bias i 7 ∧ ∀ a, t.getMem a = s7.getMem a := by
    obtain ⟨u,h,y,m⟩ := u287raw (M := M) hc.search s7 t7.pc
    obtain ⟨v,k,n,z⟩ := Row.biasCall1 (M := M) (i := 288) hc.search (by decide) rfl rfl (Row.ub15Hop hc.toSrCold)
      (by unfold ad; rw [BitVec.add_assoc]; rfl) (Row.ub15 hc.fix) h.pc (by rw [h.keep .x9]; exact v7')
    have inum := hi.2
    have it := hT.tip0.2
    rw [h.keep .x20,h.keep .x8,E7.s4,G7 .x8 (by decide),hA.1,tn (by omega),tn (by omega),
      m,h.keep .x9,show s7.getMem (s7.getReg .x9 + 56#64) = _ from w7'] at z
    obtain ⟨t,l,x11,x12,o⟩ := u289raw (M := M) hc.search v k.pc
    exact ⟨t, ((Row.pathOf h).trans k [.x1,.x14,.x15,.x28]).trans (Row.pathOf l) [.x1,.x11,.x12,.x14,.x15,.x28],
      x11, by rw [x12,k.keep .x26,h.keep .x26], by rw [l.keep .x14,k.keep .x14,y],
      (l.keep _).trans z, fun a => by rw [o,n,m]⟩
  have G8 : RegsPreserved (.x1 :: leafClob) s s8 := G7.trans t8.regs (fun _ h => h) (by decide)
  have O8 : MemEqOutside [(T.ub i, T.ub i + 8 * 2 ^ T.bt i)] s2 s8 := fun a ha => (m8 a).trans (O7 a ha)
  have E8 : Env T s8 := Env.frameB hT E7 (fun r hr => t8.regs r (by revert r; decide)) fun a _ _ _ => m8 _
  have eb8 : Eqr s2 s8 (T.eb i) (T.eb i + 24 * es.length) := Eqr.of_out O8 (by omega) (by simp; omega)
  have C : UC T i β es out s8 := by
    refine ⟨E8, hi, ⟨(G8 _ (by decide)).trans hA.1, (G8 _ (by decide)).trans hA.2⟩, hβ, hr, fun j hj => ?_, h92, hlt, hnd, ?_, ?_, b14, b15, ?_⟩
    · rw [outB O8 (by omega) (by simp only [List.forall_mem_cons]; exact ⟨by omega, fun _ h => absurd h List.not_mem_nil⟩), far2 _ (by omega) (Or.inl (by omega))]
      exact harr j hj
    · rw [b12, G7 _ (by decide), r26, bv_shl_ofNat_eq _ 3 (by decide) (by omega)]
      exact (ad8 _ 0x130000).trans (congrArg _ (by omega))
    · rw [t8.regs _ (by decide), t7.regs _ (by decide), t6.regs _ (by decide), g5 _ (by decide)]; exact x13
    · rw [t8.regs _ (by decide), t7.regs _ (by decide), t6.regs _ (by decide)]; exact x31
  have I0 : UI T b i β es out s8 s8 [] := by
    refine ⟨t8.pc, b11, fun _ _ => rfl, EntsAt.congr eb8 ents2, fun j hj _ => by rw [fld_congr eb8 hj]; exact (lws j hj).2, fun x hx => ⟨?_, trivial⟩, fun _ _ => rfl, fun _ _ => rfl⟩
    rw [m8]; exact z7 x hx
  obtain ⟨s9, r9, I9⟩ := use_loop hc hT hM (hL T hT hM) C out [] s8 I0 rfl
  obtain ⟨t, t10, m10⟩ := u292 (M := M) hc.search s9 I9.pc
  rw [I9.x11, I9.regs _ (by decide), C.x12, if_neg (lt_irrefl _)] at t10
  have k10 : ∀ r, t.getReg r = s9.getReg r := fun r => t10.regs r (by simp)
  have GT : RegsPreserved (.x1 :: leafClob) s t := fun r hr => by
    rw [k10, I9.regs r (fun h => hr ((by decide : ∀ x ∈ [Reg.x1, .x5, .x6, .x7, .x10, .x11, .x28, .x29, .x30], x ∈ Reg.x1 :: leafClob) r h)), G8 r hr]
  have OT : MemEqOutside [(T.F + 112, T.F + 144), (0x146000, 0x172000), (0x58c000, 0x5b8000), (T.eb i, T.eb i + 24 * T.room i), (T.ub i, T.ub i + 8 * 2 ^ T.bt i)] s t := fun a ha => by
    have a1 := ha _ List.mem_cons_self
    have a2 := ha (0x146000, 0x172000) (by simp)
    have a5 := ha (0x58c000, 0x5b8000) (by simp)
    have a3 := ha (T.eb i, T.eb i + 24 * T.room i) (by simp)
    have a4 := ha (T.ub i, T.ub i + 8 * 2 ^ T.bt i) (by simp)
    dsimp only at a1 a2 a3 a4 a5
    rw [m10, I9.fr a (by simp only [List.forall_mem_cons]; exact ⟨a4, a3, fun _ h => absurd h List.not_mem_nil⟩),
      O8 a (by simp only [List.forall_mem_cons]; exact ⟨a4, fun _ h => absurd h List.not_mem_nil⟩),
      O2 a (by simp only [List.forall_mem_cons]; exact ⟨a1, a2, a5, by omega, fun _ h => absurd h List.not_mem_nil⟩)]
  have ON : MemEqOutside (FrN T i) s t := out_mono OT (by
    simp only [List.forall_mem_cons]
    exact ⟨Or.inr ⟨(T.F + 112, T.F + 144), by simp, le_rfl, le_rfl⟩, Or.inr ⟨(0x130000, 0x190000), by simp, by simp, by simp⟩, Or.inr ⟨(0x58c000, 0x5b8000), by simp, le_rfl, le_rfl⟩, Or.inr ⟨(T.eb i, T.eb i + 24 * T.room i), by simp, le_rfl, le_rfl⟩,
      Or.inr ⟨(T.ub i, T.ub i + 8 * 2 ^ T.bt i), by simp, le_rfl, le_rfl⟩, fun _ h => absurd h List.not_mem_nil⟩)
  obtain ⟨p1, p2, p3⟩ := post_frN hT hi ON
  have f32T : ∀ j < es.length, fld 32 t (T.eb i) j = fld 32 s (T.eb i) j := fun j hj => by
    have : fld 32 t (T.eb i) j = fld 32 s9 (T.eb i) j := by unfold fld lw; rw [m10]
    rw [this, I9.f32 j hj, fld_congr eb8 hj, f32 j hj]
  have bkT : Bkts 48 t (T.ub i) (T.eb i) β es (loneP es out) := fun x hx =>
    ⟨(m10 _).trans (I9.bk x hx).1, Chain.congr (fun k _ => by unfold fld lw; rw [m10]) (I9.bk x hx).2⟩
  have saT : ∀ x < 32, t.getMem (BitVec.ofNat 64 (Tab.sa i + x)) = s.getMem (BitVec.ofNat 64 (Tab.sa i + x)) := fun x hx => outB OT (by omega) (by
    simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, by omega, by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩)
  have hPost : PostB T b i (fun j => j = i) s t rd es nF (loneP es out) := by
    refine ⟨env_frN hT hi ON hE fun r hr => GT r (by revert r; decide), fun r hr => GT r fun h => hr ((by decide : ∀ x ∈ Reg.x1 :: leafClob, x ∈ allClob) r h), p1, p2, t10.pc,
      ⟨(GT _ (by decide)).trans hA.1, (GT _ (by decide)).trans hA.2⟩, p3 hmk, ?_⟩
    refine ⟨(saT 0 (by omega)).trans hN.cnt, (saT 8 (by omega)).trans hnF, hr, h1, h2, EntsAt.congr (fun a _ _ => m10 _) I9.ents, fun j hj => hlt j (List.mem_of_mem_filter hj), hnd.filter _, ?_,
      fun _ j hj hj' => (f32T j hj).trans (hN.nx j hj hj'), fun h4 x hx => ⟨?_, ?_⟩⟩
    · unfold UseB
      by_cases ce : i % 2 = 0
      · rw [if_pos ce] at eβ ⊢
        subst eβ
        have := bkT 0 (by decide)
        rw [inB_zero] at this; exact this
      · rw [if_neg ce] at eβ ⊢
        rw [← eβ]; exact bkT
    · have hlu := hT.lu i hi h4
      rw [outB OT (by omega) (by simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, by omega, by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩)]
      exact (hN.bk x hx).1
    · exact Chain.congr (fun k hk => f32T k (lt_of_lt_of_le (List.mem_range.mp (List.mem_of_mem_filter hk)) hN.le)) (hN.bk x hx).2
  have hz : 2 ^ β = zW T i := by rw [eβ, zW]; split_ifs <;> rfl
  have R4 : RunM M image s3 s4 8 := ⟨5, 8, by omega, le_rfl, r4⟩
  have hTailRun : RunM M image s2 t (52 * out.length + 86 + 3 * zW T i) := by
    refine ((((((((RunM.one r3).tr R4).tr r5).tr t6.run).tr t7.toRun).tr t8.run).tr r9).tr t10.toRun).mn ?_
    rw [hz]; omega
  obtain ⟨nt, kt, hnt, hkt, hrt⟩ := hTailRun
  exact (AmtI.steps (I := I) (k1 := 52 * out.length + 86 + 3 * zW T i) (K := 0) hrt (by omega) hkt
    (AmtI.pure ⟨rfl, hPost, OT⟩)).mono (by omega) fun _ _ _ _ _ x => x

/-! ### A nonce node -/

/-- `m2_nonce`: the nonces that are left. -/
def BatchTipHash (image : Image) (b : Word) : Prop :=
  ∀ {T : Tab}, TabOK T → ∀ (s : MachineState), s.pc = ad b 396 → Env T s →
    ∀ {i n : Nat}, T.tip0 ≤ i → i < 2 * T.tip0 → i.log2 < 2 + T.extra → AtN T s i →
    s.getReg .x25 = BitVec.ofNat 64 n → ∀ {q : Node → Node → Query}, TipAsk T i n q →
    Amt image s (hQuery (q (T.inp i).1 (T.inp i).2)) 66 fun t a _ m =>
      m = 1 ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = nodeLo0 (merkleNodeOf a) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf a) ∧ t.getReg .x12 = 0#64 ∧ RegsPreserved batchHashRegs s t ∧
      MemEqOutside [(0x1000, 0x1060), (T.F + 120, T.F + 128)] s t

/-- Backend-parameterized `BatchTipHash`. -/
def BatchTipHashI {M : MemPred} (I : SimImpl M) (image : Image) (b : Word) : Prop :=
  ∀ {T : Tab}, TabOK T → TabM M T → ∀ (s : MachineState), s.pc = ad b 396 → Env T s →
    ∀ {i n : Nat}, T.tip0 ≤ i → i < 2 * T.tip0 → i.log2 < 2 + T.extra → AtN T s i →
    s.getReg .x25 = BitVec.ofNat 64 n → ∀ {q : Node → Node → Query}, TipAsk T i n q →
    AmtI I image s (hQuery (q (T.inp i).1 (T.inp i).2)) 66 fun t a _ m =>
      m = 1 ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = nodeLo0 (merkleNodeOf a) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf a) ∧ t.getReg .x12 = 0#64 ∧ RegsPreserved batchHashRegs s t ∧
      MemEqOutside [(0x1000, 0x1060), (T.F + 120, T.F + 128)] s t

theorem BatchTipHash.toI (h : BatchTipHash image b) : BatchTipHashI SimImpl.plain image b :=
  fun {_} hT _ s hpc hE {_ _} hi1 hi2 hd hA h25 {_} hq => h hT s hpc hE hi1 hi2 hd hA h25 hq

theorem nonce_loop {I : SimImpl M} (tipHash : BatchTipHashI I image b) (plain : Signer.Plain c) {dead : Prop} (hc : BatchAt image b patch dead) (hT : TabOK T) (hM : TabM M T) {i k x rd : Nat} (hi : T.Nd i) (hF : Fits T c (.tip T.R) i k x) :
    ∀ (m : Nat) (s : MachineState) (es : List PEnt), es.length + m = T.R → s.pc = ad b 125 → Env T s → AtS T s i es.length → NodeL T s i rd es →
    AmtI I image s (tipsP c k x m es) (87 * m + 1) fun u es' _ n => n = m ∧ es'.length = T.R ∧ u.pc = ad b 129 ∧ Env T u ∧ AtS T u i T.R ∧ NodeL T u i rd es' ∧ RegsPreserved allClob s u ∧
      MemEqOutside (FrN T i) s u
  | 0, s, es, hm, hpc, hE, hA, hN => by
    have hR := hT.R
    have hMem : MEMORY_BYTES = 2 ^ 24 := rfl
    obtain ⟨t, t1, m1⟩ := u125 (M := M) hc.search s hpc
    rw [hA.2.2, hE.s5, tn (by omega), tn (by omega), if_neg (by omega)] at t1
    have k1 : ∀ r, t.getReg r = s.getReg r := fun r => t1.regs r (by simp)
    refine AmtI.steps (I := I) (k1 := 1) (K := 0) t1.run le_rfl le_rfl (AmtI.pure ?_)
    exact ⟨rfl, by omega, t1.pc, Env.frameB hT hE (fun r _ => k1 r) fun a _ _ _ => m1 _, ⟨⟨(k1 _).trans hA.1.1, (k1 _).trans hA.1.2⟩, (k1 _).trans hA.2.1, by rw [k1, hA.2.2]; congr 1⟩,
      hN.congr (m1 _) (fun _ _ _ => m1 _) (fun _ _ _ => m1 _), fun r _ => k1 r, fun a _ => m1 a⟩
  | m + 1, s, es, hm, hpc, hE, hA, hN => by
    have hR := hT.R
    have hMem : MEMORY_BYTES = 2 ^ 24 := rfl
    have F0 := hT.F
    have e0 := hT.eb i hi
    have l0 := hT.lb i hi
    have i2 := hi.2
    have tp := hT.tip0.2
    obtain ⟨f1, f2, -, f4, f5⟩ := hF
    have hroom : T.room i = T.R := if_neg (by omega)
    have hsa : 0x110000 ≤ Tab.sa i ∧ Tab.sa i + 32 ≤ 0x120000 := by unfold Tab.sa; omega
    obtain ⟨s1, t1, m1⟩ := u125 (M := M) hc.search s hpc
    rw [hA.2.2, hE.s5, tn (by omega), tn (by omega), if_pos (by omega)] at t1
    obtain ⟨s2, r2, q2, ra2, g2, m2⟩ := callB (M := M) hc 126 396 0x438000ef#32 _ rfl rfl (by decide) s1 t1.pc
    have G2 : RegsPreserved [.x1] s s2 := t1.regs.trans g2 (by decide) (fun _ h => h)
    have M2 : ∀ a, s2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
    have E2 : Env T s2 := Env.frameB hT hE (fun r hr => G2 r (by revert r; decide)) fun a _ _ _ => M2 _
    have H := tipHash hT hM s2 q2 E2 f1 f2 (log2_lt hT hi) ⟨(G2 _ (by decide)).trans hA.1.1, (G2 _ (by decide)).trans hA.1.2⟩ ((G2 _ (by decide)).trans hA.2.2) (f5 es.length (by omega))
    have et : tipsP c k x (m + 1) es = hQuery (c.ask k x es.length (T.inp i).1 (T.inp i).2) >>= fun a => tipsP c k x m (es ++ [⟨merkleNodeOf a, 0, 0, 0⟩]) := by
      rw [tipsP, tipP, f4, bind_assoc]; simp only [pure_bind, plain k x]
    rw [et]
    refine (AmtI.steps (I := I) (k1 := 2) (K := 87 * m + 86) (t1.run.trans r2) le_rfl le_rfl (AmtI.bind H (by omega) ?_)).mono (by omega) fun _ _ _ _ _ h => h
    rintro s3 a k3 n3 hk3 ⟨hn3, q3, v10, v11, v12, g3, o3⟩
    rw [ra2, adEven1 hc.search] at q3
    have far3 : ∀ y, y < MEMORY_BYTES → (0x1060 ≤ y ∧ y < T.F + 112) → s3.getMem (BitVec.ofNat 64 y) = s.getMem (BitVec.ofNat 64 y) := fun y hy h => (outB o3 hy (by
      simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩)).trans (M2 _)
    obtain ⟨s4, r4, q4, ra4, g4, m4⟩ := callB (M := M) hc 127 420 0x494000ef#32 _ rfl rfl (by decide) s3 q3
    have G4 : RegsPreserved (.x1 :: batchHashRegs) s s4 := (G2.trans g3 (by decide) (by decide) : RegsPreserved (.x1 :: batchHashRegs) s s3).trans g4 (fun _ h => h) (by decide)
    have E4 : Env T s4 := Env.frameB hT E2 (fun r hr => by rw [G4 r (by revert r; decide), G2 r (by revert r; decide)]) fun y hy h _ => (m4 _).trans (outB o3 hy (by
      unfold Scr at h; simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩))
    have N4 : NodeL T s4 i rd es := hN.congr ((m4 _).trans (far3 _ (by omega) (by omega))) (fun y h1 h2 => (m4 _).trans (far3 _ (by omega) (by omega))) fun y h1 h2 =>
      (m4 _).trans (far3 _ (by omega) (by omega))
    obtain ⟨s5, ⟨n5, k5, l5, l5', r5⟩, A5, -, N5, q5, g5, o5⟩ := shared_append_specM hc.toSrCold hT hM s4 i rd es ⟨merkleNodeOf a, 0, 0, 0⟩ q4 E4 hi
      ⟨⟨(G4 _ (by decide)).trans hA.1.1, (G4 _ (by decide)).trans hA.1.2⟩, (G4 _ (by decide)).trans hA.2.1, (G4 _ (by decide)).trans hA.2.2⟩ N4 (by omega)
      ((g4 _ (by decide)).trans v10) ((g4 _ (by decide)).trans v11) (merkle_hiBit_zero (inMerkle_merkleNodeOf a)) ((g4 _ (by decide)).trans v12) (by dsimp only; omega) (by dsimp only; omega)
    rw [ra4, adEven1 hc.search] at q5
    obtain ⟨s6, t6, m6⟩ := u128 (M := M) hc.search s5 q5
    have k6 : ∀ r, s6.getReg r = s5.getReg r := fun r => t6.regs r (by simp)
    have G6 : RegsPreserved allClob s s6 := fun r hr => by
      have key : ∀ x ∈ [Reg.x5, .x6, .x13, .x25] ++ (.x1 :: batchHashRegs), x ∈ allClob := by decide
      rw [k6, g5 r (fun h => hr (key r (List.mem_append_left _ h))), G4 r (fun h => hr (key r (List.mem_append_right _ h)))]
    have O6 : MemEqOutside (FrN T i) s s6 := fun y hy => by
      have a1 := hy _ List.mem_cons_self
      have a2 := hy (T.F + 112, T.F + 144) (by simp)
      have a3 := hy (T.eb i, T.eb i + 24 * T.room i) (by simp)
      have a4 := hy (Tab.sa i, Tab.sa i + 32) (by simp)
      dsimp only at a1 a2 a3 a4
      rw [m6, o5 y (by simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩), m4,
        o3 y (by simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩), M2]
    have E6 : Env T s6 := env_frN hT hi O6 hE fun r hr => by
      rw [k6, g5 r (by revert r; decide), G4 r (by revert r; decide)]
    have ll : (es ++ [(⟨merkleNodeOf a, 0, 0, 0⟩ : PEnt)]).length = es.length + 1 := by simp
    have IH := nonce_loop tipHash plain hc hT hM hi ⟨f1, f2, rfl, f4, f5⟩ m s6 (es ++ [⟨merkleNodeOf a, 0, 0, 0⟩]) (by omega) t6.pc E6
      ⟨⟨(k6 _).trans A5.1.1, (k6 _).trans A5.1.2⟩, (k6 _).trans A5.2.1, by rw [k6, A5.2.2, ll]⟩ (N5.congr (m6 _) (fun _ _ _ => m6 _) (fun _ _ _ => m6 _))
    refine (AmtI.steps (I := I) (k1 := 19) (K := 87 * m + 1) (Q := fun u es' _ n => n = m ∧ es'.length = T.R ∧ u.pc = ad b 129 ∧ Env T u ∧ AtS T u i T.R ∧ NodeL T u i rd es' ∧ RegsPreserved allClob s6 u ∧
      MemEqOutside (FrN T i) s6 u) ((MSteps.trans r4 r5).trans t6.run) (by omega) (by omega) IH).mono (by omega) ?_
    rintro u es' ku n _ ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩
    exact ⟨by omega, b2, b3, b4, b5, b6, G6.trans b7 (fun _ h => h) (fun _ h => h), fun y hy => (b8 y hy).trans (O6 y hy)⟩

/-- **`TipStmtI`.** -/
theorem tips_of_walkI {I : SimImpl M} {sC : Nat → Nat} {dead : Prop} (tipHash : BatchTipHashI I image b)
    (walk : ∀ T : Tab, T.few = false → ∃ δ, WalkCold image b T δ dead)
    (hso : SortOps I image b sC)
    (hc : BatchAt image b patch dead) (hL : ∀ T, TabOK T → TabM M T → LinkSpecBM image b T M) : TipStmtI I image b dead sC := by
  intro T c i k x es s plain small hT hM hdead hLim hE hi hF hpc hA hmk hN hle
  have hMem : MEMORY_BYTES = 2 ^ 24 := rfl
  have hES : aES = 0x130000 := rfl
  have hR := hT.R
  have F0 := hT.F
  have e0 := hT.eb i hi
  have l0 := hT.lb i hi
  have i2 := hi.2
  have tp := hT.tip0.2
  have hsa : 0x110000 ≤ Tab.sa i ∧ Tab.sa i + 32 ≤ 0x118000 := by unfold Tab.sa; omega
  have esa : s.getReg .x22 + (s.getReg .x8) <<< 5 = BitVec.ofNat 64 (Tab.sa i) := by
    rw [hE.s6, hA.1, bv_shl_ofNat_eq _ 5 (by decide) (by omega), ad8]; unfold Tab.sa; congr 1; omega
  obtain ⟨s1, t1, -, x24, x25, m1⟩ := u122 (M := M) hc.search s hpc (by rw [esa]; exact hM.okLo (by unfold Tab.sa; omega) (by omega))
  rw [esa] at x24 x25
  rw [hN.cnt] at x25
  have E1 : Env T s1 := Env.frameB hT hE (fun r hr => t1.regs r (by revert r; decide)) fun a _ _ _ => m1 _
  have H := nonce_loop (rd := es.length) tipHash plain hc hT hM hi hF (T.R - es.length) s1 es (by omega) t1.pc E1 ⟨⟨(t1.keep .x8).trans hA.1, (t1.keep .x9).trans hA.2⟩, x24, x25⟩
    (hN.congr (m1 _) (fun _ _ _ => m1 _) (fun _ _ _ => m1 _))
  rw [← bind_pure (tipsP c k x (T.R - es.length) es)]
  refine (AmtI.steps (I := I) (k1 := 3) (K := 87 * (T.R - es.length) + 1 + (4 * T.R + 4 + (tailCOf sC T.R T.R + 3 + 3 * zW T i))) t1.run le_rfl le_rfl (AmtI.bind H (by omega) ?_)).mono
    (by unfold wTipOf cEnt; omega) fun _ _ _ _ _ h => h
  rintro s2 es' k2 n2 hk2 ⟨hn2, hlen, q2, E2, A2, N2, g2, o2⟩
  -- the length of the complete list, and MS_ES
  have esa8 : s2.getReg .x24 + 8#64 = BitVec.ofNat 64 (Tab.sa i + 8) := by rw [A2.2.1, ad8]
  obtain ⟨s3, t3, y5, y26, m3⟩ := u129 (M := M) hc.search s2 q2 (by rw [esa8]; exact hM.okLo (by unfold Tab.sa; omega) (by omega))
  rw [esa8, A2.2.2] at m3
  obtain ⟨s4, t4, z26, w4, o4⟩ := fillES hM.lo hc.search (T.R - 1) (a := aES) (i := 0) (n := T.R) t3.pc y5 y26 ((t3.keep .x25).trans A2.2.2) (by omega) (by decide) (by omega) (by omega)
  rw [show T.R - 1 + 1 = T.R by omega] at t4 w4 o4
  obtain ⟨s5, t5, m5⟩ := u136 (M := M) hc.search s4 t4.pc
  have k5 : RegsPreserved [.x5, .x26] s2 s5 := fun r hr => by rw [t5.regs r (by simp), t4.regs r hr, t3.regs r hr]
  have o3 : MemEqOutside [(Tab.sa i + 8, Tab.sa i + 16)] s2 s3 := out1 m3 (by omega) le_rfl (by omega)
  have O5 : MemEqOutside [(Tab.sa i + 8, Tab.sa i + 16), (aES, aES + 8 * T.R)] s2 s5 := fun a ha => by
    rw [m5, o4 a (by simp only [List.forall_mem_cons]; exact ⟨ha (aES, aES + 8 * T.R) (by simp), fun _ h => absurd h List.not_mem_nil⟩),
      o3 a (by simp only [List.forall_mem_cons]; exact ⟨ha _ List.mem_cons_self, fun _ h => absurd h List.not_mem_nil⟩)]
  have far5 : ∀ y, y < MEMORY_BYTES → (y < Tab.sa i + 8 ∨ 0x190000 ≤ y) → s5.getMem (BitVec.ofNat 64 y) = s2.getMem (BitVec.ofNat 64 y) := fun y hy h => outB O5 hy (by
    simp only [List.forall_mem_cons, aES]; exact ⟨by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩)
  have O5' : MemEqOutside (FrN T i) s s5 := fun a ha => by
    have a1 := ha (0x130000, 0x190000) (by simp)
    have a2 := ha (Tab.sa i, Tab.sa i + 32) (by simp)
    dsimp only at a1 a2
    rw [O5 a (by simp only [List.forall_mem_cons, aES]; exact ⟨by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩), o2 a ha, m1]
  have G5 : RegsPreserved allClob s s5 := (t1.regs.trans g2 (by decide) (fun _ h => h)).trans k5 (fun _ h => h) (by decide)
  have E5 : Env T s5 := Env.frameB hT E2 (fun r hr => k5 r (by revert r; decide)) fun a ha _ h => outB O5 ha (by
    simp only [List.forall_mem_cons, aES]; exact ⟨by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩)
  have hroom := N2.room
  obtain ⟨_, hw⟩ := walk T (hF.2.2.2.2 0 hT.R.1).1
  have htail := tail_specI hw hso hc hdead hL i es.length T.R es' (List.range es'.length) s5 hT hM E5 hi t5.pc ⟨(k5 _ (by decide)).trans A2.1.1, (k5 _ (by decide)).trans A2.1.2⟩
    ((post_frN hT hi O5').2.2 hmk) (by rw [k5 _ (by decide), A2.2.2, hlen]) (by rw [t5.regs _ (by simp), z26, List.length_range, hlen])
    (N2.congr (far5 _ (by omega) (by omega)) (fun y h1 h2 => far5 _ (by omega) (by omega)) fun y h1 h2 => far5 _ (by omega) (by omega))
    (by rw [m5, o4 _ (by simp only [List.forall_mem_cons, aES]; exact ⟨by rw [tn (by omega)]; omega, fun _ h => absurd h List.not_mem_nil⟩), m3, if_pos rfl]) hle (by omega) (by omega)
    (fun j hj => by
      rw [List.length_range, hlen] at hj
      rw [m5, w4 j hj, List.getElem_range]; exact congrArg _ (Nat.zero_add j))
    (by rw [List.length_range]; omega) (fun j hj => List.mem_range.mp hj) List.nodup_range
  rw [List.length_range, hlen] at htail
  rw [← pure_bind () (fun _ => pure es')]
  refine (AmtI.steps (I := I) (k1 := 4 * T.R + 4) (K := tailCOf sC T.R T.R + 3 + 3 * zW T i)
    ((t3.run.trans t4.run).trans t5.run) (by omega) (by omega)
    (AmtI.bind htail le_rfl ?_)).mono (by omega) fun _ _ _ _ _ h => h
  rintro u _ _ _ _ ⟨rfl, P, _⟩
  exact AmtI.pure ⟨by omega, hlen, P.env, G5.trans P.regs (fun _ h => h) (fun _ h => h), fun a ha => (P.mem a ha).trans ((post_frN hT hi O5').1 a ha),
    fun a a1 a2 a3 a4 => (P.chg a a1 a2 a3 a4).trans ((post_frN hT hi O5').2.1 a a1 a2 a3 a4), P.pc, P.at_, P.mark, by rw [hlen]; exact P.node⟩

/-- **`TipStmt`.** -/
theorem tips_of_walk (tipHash : BatchTipHash image b)
    (walk : ∀ T : Tab, T.few = false → ∃ δ, WalkAt image b T δ)
    (hc : BatchAt image b patch) (hL : ∀ T, TabOK T → LinkSpecB image b T) : TipStmt image b := by
  have hcs : CodeAt image (ad (ad b 495) 6) CODE_sort := by
    let T0 : Tab := ⟨0, 0, 0, false, fun _ _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, 0, 0, 0, 0, {}⟩
    obtain ⟨_, w⟩ := walk T0 rfl
    exact w.codeSort
  exact (tips_of_walkI tipHash.toI (fun T hf => let ⟨δ, w⟩ := walk T hf; ⟨δ, w.toCold⟩)
    (SortOps.ofCode SimImpl.plain hcs) hc fun T hT _ =>
    fun s i j f B β es L h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 =>
      let ⟨t, ⟨k, y, lk, ly, r⟩, rs⟩ := hL T hT s i j f B β es L h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
      ⟨t, ⟨k, y, lk, ly, Steps.toMSteps_any r⟩, rs⟩).toTipStmt

end ShrincsGolfCandidate.S2769.Machine.Sr

end E1SrUse

section E1SrJoin

/-!
# Tree search, second phase: a join below the root (`JoinStmt`)

`join_stmt : MoreStmtB image b T → UseStmt image b T → TailStmt image b T → JoinAt image b T`.

`MoreStmtB` (SrMore): `m2_join` to `m2_full`. `UseStmt` (SrBatchX): `m2_full` to `m2_lists`. `TailStmt` (SrUse): `m2_lists` to `m2_next`.

The signer spends up to 53 cycles on an ordinary join. The first pass
therefore allows 137 cycles per new entry, including 17 for dispatch.
At most n entries are new, so wJoin absorbs the extra cycle per entry
and the three extra cycles for the twin check. The second pass still
fits cEnt. Both images retain the same entry and half-step charges.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

variable {image : Image} {b : Word} {T : Tab} {c : Ctx}

/-! ### Cycles -/

theorem tailC_mono {m m' u u' : Nat} (h : m ≤ m') (h' : u ≤ u') : tailC m u ≤ tailC m' u' := by
  unfold tailC
  have h1 : Nat.clog 2 m * (16 * m + 21) ≤ Nat.clog 2 m' * (16 * m' + 21) := Nat.mul_le_mul (Nat.clog_mono_right 2 h) (by omega)
  omega

theorem tailCOf_mono {sC : Nat → Nat} (hmono : ∀ {m₁ m₂}, m₁ ≤ m₂ → sC m₁ ≤ sC m₂) {m m' u u' : Nat} (h : m ≤ m') (h' : u ≤ u') : tailCOf sC m u ≤ tailCOf sC m' u' := by
  unfold tailCOf
  have := hmono h
  omega

/-- The sum for one node, parameterized by sort cost `sC`. -/
theorem join_cyc_of {sC : Nat → Nat} (hmono : ∀ {m₁ m₂}, m₁ ≤ m₂ → sC m₁ ≤ sC m₂) {n a e h z nx nu f m u : Nat} (h1 : e ≤ n) (h2 : nx ≤ 2 * a) (h3 : nu ≤ a) (h4 : f ≤ n) (h5 : m ≤ 2 * n) (h6 : u ≤ n) :
    137 * (n - e) + cHlf * h + 27 + (3 * nx + 164 * nu + 48 * f + cEnt * n + 51 + (tailCOf sC m u + 3 + 3 * z)) ≤ cEnt * (2 * n - e) + cHlf * h + wJoinOf sC n a + 3 * z := by
  have := tailCOf_mono hmono h5 h6
  unfold wJoinOf cEnt cHlf; omega

/-- The sum for one node. -/
theorem join_cyc {n a e h z nx nu f m u : Nat} (h1 : e ≤ n) (h2 : nx ≤ 2 * a) (h3 : nu ≤ a) (h4 : f ≤ n) (h5 : m ≤ 2 * n) (h6 : u ≤ n) :
    137 * (n - e) + cHlf * h + 27 + (3 * nx + 164 * nu + 48 * f + cEnt * n + 51 + (tailC m u + 3 + 3 * z)) ≤ cEnt * (2 * n - e) + cHlf * h + wJoin n a + 3 * z := by
  have := tailC_mono h5 h6
  unfold wJoin cEnt cHlf; omega

/-! ### Frames -/

/-- What the parts before `m2_lists` write: scratch, work arrays, the state of `i`, entries and lazy buckets. -/
abbrev JR (T : Tab) (i : Nat) : List (Nat × Nat) := (0x118000, 0x190000) :: MR T i

theorem mr_jr {i : Nat} {s t : MachineState} (h : MemEqOutside (MR T i) s t) : MemEqOutside (JR T i) s t := fun a ha => h a fun r hr => ha r (List.mem_cons_of_mem _ hr)
theorem xr_jr {i : Nat} {s t : MachineState} (h : MemEqOutside (XR T i) s t) : MemEqOutside (JR T i) s t := outSub h (by
  simp only [List.forall_mem_cons]
  exact ⟨⟨(0x1000, 0x1060), by simp, le_rfl, le_rfl⟩, ⟨(T.F + 112, T.F + 144), by simp, le_rfl, le_rfl⟩, ⟨(Tab.sa i, Tab.sa i + 32), by simp, by dsimp only; omega, by dsimp only; omega⟩,
    ⟨(0x118000, 0x190000), by simp, le_rfl, le_rfl⟩, ⟨(T.eb i, T.eb i + 24 * T.room i), by simp, le_rfl, le_rfl⟩, fun _ h => absurd h List.not_mem_nil⟩)

/-- All of it is allowed at a join. -/
theorem jr_post (hT : TabOK T) {i : Nat} (hi : T.Nd i) (hj : i < T.tip0) {s t : MachineState} (h : MemEqOutside (JR T i) s t) :
    MemEqOutside (WrB T) s t ∧ ChgB T (fun j => j = i ∨ j = 2 * i ∨ j = 2 * i + 1) s t := by
  have i2 := hi.1
  have tp := hT.tip0.2
  have n0 : T.Nd (2 * i) := ⟨by omega, by omega⟩
  have n1 : T.Nd (2 * i + 1) := ⟨by omega, by omega⟩
  have e := hT.eb _ hi
  have e0 := hT.eb _ n0
  have e1 := hT.eb _ n1
  have l0 := hT.lb _ n0
  have l1 := hT.lb _ n1
  have hsa : 0x110000 ≤ Tab.sa i ∧ Tab.sa i + 32 ≤ 0x118000 := by unfold Tab.sa; omega
  refine ⟨fun a ha => h a ?_, fun a ha h1 h2 h3 => outB h ha ?_⟩
  · have a0 := ha (0x1000, 0x1060) (by simp)
    have a1 := ha (0x110000, srTabHi) (by simp)
    have a2 := ha (T.F + 112, T.F + 144) (by simp)
    dsimp only at a0 a1 a2
    simp only [List.forall_mem_cons]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩
  · have o := h3 i (by omega) (by omega) (Or.inl rfl)
    have o0 := h3 (2 * i) (by omega) (by omega) (Or.inr (Or.inl rfl))
    have o1 := h3 (2 * i + 1) (by omega) (by omega) (Or.inr (Or.inr rfl))
    have b1 : ¬ (T.eb i ≤ a ∧ a < T.eb i + 24 * T.room i) := fun x => o (Or.inr ⟨hi, Or.inl x⟩)
    have b2 : ¬ (Tab.sa i ≤ a ∧ a < Tab.sa i + 32) := fun x => o (Or.inl x)
    have b3 : ¬ (T.eb (2 * i) ≤ a ∧ a < T.eb (2 * i) + 24 * T.room (2 * i)) := fun x => o0 (Or.inr ⟨n0, Or.inl x⟩)
    have b4 : ¬ (T.lb (2 * i) ≤ a ∧ a < T.lb (2 * i) + 8 * 2 ^ T.bt (2 * i)) := fun x => o0 (Or.inr ⟨n0, Or.inr (Or.inl x)⟩)
    have b5 : ¬ (T.eb (2 * i + 1) ≤ a ∧ a < T.eb (2 * i + 1) + 24 * T.room (2 * i + 1)) := fun x => o1 (Or.inr ⟨n1, Or.inl x⟩)
    have b6 : ¬ (T.lb (2 * i + 1) ≤ a ∧ a < T.lb (2 * i + 1) + 8 * 2 ^ T.bt (2 * i + 1)) := fun x => o1 (Or.inr ⟨n1, Or.inr (Or.inl x)⟩)
    unfold Scr at h1
    simp only [List.forall_mem_cons]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩

/-- The usable buckets of a child are not in `MR`. -/
theorem ub_mr (hT : TabOK T) {i e : Nat} (hi : T.Nd i) (hj : i < T.tip0) (he : e < 2) {s t : MachineState} (h : MemEqOutside (MR T i) s t) :
    ∀ x < 2 ^ T.bt (2 * i + e), t.getMem (BitVec.ofNat 64 (T.ub (2 * i + e) + 8 * x)) = s.getMem (BitVec.ofNat 64 (T.ub (2 * i + e) + 8 * x)) := fun x hx => by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have i2 := hi.1
  have tp := hT.tip0.2
  have F0 := hT.F
  have n0 : T.Nd (2 * i) := ⟨by omega, by omega⟩
  have n1 : T.Nd (2 * i + 1) := ⟨by omega, by omega⟩
  have ne : T.Nd (2 * i + e) := ⟨by omega, by omega⟩
  have e' := hT.eb _ hi
  have e0 := hT.eb _ n0
  have e1 := hT.eb _ n1
  have u := hT.ub _ ne
  have hsa : 0x110000 ≤ Tab.sa i ∧ Tab.sa i + 32 ≤ 0x118000 := by unfold Tab.sa; omega
  have own : Own T (2 * i + e) (T.ub (2 * i + e) + 8 * x) := Or.inr ⟨ne, Or.inr (Or.inr ⟨by omega, by omega⟩)⟩
  have key : ∀ d < 2, ¬ (T.lb (2 * i + d) ≤ T.ub (2 * i + e) + 8 * x ∧ T.ub (2 * i + e) + 8 * x < T.lb (2 * i + d) + 8 * 2 ^ T.bt (2 * i + d)) := fun d hd hx' => by
    by_cases c : d = e
    · subst c
      have := hT.lu _ ne (by omega); omega
    · have := hT.sep (2 * i + d) (2 * i + e) _ (by omega) (by omega) (by omega) (by omega) (Or.inr ⟨⟨by omega, by omega⟩, Or.inr (Or.inl hx')⟩) own
      omega
  have k0 := key 0 (by omega)
  have k1 := key 1 (by omega)
  rw [Nat.add_zero] at k0
  refine outB h (by omega) ?_
  simp only [List.forall_mem_cons]
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩

/-! ### The node -/

theorem join_stmtI {M : MemPred} {I : SimImpl M} {sC : Nat → Nat} (hmono : ∀ {m₁ m₂}, m₁ ≤ m₂ → sC m₁ ≤ sC m₂) (hMo : MoreStmtBI I image b T) (hUs : UseStmtI I image b T) (hTa : TailStmtI I image b T sC) : JoinAtI I image b T sC := by
  intro c i k x a l r nl nr ul ur es st q s plain small hT hM hLim hE hi hj hq hpc hA hmk hN hst hW hI hDl hDr h1 h2 h3 h4 h5
  have hMem : MEMORY_BYTES = 2 ^ 24 := rfl
  have q1 : aMK = 0x124000 := rfl
  have i2 := hi.1
  have tp := hT.tip0.2
  have F0 := hT.F
  have n0 : T.Nd (2 * i) := ⟨by omega, by omega⟩
  have n1 : T.Nd (2 * i + 1) := ⟨by omega, by omega⟩
  have e' := hT.eb _ hi
  have l' := hT.lb _ hi
  have e0 := hT.eb _ n0
  have e1 := hT.eb _ n1
  have u0 := hT.ub _ n0
  have u1 := hT.ub _ n1
  have l0 := hT.lb _ n0
  have l1 := hT.lb _ n1
  have r0 := hDl.room
  have r1 := hDr.room
  have m0 := hLim.kid _ n0 (by omega)
  have m1 := hLim.kid _ n1 (by omega)
  have hcap := hLim.cap i hi hj
  have hroom : T.room i = 2 * T.cap i := if_pos hj
  have hsa : 0x110000 ≤ Tab.sa i ∧ Tab.sa i + 32 ≤ 0x118000 := by unfold Tab.sa; omega
  have hsa0 : 0x110000 ≤ Tab.sa (2 * i) ∧ Tab.sa (2 * i) + 32 ≤ 0x118000 ∧ Tab.sa i + 32 ≤ Tab.sa (2 * i) := by unfold Tab.sa; omega
  have hp0 : 0 < 2 ^ T.bt (2 * i) := by positivity
  have hul := hDl.use
  have hur := hDr.use
  unfold UseB at hul hur
  rw [if_pos (by omega)] at hul
  rw [if_neg (by omega)] at hur
  have hle := hI.len
  unfold nodeP
  refine AmtPI.mono (I := I) (K := 137 * (T.cap i - es.length) + cHlf * (nl + nr - st) + 27 + (3 * l.es.length + 164 * ul.length + 48 * T.cap i + cEnt * T.cap i + 51 +
    (tailCOf sC (2 * T.cap i) (T.cap i) + 3 + 3 * zW T i))) ?_ (join_cyc_of hmono hle h3 h4 le_rfl le_rfl le_rfl) fun _ _ _ h => h
  -- m2_more
  refine AmtPI.bind (hMo c i k x es.length l r nl nr es st q s plain hT hM hE hi hj hq hpc hA hN hst hW hI hDl.full hDr.full hDl.le hDr.le (hDl.k (by omega)) (hDr.k (by omega)) h5) ?_
  rintro u F mu ⟨pu, Eu, Gu, Ou, Au, Nu, ⟨st', q', Iu⟩, Lu, xu, fu, yu, gu⟩
  have hF := Iu.len
  have mu' : MarkZ u := fun j hj => by
    rw [outB Ou (by omega) (by
      simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩)]
    exact hmk j hj
  have cu := (outB Ou (a := Tab.sa (2 * i)) (by omega) (by
    simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩)).trans hDl.cnt
  have Lu' : UseB T u (2 * i) l.es ul := by
    unfold UseB; rw [if_pos (by omega)]
    exact ⟨(ub_mr hT (e := 0) hi hj (by omega) Ou 0 hp0).trans hul.1, hul.2.congr fun j hj => fu j (hDl.lt j hj)⟩
  have Ru : UseB T u (2 * i + 1) r.es ur := by
    unfold UseB; rw [if_neg (by omega)]
    exact fun y hy => ⟨(ub_mr hT (e := 1) hi hj (by omega) Ou y hy).trans (hur y hy).1, (hur y hy).2.congr fun j hj => gu j (hDr.lt j (List.mem_of_mem_filter hj))⟩
  -- m2_full to m2_lists
  refine AmtPI.bind (AmtPI.mono (hUs c i k x es.length l r nl nr ul ur F st' q' u plain small hT hM hLim Eu hi hj hq pu Au mu' Nu Iu hDl.le hDr.le cu xu yu r0 r1 Lu' hDl.lt hDl.nodup Ru hDr.lt hDr.nodup)
    (by omega) fun _ _ _ h => h) ?_
  rintro w ⟨es', out⟩ mw ⟨pw, Ew, Gw, Ow, Aw, kw, Nw, fw, sw, aw, dw, ow, Lw, hsz, hol⟩
  dsimp only at Aw Nw sw aw dw ow Lw hsz hol
  -- m2_lists
  have htail := hTa i es.length F.length es' out w hT hM Ew hi pw Aw.1 kw Aw.2.2 sw Nw fw (by omega) (by omega) (by omega) aw (by omega) ow dw
  have hK := tailCOf_mono hmono hsz hol
  dsimp only
  rw [← pure_bind () (fun _ => pure (es', F.length, loneP es' out))]
  refine AmtPI.mono (AmtPI.bind (K2 := 0) (AmtPI.mono (K' := tailCOf sC (2 * T.cap i) (T.cap i) + 3 + 3 * zW T i) htail (by omega) fun _ _ _ x => x) ?_) (by omega) fun _ _ _ x => x
  rintro z _ _ ⟨rfl, Pz, Oz⟩
  refine AmtPI.pure ?_
  have Osw : MemEqOutside (JR T i) s w := fun a ha => (xr_jr Ow a ha).trans (mr_jr Ou a ha)
  obtain ⟨j1, j2⟩ := jr_post hT hi hj Osw
  -- the children after the last two parts
  have kid : ∀ e < 2, ∀ y, T.eb (2 * i + e) ≤ y → y < T.eb (2 * i + e) + 24 * T.room (2 * i + e) → z.getMem (BitVec.ofNat 64 y) = u.getMem (BitVec.ofNat 64 y) := fun e he y y1 y2 => by
    have ne : T.Nd (2 * i + e) := ⟨by omega, by omega⟩
    have ee := hT.eb _ ne
    have ow : Own T (2 * i + e) y := Or.inr ⟨ne, Or.inl ⟨y1, y2⟩⟩
    have uu := hT.ub _ hi
    have nt : ¬ (T.eb i ≤ y ∧ y < T.eb i + 24 * T.room i) := fun hy => by
      have := hT.sep i (2 * i + e) y (by omega) hi.2 (by omega) ne.2 (Or.inr ⟨hi, Or.inl hy⟩) ow
      omega
    rw [outB Oz (by omega) (by simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, by omega, by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩),
      outB Ow (by omega) (by simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, by omega, by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩)]
  have hlo : (loneP es' out).length ≤ out.length := List.length_filter_le _ _
  refine ⟨⟨Pz.env, (Gu.trans Gw (fun _ h => h) (fun _ h => h)).trans Pz.regs (fun _ h => h) (fun _ h => h), fun a ha => (Pz.mem a ha).trans (j1 a ha), fun a a1 a2 a3 a4 => ?_, Pz.pc, Pz.at_, Pz.mark, Pz.node⟩,
    xu.congr fun y h1 h2 => kid 0 (by omega) y h1 (by rw [Nat.add_zero]; omega), yu.congr fun y h1 h2 => kid 1 (by omega) y h1 (by omega), by dsimp only; omega, hF, by dsimp only; omega,
    by dsimp only; omega, hsz⟩
  exact (Pz.chg a a1 a2 a3 fun j c1 c2 c3 => a4 j c1 c2 (Or.inl c3)).trans (j2 a a1 a2 a3 a4)

theorem join_stmt (hMo : MoreStmtB image b T) (hUs : UseStmt image b T) (hTa : TailStmt image b T) : JoinAt image b T :=
  (join_stmtI (I := SimImpl.plain) (sC := sCStd) sCStd_mono
    (fun c i k x rd l r nl nr es st q s hp hT _ => hMo c i k x rd l r nl nr es st q s hp hT)
    (fun c i k x rd l r nl nr ul ur F st q s hp hs hT _ => hUs c i k x rd l r nl nr ul ur F st q s hp hs hT)
    (TailStmtM.toI fun i rd nF es out s hT _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 =>
      let ⟨t, ⟨k, y, lk, ly, r⟩, rs⟩ := hTa i rd nF es out s hT h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
      ⟨t, ⟨k, y, lk, ly, Steps.toMSteps_any r⟩, rs⟩)).toJoinAt

end ShrincsGolfCandidate.S2769.Machine.Sr

end E1SrJoin

section E1SrBatchAll

/-! # Tree search, second phase, with the walk from SrSum -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.Specs

variable {M : MemPred} {image : Image} {b : Word}

theorem tip_stmtI {I : SimImpl M} (tipHash : BatchTipHashI I image b) (hc : SrAt image b)
    (hL : ∀ T, TabOK T → TabM M T → LinkSpecBM image b T M) : TipStmtI I image b :=
  tips_of_walkI tipHash (fun T _ => ⟨0, (hc.walk T).toCold⟩)
    (SortOps.ofCode I (by rw [← code_twins]; exact CodeAt.sub hc.twins 6 72 (by decide))) hc.batch hL

theorem join_of_walkI {I : SimImpl M} {sC : Nat → Nat} {patch : BitVec 32} {T : Tab} {δ : Nat} {dead : Prop}
    (walk : WalkCold image b T δ dead) (hso : SortOps I image b sC)
    (hc : BatchAt image b patch dead) (hdead : T.tip0 ≠ 412 → dead) (joinHash : JoinHashAtI I image b T 53) : JoinAtI I image b T sC :=
  join_stmtI hso.mono (more_stmtI joinHash hc hdead) (use_stmtI joinHash hc hdead)
    (tail_specI walk hso hc hdead fun _ h hM => shared_link_specBM hc.toSrCold h hM)

theorem join_allI {I : SimImpl M} (joinHash : BatchJoinHashI I image b) (hc : SrAt image b) : JoinStmtI I image b :=
  fun T => join_of_walkI (hc.walk T).toCold
    (SortOps.ofCode I (by rw [← code_twins]; exact CodeAt.sub hc.twins 6 72 (by decide)))
    hc.batch (fun _ => trivial) joinHash.bound

theorem tip_coldSignI {I : SimImpl M} {sC : Nat → Nat} {dead : Prop} (hc : SrColdSign image SG_PC_ms_search dead)
    (ho : Z.SrHashOps I image SG_PC_ms_search) (hso : SortOps I image SG_PC_ms_search sC) :
    TipStmtI I image SG_PC_ms_search dead sC :=
  tips_of_walkI (Z.sharedTipI hc.toSrCold ho)
    (fun _ few => ⟨3, hc.walkCold few⟩) hso hc.batch
    (fun _ h hM => shared_link_specBM hc.toSrCold h hM)

theorem join_coldSignI {I : SimImpl M} {sC : Nat → Nat} {dead : Prop} (hc : SrColdSign image SG_PC_ms_search dead)
    (ho : Z.SrHashOps I image SG_PC_ms_search) (hso : SortOps I image SG_PC_ms_search sC) :
    JoinStmtHTI I image SG_PC_ms_search dead sC := by
  intro T few hdead
  have walk := hc.walkCold few
  exact join_of_walkI walk hso hc.batch hdead (Z.walkJoinI walk ho)

theorem tip_signI {I : SimImpl M} (ho : Z.SrHashOps I signImage SG_PC_ms_search) : TipStmtI I signImage SG_PC_ms_search :=
  tip_coldSignI TopE.srAt_sign.toSrColdSign ho
    (SortOps.ofCode I (by rw [← code_twins]; exact CodeAt.sub TopE.srAt_sign.twins 6 72 (by decide)))

theorem join_signI {I : SimImpl M} (ho : Z.SrHashOps I signImage SG_PC_ms_search) : JoinStmtHTI I signImage SG_PC_ms_search :=
  join_coldSignI TopE.srAt_sign.toSrColdSign ho
    (SortOps.ofCode I (by rw [← code_twins]; exact CodeAt.sub TopE.srAt_sign.twins 6 72 (by decide)))

theorem batch_of_hashI {I : SimImpl M} (hc : SrAt image b) (joinHash : BatchJoinHashI I image b)
    (tipHash : BatchTipHashI I image b) {cL : Nat} (hL : cL ≤ cEnt + cHlf) : BatchTopI I image b cL (Wk.wT cL) :=
  Wk.batch_topI hc (tip_stmtI tipHash hc fun _ h hM => link_specBM hc h hM) (join_allI joinHash hc) hL

theorem batch_allI {I : SimImpl M} (hc : SrAt image b) (ho : Z.SrHashOps I image b) {cL : Nat} (hL : cL ≤ cEnt + cHlf) :
    BatchTopI I image b cL (Wk.wT cL) :=
  batch_of_hashI hc (fun {T} => Z.walkJoinI (hc.walk T).toCold ho) (Z.sharedTipI hc.toSrShared.toSrCold ho) hL

theorem batch_coldSignI {I : SimImpl M} {sC : Nat → Nat} {dead : Prop} (hc : SrColdSign image SG_PC_ms_search dead)
    (ho : Z.SrHashOps I image SG_PC_ms_search) (hso : SortOps I image SG_PC_ms_search sC)
    {cL : Nat} (hL : cL ≤ cEnt + cHlf) :
    BatchTopI I image SG_PC_ms_search cL (Wk.wTOf sC cL) dead :=
  Wk.batchHTI (Or.inr hc.search) (tip_coldSignI hc ho hso) (join_coldSignI hc ho hso) hL

theorem batch_signI {I : SimImpl M} (ho : Z.SrHashOps I signImage SG_PC_ms_search) {cL : Nat} (hL : cL ≤ cEnt + cHlf) :
    BatchTopI I signImage SG_PC_ms_search cL (Wk.wT cL) := by
  have h := batch_coldSignI TopE.srAt_sign.toSrColdSign ho
    (SortOps.ofCode I (by rw [← code_twins]; exact CodeAt.sub TopE.srAt_sign.twins 6 72 (by decide))) hL
  have heq : Wk.wTOf sCStd cL = Wk.wT cL := by funext T t i; exact Wk.wTOf_std cL T t i
  rwa [heq] at h

theorem tip_stmt (tipHash : BatchTipHash image b) (hc : SrAt image b)
    (hL : ∀ T, TabOK T → LinkSpecB image b T) : TipStmt image b :=
  tips_of_walk tipHash (fun T _ => ⟨0,hc.walk T⟩) hc.batch hL

theorem join_of_walk {patch : BitVec 32} {T : Tab} {δ : Nat} (walk : WalkAt image b T δ)
    (hc : BatchAt image b patch) (joinHash : JoinHashAt image b T 53) : JoinAt image b T :=
  (join_of_walkI walk.toCold (SortOps.ofCode SimImpl.plain walk.codeSort) hc (fun _ => trivial) joinHash.toI).toJoinAt

theorem join_all (joinHash : BatchJoinHash image b) (hc : SrAt image b) : JoinStmt image b :=
  fun T => join_of_walk (hc.walk T) hc.batch joinHash.bound

theorem tip_sign : TipStmt signImage SG_PC_ms_search :=
  (tip_signI (I := SimImpl.plain) (Z.SrHashOps.ofCode SimImpl.plain TopE.srAt_sign.toSrShared loM_any)).toTipStmt

theorem join_sign : JoinStmtHT signImage SG_PC_ms_search :=
  fun T few => (join_signI (I := SimImpl.plain) (Z.SrHashOps.ofCode SimImpl.plain TopE.srAt_sign.toSrShared loM_any) T few (fun _ => trivial)).toJoinAt

theorem batch_of_hash (hc : SrAt image b) (joinHash : BatchJoinHash image b)
    (tipHash : BatchTipHash image b) {cL : Nat} (hL : cL ≤ cEnt + cHlf) : BatchTop image b cL (Wk.wT cL) :=
  (batch_of_hashI hc joinHash.toI tipHash.toI hL).toBatchTop

theorem batch_all (hc : SrAt image b) {cL : Nat} (hL : cL ≤ cEnt + cHlf) :
    BatchTop image b cL (Wk.wT cL) :=
  batch_of_hash hc (Z.hjoin_spec hc) (Z.htip_spec hc) hL

end ShrincsGolfCandidate.S2769.Machine.Sr

end E1SrBatchAll
