import ShrincsGolfCandidate.Match.Machine.SrLazyTree
import ShrincsGolfCandidate.Match.Machine.SrTop
import ShrincsGolfCandidate.Match.Machine.SrLazyPut
import ShrincsGolfCandidate.Match.Machine.SrRead
import ShrincsGolfCandidate.Match.Machine.SrBatchX
import ShrincsGolfCandidate.Match.Machine.SrUse
import ShrincsGolfCandidate.Match.Machine.SrMore
import ShrincsGolfCandidate.Match.Machine.SrLink
import ShrincsGolfCandidate.Match.Machine.SrWalkTop
import ShrincsGolfCandidate.Match.Machine.SrTopMain
import ShrincsGolfCandidate.Match.Machine.SrFrameSG
import ShrincsGolfCandidate.Match.Machine.MsSpecC
import ShrincsGolfCandidate.Match.Machine.ImgKeygen
import ShrincsGolfCandidate.Match.Machine.SrSum
import ShrincsGolfCandidate.Match.Machine.ImgSign

section -- SrLazyTop
/-! # Tree search, part 4: the lazy phase from the root (`LazyTop`), with 206 own cycles per entry and 126 once -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Z

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.TreeT (call_step)
open ShrincsGolfCandidate.S2795.Machine.Specs (allClob)

set_option maxRecDepth 8000

shrincs_block l6 := symRun {} ((CODE_ms_search.drop 57).take 2) 0x1000#64 9

variable {image : Image} {b : Word} {T : Tab} {c : Ctx}

theorem have_tot : ∀ st : PSt, have' st = tot st
  | .tip _ => rfl
  | .join _ l r _ _ => by simp only [have', tot, have_tot l, have_tot r]
theorem have_init : ∀ t : Tr, have' (PSt.init t) = 0
  | .tip _ => rfl
  | .join _ _ l r => by simp [PSt.init, have', have_init l, have_init r]
theorem init_es (t : Tr) : (PSt.init t).es = [] := by cases t <;> rfl
theorem even_init : ∀ t : Tr, Even t (PSt.init t)
  | .tip _ => Nat.zero_le _
  | .join _ _ l r => ⟨Nat.zero_le _, by rw [init_es]; rfl, by rw [init_es]; rfl, even_init l, even_init r⟩
theorem most_hard : ∀ t : Tr, most t ≤ t.hardAt
  | .tip _ => le_rfl
  | .join _ n l r => by have := most_hard l; have := most_hard r; simp only [most, Tr.hardAt]; omega
theorem log2_kid {i e : Nat} (hi : 1 ≤ i) (he : e < 2) : (2 * i + e).log2 = i.log2 + 1 := by rw [Nat.log2_def, if_pos (by omega)]; congr 2; omega
theorem fz_le (hT : TabOK T) : ∀ {t : Tr} {i k x : Nat}, Fits T c t i k x → 1 ≤ i → fz t + 14 * i.log2 ≤ 132
  | .tip _, i, _, _, hF, hi => by
      have h0 := hT.tip0.2
      have h1 := hF.2.1
      have : i.log2 < 10 := (Nat.log2_lt (by omega)).mpr (by omega)
      simp only [fz]; omega
  | .join _ _ l r, i, _, _, hF, hi => by
      have h1 := fz_le hT hF.2.2.2.2.2.1 (by omega)
      have h2 := fz_le hT hF.2.2.2.2.2.2 (by omega)
      rw [show 2 * i = 2 * i + 0 from rfl, log2_kid hi (by omega)] at h1
      rw [log2_kid hi (by omega)] at h2
      simp only [fz]; omega

/-- `m1_pair` at the root: the pair in a0, a1, then `m1_found`. -/
theorem found_blk (hb : SrAt image b) (hT : TabOK T) (hPs : PairSpec image b T) {s : MachineState} (hpc : s.pc = ad b 56) (hE : Env T s) {n st : Nat} {p : Nat × Nat} {q : List (Nat × Nat)}
    (hA : AtS T s 1 n) (hw : s.getMem (BitVec.ofNat 64 (Tab.sa 1 + 8)) = BitVec.ofNat 64 st) (hq : WaitAt T s 1 st (p :: q)) :
    ∃ t m k, m ≤ 13 ∧ k ≤ 13 ∧ SafeSteps image s m k t ∧ t.pc = ad b 67 ∧ Env T t ∧ t.getReg .x9 = BitVec.ofNat 64 T.tb ∧ t.getReg .x10 = BitVec.ofNat 64 p.1 ∧
      t.getReg .x11 = BitVec.ofNat 64 p.2 ∧ RegsPreserved allClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h0 := hT.tip0
  have hs0 := hb.search.body
  obtain ⟨t1, a1, p1, r1, K1, M1⟩ := call_step_safe (callAt (i := 39) hs0 17 530 _ _ rfl rfl (by decide) (by decide)) s (by rw [hpc])
  have k1 : ∀ r, r ≠ .x1 → t1.getReg r = s.getReg r := fun r hr => K1 r (by simpa using hr)
  obtain ⟨t2, R2, x10, x11, p2, K2, M2⟩ := hPs t1 1 st p q p1 le_rfl (by omega) ((k1 _ (by decide)).trans hA.2.1) ((M1 _).trans hw) (by
    obtain ⟨e, ps, w0, w1, w2, w3⟩ := hq
    exact ⟨e, ps, w0, (M1 _).trans w1, (M1 _).trans w2, Chain.frameZ (n := ps.sum + 1) (fun j _ => M1 _) ps (fun j hj => Nat.lt_succ_of_le (List.single_le_sum (by simp) j hj)) w3⟩)
  obtain ⟨m, k, hm, hk, a2⟩ := R2
  have x8 : t2.getReg .x8 = 1#64 := (K2 _ (by decide)).trans ((k1 _ (by decide)).trans hA.1.1)
  have a3 := symRun_safe_reloc l6 rfl (hb.search.sub 57 2 (by decide)) t2 (by rw [p2, r1]; exact adad b 56 1) trivial
  have r := SymState.regsPreserved (st := l6.res.st) (clob := [.x6]) rfl t2 (l6.res.pc.eval t2 + (b + BitVec.ofNat 64 (4 * 57) - 0x1000#64))
  have M3 := SymState.memEq_of_nil (st := l6.res.st) rfl t2 (l6.res.pc.eval t2 + (b + BitVec.ofNat 64 (4 * 57) - 0x1000#64))
  have K : RegsPreserved [.x1, .x5, .x6, .x10, .x11] s (l6.res.st.toState t2 (l6.res.pc.eval t2 + (b + BitVec.ofNat 64 (4 * 57) - 0x1000#64))) :=
    (K1.trans K2 (by decide) (by decide)).trans r (fun _ h => h) (by decide)
  have M : ∀ a, (l6.res.st.toState t2 (l6.res.pc.eval t2 + (b + BitVec.ofNat 64 (4 * 57) - 0x1000#64))).getMem a = s.getMem a := fun a => (M3 a).trans ((M2 a).trans (M1 a))
  refine ⟨_, 1 + m + 2, 1 + k + 2, by omega, by omega, (a1.trans a2).trans a3, ?_, ?_, ?_, (r _ (by decide)).trans x10, (r _ (by decide)).trans x11, K.mono (by decide), M⟩
  · rw [SymState.toState_pc]
    simp only [l6.res, E.eval, x8]
    exact bv_reloc_off b _ 0x1028#64 _ rfl
  · exact env_same hT (A := fun _ => False) (Same.of_eq M) (fun _ h => h.elim) hE (fun r hr => K r ((by decide : ∀ r ∈ [Reg.x2, .x3, .x18, .x19, .x20, .x21, .x22, .x23], r ∉ [Reg.x1, .x5, .x6, .x10, .x11]) r hr))
  · exact (K _ (by decide)).trans hA.1.2

theorem chg_of {s u : MachineState} (h : Same T (SubO T 1) s u) : Chg T (Sub 1) s u := fun a ha h1 h2 => h a ha h1 fun ⟨j, h3, h4, h5⟩ => h2 j h3.geZ h4 h3 h5

/-- **Part 4.** -/
theorem lazy_top (hb : SrAt image b) (hPut : ∀ T, TabOK T → PutS image b T) (hPair : ∀ T c, TabOK T → PairS image b T c) (hPs : ∀ T, TabOK T → PairSpec image b T) :
    LazyTop image b 212 126 := by
  intro T c β n tl tr k s hT hE hF hpc h8 h9 h24 hZ
  have fl := hF.2.2.2.2.2.1
  have fr := hF.2.2.2.2.2.2
  have zl := fz_le hT fl (by omega)
  have zr := fz_le hT fr (by omega)
  rw [show (2 * 1 : Nat).log2 = 1 by decide] at zl
  rw [show (2 * 1 + 1 : Nat).log2 = 1 by decide] at zr
  have ml := most_hard tl
  have mr := most_hard tr
  have hA : AtS T s 1 (s.getReg .x25).toNat := ⟨⟨h8, h9⟩, h24, by simp⟩
  have G := fill_ok hb hT (hPut T hT) hF (next_spec hb hT (hPut T hT) (hPair T c hT) tl _ _ _ fl (by omega)) (next_spec hb hT (hPut T hT) (hPair T c hT) tr _ _ _ fr (by omega)) (rd := 0) (es := [])
    (tl.cap + tr.cap) ⟨PSt.init tl, PSt.init tr, 0, []⟩ (by omega) s hpc hE ⟨_, hA, fun h => absurd rfl h⟩
    ⟨hZ, by simp [init_es], by simp [init_es], even_init tl, even_init tr⟩
  simp only [have_init] at G
  rw [← bind_pure (fillP _ _ _ _ _)]
  refine Amt.bind G (by dsimp only [cJ]; omega) ?_
  rintro u ⟨ok, h⟩ κ m hκ ⟨I, H, u1, u2⟩
  dsimp only at H u1 u2
  rw [have_init, have_init, have_tot, have_tot] at u1
  have e1 := Even.mostZ H.el
  have e2 := Even.mostZ H.er
  rw [have_tot] at e1 e2
  cases ok with
  | false =>
    simp only [Bool.false_eq_true, if_false] at u2
    refine Amt.pure ⟨I.env, I.keep.1, I.keep.2, chg_of I.same, H.lazy, H.ll, H.lr, H.el, H.er, by dsimp only; omega, by dsimp only [cJ] at u2; omega, ?_⟩
    dsimp only; rw [u2.2.2]; exact u2.2.1
  | true =>
    simp only [if_true] at u2
    obtain ⟨u2, u3, u4, n', u5, _⟩ := u2
    obtain ⟨hl, hr, hs, hq⟩ := h
    cases hq with
    | nil => exact absurd rfl u4
    | cons p q =>
    dsimp only at H u1 e1 e2
    obtain ⟨t, m1, k1, b1, b2, a, p1, E1, x9, x10, x11, K1, M1⟩ := found_blk hb hT (hPs T hT) u3 I.env u5 H.lazy.2.1 H.lazy.2.2.1
    refine (Amt.steps (k1 := 13) (K := 0) a b1 b2 (Amt.pure ?_)).mono (by dsimp only [cJ] at u2; omega) (fun _ _ _ _ _ h => h)
    have Kt := I.keep.trans (Keep.of_eq K1 M1)
    exact ⟨E1, Kt.1, Kt.2, chg_of (I.same.trans (Same.of_eq M1)), LazyAt.frameZ hT hF le_rfl (fun _ _ _ _ _ => M1 _) H.lazy, H.ll, H.lr, H.el, H.er, by dsimp only; omega, by dsimp only [cJ] at u2; omega, p1, x9, x10, x11⟩

end ShrincsGolfCandidate.S2769.Machine.Sr.Z
end -- SrLazyTop

section -- SrLazyEnd
/-! # Tree search, part 4: the lazy phase, without open statements -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf.Riscv RiscvZkvm.Rv64

theorem lazyTop {image : Image} {b : Word} (hb : SrAt image b) : LazyTop image b 212 126 :=
  Z.lazy_top hb (fun _ hT => Z.putS_all hb hT (read_spec hb hT)) (fun _ _ hT => Z.pairS_all hb hT) (fun _ hT => pair_spec hb hT)

end ShrincsGolfCandidate.S2769.Machine.Sr
end -- SrLazyEnd

section -- SrJoin
/-!
# Tree search, second phase: a join below the root (`JoinStmt`)

`join_stmt : MoreStmtB image b → UseStmt image b → TailStmt image b → JoinStmt image b`.

`MoreStmtB` (SrMore): `m2_join` to `m2_full`. `UseStmt` (SrBatchX): `m2_full` to `m2_lists`. `TailStmt` (SrUse): `m2_lists` to `m2_next`.

**Cycles**, with `n` the limit of the node, `a` that of the children, `e` entries before: `cEnt (n - e) + cHlf (nl + nr - st) + 20` for `moreP`, `119 a + 48 n + cEnt n + 39`
for `useP`, `tailC (2 n) n + 3 zW` for the rest. Without the parts that are equal: `119 a + 48 n + 59` of `140 a + 110 n + 120`.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

variable {image : Image} {b : Word} {T : Tab} {c : Ctx}

/-! ### Cycles -/

theorem tailC_mono {m m' u u' : Nat} (h : m ≤ m') (h' : u ≤ u') : tailC m u ≤ tailC m' u' := by
  unfold tailC
  have h1 : Nat.clog 2 m * (16 * m + 21) ≤ Nat.clog 2 m' * (16 * m' + 21) := Nat.mul_le_mul (Nat.clog_mono_right 2 h) (by omega)
  omega

/-- The sum for one node. -/
theorem join_cyc {n a e h z nx nu f m u : Nat} (h1 : e ≤ n) (h2 : nx ≤ 2 * a) (h3 : nu ≤ a) (h4 : f ≤ n) (h5 : m ≤ 2 * n) (h6 : u ≤ n) :
    cEnt * (n - e) + cHlf * h + 20 + (3 * nx + 118 * nu + 48 * f + cEnt * n + 41 + (tailC m u + 3 * z)) ≤ cEnt * (2 * n - e) + cHlf * h + wJoin n a + 3 * z := by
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

theorem join_stmt (hMo : MoreStmtB image b) (hUs : UseStmt image b) (hTa : TailStmt image b) : JoinStmt image b := by
  intro T c i k x a l r nl nr ul ur es st q s hT hLim hE hi hj hq hpc hA hmk hN hst hW hI hDl hDr h1 h2 h3 h4 h5
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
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
  refine AmtP.mono (K := cEnt * (T.cap i - es.length) + cHlf * (nl + nr - st) + 20 + (3 * l.es.length + 118 * ul.length + 48 * T.cap i + cEnt * T.cap i + 41 +
    (tailC (2 * T.cap i) (T.cap i) + 3 * zW T i))) ?_ (join_cyc hle h3 h4 le_rfl le_rfl le_rfl) fun _ _ _ h => h
  -- m2_more
  refine AmtP.bind (hMo T c i k x es.length l r nl nr es st q s hT hE hi hj hq hpc hA hN hst hW hI hDl.full hDr.full hDl.le hDr.le (hDl.k (by omega)) (hDr.k (by omega)) h5) ?_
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
  refine AmtP.bind (AmtP.mono (hUs T c i k x es.length l r nl nr ul ur F st' q' u hT hLim Eu hi hj hq pu Au mu' Nu Iu hDl.le hDr.le cu xu yu r0 r1 Lu' hDl.lt hDl.nodup Ru hDr.lt hDr.nodup)
    (by omega) fun _ _ _ h => h) ?_
  rintro w ⟨es', out⟩ mw ⟨pw, Ew, Gw, Ow, Aw, kw, Nw, fw, sw, aw, dw, ow, Lw, hsz, hol⟩
  dsimp only at Aw Nw sw aw dw ow Lw hsz hol
  -- m2_lists
  obtain ⟨z, Rz, Pz, Oz⟩ := hTa T i es.length F.length es' out w hT Ew hi pw Aw.1 kw Aw.2.2 sw Nw fw (by omega) (by omega) (by omega) aw (by omega) ow dw
  have hK := tailC_mono hsz hol
  refine (AmtP.run (K := 0) (Rz.mn (K' := tailC (2 * T.cap i) (T.cap i) + 3 * zW T i) (by omega)) (AmtP.pure ?_)).mono le_rfl fun _ _ _ h => h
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

end ShrincsGolfCandidate.S2769.Machine.Sr
end -- SrJoin

section -- SrBatchAll
/-! # Tree search, second phase: `BatchTop` without open hypotheses -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64

variable {image : Image} {b : Word}

theorem join_all (hc : SrAt image b) : JoinStmt image b := join_stmt (more_stmt hc) (use_stmt hc) (tail_spec hc fun _ h => link_specB hc h)

/-- **The second phase.** `cL`: price of a lazy entry (206 in SrSum). -/
theorem batch_all (hc : SrAt image b) {cL : Nat} (hL : cL ≤ 240 := by decide) : BatchTop image b cL (Wk.wT cL) :=
  Wk.batch_top hc (tip_stmt hc fun _ h => link_specB hc h) (join_all hc) hL

end ShrincsGolfCandidate.S2769.Machine.Sr
end -- SrBatchAll

section -- SrFrameKG
/-! # Tree search: the frame of `ms_search` in the keygen image (`SrFrameKG.lean`)

In keygen, `KG_ms_search` runs once on already-zeroed memory (`0x110000..0xdd3000`), receiving
`tab = sp`, `heap = s6`, and `w = 0`. Its 11-word prologue jumps straight into the shared body
`CODE_ms_search[39..320]` at `KG_B_ms_search = KG_PC_ms_search - 112#64` (28 words before entry). -/

namespace ShrincsGolfCandidate.S2769.Machine

/-- Where word 0 of `ms_search` would be in the keygen image: 28 words before its entry. -/
abbrev KG_B_ms_search : BitVec 64 := KG_PC_ms_search - 112#64

namespace Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe

theorem searchAt_kg : SearchAt keygenImage KG_B_ms_search := by
  have h := CodeAt.sub codeAt_KG_ms_search 11 282 (by decide +kernel)
  rw [show (CODE_KG_ms_search.drop 11).take 282 = (CODE_ms_search.drop 39).take 282 from by decide +kernel] at h
  refine ⟨?_⟩
  rw [show ad KG_B_ms_search 39 = KG_PC_ms_search + BitVec.ofNat 64 (4 * 11) from by decide]
  exact h

end Sr

end ShrincsGolfCandidate.S2769.Machine

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Top

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

shrincs_block kEk := symRun { noAlias := true } ((CODE_KG_ms_search.drop 0).take 11) 0x1000#64 20
shrincs_block kXk := symRun {} ((CODE_KG_ms_search.drop 293).take 2) 0x1000#64 2

/-- The caller as the frame of keygen holds it: only `ra` is saved. -/
def fkK (s : MachineState) : MachineState := { s with regs := fun r => match r with
    | .x8 => s.getMem (s.getReg .x2 + 18446744073709551480#64)
    | .x9 => s.getMem (s.getReg .x2 + 18446744073709551488#64)
    | .x18 => s.getMem (s.getReg .x2 + 18446744073709551496#64)
    | .x19 => s.getMem (s.getReg .x2 + 18446744073709551504#64)
    | .x20 => s.getMem (s.getReg .x2 + 18446744073709551512#64)
    | .x21 => s.getMem (s.getReg .x2 + 18446744073709551520#64)
    | .x22 => s.getMem (s.getReg .x2 + 18446744073709551528#64)
    | .x23 => s.getMem (s.getReg .x2 + 18446744073709551536#64)
    | .x24 => s.getMem (s.getReg .x2 + 18446744073709551544#64)
    | .x25 => s.getMem (s.getReg .x2 + 18446744073709551552#64)
    | .x26 => s.getMem (s.getReg .x2 + 18446744073709551560#64)
    | .x27 => s.getMem (s.getReg .x2 + 18446744073709551568#64)
    | r => s.regs r }

theorem tXk (s : MachineState) (hpc : s.pc = ad KG_B_ms_search 321) (h0 : Ok (s.getReg .x2)) :
    ∃ t, Stp keygenImage KG_B_ms_search 2 323 [.x2, .x1] s t ∧
      t.getReg .x1 = s.getMem (s.getReg .x2) ∧ t.getReg .x2 = s.getReg .x2 + 144#64 ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_safe_reloc kXk rfl (CodeAt.sub codeAt_KG_ms_search 293 2 (by decide +kernel)) s (hpc.trans (by decide)) (by simp only [Result.obligsSafe, kXk.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BitVec.add_zero]; exact h0), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kXk.res, E.eval]; first | rfl | decide

variable {T : Tab}

/-- **The entry in keygen**: 11 prologue steps + 3 `tL` steps = 14 steps straight to `m1_look` (word 48)! -/
theorem frameIn_kg : FrameIn fkK PreKG keygenImage KG_B_ms_search KG_PC_ms_search := fun T s hT hpc P => by
  obtain ⟨F8, F0, F1⟩ := hT.F
  obtain ⟨b8, b1⟩ := hT.tb
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hp := hT.hp
  have hpo := hT.hpo
  have ht := hT.tip0
  have k0 : s.getReg .x2 + 18446744073709551472#64 = BitVec.ofNat 64 (T.F + 0) := spk P.sp (by omega) rfl (by decide)
  have k8 : s.getReg .x2 + 18446744073709551480#64 = BitVec.ofNat 64 (T.F + 8) := spk P.sp (by omega) rfl (by decide)
  have k16 : s.getReg .x2 + 18446744073709551488#64 = BitVec.ofNat 64 (T.F + 16) := spk P.sp (by omega) rfl (by decide)
  have k24 : s.getReg .x2 + 18446744073709551496#64 = BitVec.ofNat 64 (T.F + 24) := spk P.sp (by omega) rfl (by decide)
  have k32 : s.getReg .x2 + 18446744073709551504#64 = BitVec.ofNat 64 (T.F + 32) := spk P.sp (by omega) rfl (by decide)
  have k40 : s.getReg .x2 + 18446744073709551512#64 = BitVec.ofNat 64 (T.F + 40) := spk P.sp (by omega) rfl (by decide)
  have k48 : s.getReg .x2 + 18446744073709551520#64 = BitVec.ofNat 64 (T.F + 48) := spk P.sp (by omega) rfl (by decide)
  have k56 : s.getReg .x2 + 18446744073709551528#64 = BitVec.ofNat 64 (T.F + 56) := spk P.sp (by omega) rfl (by decide)
  have k64 : s.getReg .x2 + 18446744073709551536#64 = BitVec.ofNat 64 (T.F + 64) := spk P.sp (by omega) rfl (by decide)
  have k72 : s.getReg .x2 + 18446744073709551544#64 = BitVec.ofNat 64 (T.F + 72) := spk P.sp (by omega) rfl (by decide)
  have k80 : s.getReg .x2 + 18446744073709551552#64 = BitVec.ofNat 64 (T.F + 80) := spk P.sp (by omega) rfl (by decide)
  have k88 : s.getReg .x2 + 18446744073709551560#64 = BitVec.ofNat 64 (T.F + 88) := spk P.sp (by omega) rfl (by decide)
  have k96 : s.getReg .x2 + 18446744073709551568#64 = BitVec.ofNat 64 (T.F + 96) := spk P.sp (by omega) rfl (by decide)
  have k104 : s.getReg .x2 + 18446744073709551576#64 = BitVec.ofNat 64 (T.F + 104) := spk P.sp (by omega) rfl (by decide)
  have hspTb : s.getReg .x2 = BitVec.ofNat 64 T.tb := by rw [P.sp, P.tbEq]
  have htb : T.tb = T.F + 144 := P.tbEq
  have hne : ∀ x y, x ≤ 144 → y ≤ 144 → x ≠ y → BitVec.ofNat 64 (T.F + x) ≠ BitVec.ofNat 64 (T.F + y) :=
    fun x y _ _ h => ne' (by omega) (by omega) (by omega)
  have hst1 := symRun_safe_reloc kEk rfl (CodeAt.sub codeAt_KG_ms_search 0 11 (by decide +kernel)) s (hpc.trans (by decide)) (by
    simp only [Result.obligsSafe, kEk.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero, k0, k104]
    simp only [P.sp, ad8]
    repeat' apply And.intro
    all_goals first
      | exact ok (by omega) (by omega)
      | exact hne _ _ (by decide) (by decide) (by decide)
      | exact ne' (by omega) (by omega) (by omega))
  set u := kEk.res.st.toState s (kEk.res.pc.eval s + (KG_PC_ms_search + BitVec.ofNat 64 (4 * 0) - 0x1000#64)) with hu
  have upc : u.pc = ad KG_B_ms_search 39 := by rw [hu, SymState.toState_pc]; dsimp only [kEk.res, E.eval]; decide
  have h1 : Stp keygenImage KG_B_ms_search 11 39 [.x2, .x9, .x10, .x18, .x19, .x20, .x21, .x22, .x23] s u :=
    ⟨hst1, upc, SymState.regsPreserved rfl s _⟩
  have mu : ∀ a, u.getMem a = if a = BitVec.ofNat 64 (T.F + 104) then BitVec.ofNat 64 T.tb else if a = BitVec.ofNat 64 (T.F + 0) then s.getReg .x1 else s.getMem a := fun a => by
    rw [hu, SymState.toState_getMem]; simp only [kEk.res, memEval, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero, k0, k104]; rw [hspTb]
  have ou1 : MemEqOutside [(T.F, T.F + 112)] s u := out_of (ws := [T.F + 0, T.F + 104]) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hx
      rw [mu, if_neg hx.2, if_neg hx.1]) (by simp; omega)
  obtain ⟨t, h2, g8, g24, m2⟩ := tL searchAt_kg u upc
  have run := h1.trans h2 (.x2 :: allClob)
  have ou' : MemEqOutside [(T.F, T.F + 112)] s t := fun a ha => (m2 a).trans (ou1 a ha)
  have oo : MemEqOutside [(T.F, T.F + 112), (0x110000, srTabHi)] s t := fun a ha => ou' a (fun r hr => ha r (by simp_all))
  have u2 : u.getReg .x2 = BitVec.ofNat 64 T.F := by rw [hu, SymState.toState_getReg]; simp only [kEk.res, RegFile.get, E.eval, BinOp.eval, k0, Nat.add_zero]
  have u9 : u.getReg .x9 = BitVec.ofNat 64 T.tb := by rw [hu, SymState.toState_getReg]; simp only [kEk.res, RegFile.get, E.eval, hspTb]
  have u18 : u.getReg .x18 = T.x2 := by rw [hu, SymState.toState_getReg]; simp only [kEk.res, RegFile.get, E.eval, P.x2_0]
  have u19 : u.getReg .x19 = BitVec.ofNat 64 T.hp := by rw [hu, SymState.toState_getReg]; simp only [kEk.res, RegFile.get, E.eval, P.s6]
  have u22 : u.getReg .x22 = 0x110000#64 := by rw [hu, SymState.toState_getReg]; rfl
  have u20 : u.getReg .x20 = BitVec.ofNat 64 T.tip0 := by
    rw [hu, SymState.toState_getReg]; simp only [kEk.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero, hspTb, ← P.w0.1]; exact P.tab 0 (by decide) 0 (by decide)
  have u21 : u.getReg .x21 = BitVec.ofNat 64 T.R := by
    rw [hu, SymState.toState_getReg]; simp only [kEk.res, RegFile.get, E.eval, BinOp.eval, hspTb, ad8, ← P.w0.2.1]; exact P.tab 0 (by decide) 1 (by decide)
  have u23 : u.getReg .x23 = if T.few then 15#64 else 0#64 := by
    rw [hu, SymState.toState_getReg]; simp only [kEk.res, RegFile.get, E.eval, BinOp.eval, hspTb, ad8, ← P.w0.2.2]; exact P.tab 0 (by decide) 2 (by decide)
  have sv : Sav T (fkK s) t := by
    refine ⟨?_, ?_⟩
    · show t.getMem _ = _; rw [m2, mu, if_pos rfl]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · show t.getMem _ = s.getReg .x1; rw [m2, mu, if_neg (hne 0 104 (by decide) (by decide) (by decide)), if_pos rfl]
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551480#64); rw [m2, mu, if_neg (hne 8 104 (by decide) (by decide) (by decide)), if_neg (hne 8 0 (by decide) (by decide) (by decide)), k8]
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551488#64); rw [m2, mu, if_neg (hne 16 104 (by decide) (by decide) (by decide)), if_neg (hne 16 0 (by decide) (by decide) (by decide)), k16]
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551496#64); rw [m2, mu, if_neg (hne 24 104 (by decide) (by decide) (by decide)), if_neg (hne 24 0 (by decide) (by decide) (by decide)), k24]
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551504#64); rw [m2, mu, if_neg (hne 32 104 (by decide) (by decide) (by decide)), if_neg (hne 32 0 (by decide) (by decide) (by decide)), k32]
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551512#64); rw [m2, mu, if_neg (hne 40 104 (by decide) (by decide) (by decide)), if_neg (hne 40 0 (by decide) (by decide) (by decide)), k40]
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551520#64); rw [m2, mu, if_neg (hne 48 104 (by decide) (by decide) (by decide)), if_neg (hne 48 0 (by decide) (by decide) (by decide)), k48]
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551528#64); rw [m2, mu, if_neg (hne 56 104 (by decide) (by decide) (by decide)), if_neg (hne 56 0 (by decide) (by decide) (by decide)), k56]
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551536#64); rw [m2, mu, if_neg (hne 64 104 (by decide) (by decide) (by decide)), if_neg (hne 64 0 (by decide) (by decide) (by decide)), k64]
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551544#64); rw [m2, mu, if_neg (hne 72 104 (by decide) (by decide) (by decide)), if_neg (hne 72 0 (by decide) (by decide) (by decide)), k72]
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551552#64); rw [m2, mu, if_neg (hne 80 104 (by decide) (by decide) (by decide)), if_neg (hne 80 0 (by decide) (by decide) (by decide)), k80]
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551560#64); rw [m2, mu, if_neg (hne 88 104 (by decide) (by decide) (by decide)), if_neg (hne 88 0 (by decide) (by decide) (by decide)), k88]
      · show t.getMem _ = s.getMem (s.getReg .x2 + 18446744073709551568#64); rw [m2, mu, if_neg (hne 96 104 (by decide) (by decide) (by decide)), if_neg (hne 96 0 (by decide) (by decide) (by decide)), k96]
  refine ⟨t, 14, by decide, run, ?_, g8, (h2.keep .x9).trans u9, by rw [g24, u22]; rfl, sv,
    P.z1.out ou' (by omega) (by simp; omega), P.z2.out ou' (by omega) (by simp; omega), oo⟩
  refine ⟨(h2.keep .x2).trans u2, (h2.keep .x3).trans ((h1.keep .x3).trans P.gp), (h2.keep .x18).trans u18, (h2.keep .x19).trans u19,
    (h2.keep .x20).trans u20, (h2.keep .x21).trans u21, (h2.keep .x22).trans u22, (h2.keep .x23).trans u23,
    fun d hd k hk => (out_at ou' (by omega) (by simp; omega)).trans (P.tab d hd k hk),
    fun i hi hi' => ⟨nodeAt_out ou' (P.inp i hi hi').1 (by omega) (by simp; omega), nodeAt_out ou' (P.inp i hi hi').2 (by omega) (by simp; omega)⟩⟩

theorem clob_splitK : ∀ r ∈ Reg.x2 :: allClob, r ∈ msKG ∨ r ∈ [Reg.x2, .x1] := by decide

/-- **The exit in keygen**: 3 steps. The caller gets back `sp` and `ra` only. -/
theorem frameOut_kg : FrameOut fkK msKG keygenImage KG_B_ms_search 3 := fun T s u hT hs S hu g hpc => by
  have hF := hT.F
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have s0 : u.getMem (u.getReg .x2) = s.getReg .x1 := by
    have h := S.2 (0, Reg.x1) (by simp)
    rw [hu]; exact h
  obtain ⟨v, st, e1, e2, m⟩ := tXk u hpc (by rw [hu]; exact ok (by omega) (by omega))
  refine ⟨_, st.run.trans (SafeSteps.of_ret codeAt_KG_ms_search 295 rfl v (st.pc.trans (by decide))), ?_, fun r hr => ?_, ?_, fun a => ?_⟩
  · exact congrArg (· &&& ~~~1#64) (e1.trans s0)
  · rw [MachineState.getReg_setPC]
    by_cases hk : r ∈ [Reg.x2, .x1]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      · rw [e2, hu, hs]; exact ad8 _ _
      · exact absurd (by decide) hr
    · rw [st.regs r hk]
      exact g r fun h => (clob_splitK r h).elim hr hk
  · rw [MachineState.getReg_setPC]; exact st.regs .x10 (by decide)
  · rw [MachineState.getMem_setPC]; exact m a

end ShrincsGolfCandidate.S2769.Machine.Sr.Top
end -- SrFrameKG

section -- SrTopEnd
/-!
# Tree search, part 6 (`SrTopEnd.lean`): `MsSpec3` (no offers: the top tree) for both images

`fits_tab`: the real trees sit in the heap as the tables say, and their hash calls have the headers of the program.

**`Pos40`.** The second word of a few-time call is `bgsWord1 pos 0 _`, which has `pos % 2 ^ 40`; the program uses its argument as it is. So `MsCase.fts`
has `pos < 2 ^ 40` (real positions are below `2 ^ 37`), and `Pos40` is one line: `pos40` in `SrAll`.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.TopE

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Machine.Sr.Wk ShrincsGolfCandidate.S2769.Machine.Sr.Top
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

/-! ### The trees and the tables -/

/-- Every node of the tree is at its place (`d`: depth, `h`: heap number), with the numbers of SkelParams; `q`: tree number there. -/
def Chk (q T0 R : Nat) : Tr → Nat → Nat → Bool
  | .tip r, _, h => Nat.ble T0 h && Nat.blt h (2 * T0) && Nat.beq r R
  | .join b n l r, d, h => Nat.blt h T0 && (Nat.beq h 1 || Nat.beq n (mCap q d)) && Nat.beq (bif Nat.blt (2 * h) T0 then mBit q (d + 1) else mBitTip q) b && Nat.beq l.cap r.cap && Chk q T0 R l (d + 1) (2 * h) && Chk q T0 R r (d + 1) (2 * h + 1)

/-- The tables have the numbers of SkelParams. -/
theorem rows_par : ∀ k < 7, mNonce (min k 4) = tN k 0 1 ∧ ∀ d < 10, 1 ≤ d → 2 ^ d < tip0 k → mCap (min k 4) d = tN k d 2 ∧ mBit (min k 4) d = tB k d := by decide +kernel
theorem chk0 : Chk 0 (tip0 0) (mNonce 0) (htShape 0) 0 1 = true := by decide +kernel
theorem chk1 : Chk 1 (tip0 1) (mNonce 1) (htShape 1) 0 1 = true := by decide +kernel
theorem chk2 : Chk 2 (tip0 2) (mNonce 2) (htShape 2) 0 1 = true := by decide +kernel
theorem chk3 : Chk 3 (tip0 3) (mNonce 3) (htShape 3) 0 1 = true := by decide +kernel
theorem chk4 : Chk 4 (tip0 4) (mNonce 4) (ftsShape 4) 0 1 = true := by decide +kernel
theorem chk5 : Chk 4 (tip0 5) (mNonce 4) (ftsShape 5) 0 1 = true := by decide +kernel
theorem chk6 : Chk 4 (tip0 6) (mNonce 4) (ftsShape 6) 0 1 = true := by decide +kernel
theorem chk_tab (k : Nat) (hk : k < 7) : Chk (min k 4) (tip0 k) (mNonce (min k 4)) (tabTr k) 0 1 = true := by
  interval_cases k
  exacts [chk0, chk1, chk2, chk3, chk4, chk5, chk6]

theorem lg {d i : Nat} (h : i < 2 ^ d) : (2 ^ d + i).log2 = d := (Nat.log2_eq_iff (by have := Nat.two_pow_pos d; omega)).2 ⟨by omega, by rw [pow_succ]; omega⟩

theorem fits_of {T : Tab} {c : Ctx} {k H : Nat} (hk : k < 7) (h0 : T.tip0 = tip0 k) (hR : T.R = tN k 0 1) (hcp : ∀ i, T.cap i = tN k i.log2 2) (hbt : ∀ i, T.bt i = if i < tip0 k then tB k i.log2 else mBitTip (min k 4)) (hin : T.inp = msLv c H)
    (aJ : ∀ d i, d ≠ 0 → i < 2 ^ d → 2 ^ d + i < tip0 k → IsAsk (c.ask (H - d) i 0) (T.hdJ (2 ^ d + i)) T.x2)
    (aT : ∀ d i n, i < 2 ^ d → tip0 k ≤ 2 ^ d + i → 2 ^ d + i < 2 * tip0 k → n < T.R → IsAsk (c.ask (H - d) i n) (T.hdT (2 ^ d + i) n) (T.w1T (2 ^ d + i))) :
    ∀ (t : Tr) (d i : Nat), i < 2 ^ d → Chk (min k 4) (tip0 k) (mNonce (min k 4)) t d (2 ^ d + i) = true → Fits T c t (2 ^ d + i) (H - d) i
  | .tip r, d, i, hi, h => by
    simp only [Chk, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨h0 ▸ h1, h0 ▸ h2, h3.trans ((rows_par k hk).1.trans hR.symm), ?_, fun n hn => aT d i n hi h1 h2 hn⟩
    rw [hin, msLv, lg hi, Nat.add_sub_cancel_left]
  | .join b n l r, d, i, hi, h => by
    simp only [Chk, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq] at h
    obtain ⟨⟨⟨⟨⟨h2, h3⟩, h4⟩, h5⟩, hl⟩, hr⟩ := h
    have t512 := (heads_ok k hk).2.1
    have two : 2 ^ (d + 1) + 2 * i = 2 * (2 ^ d + i) := by rw [pow_succ]; ring
    have two' : 2 ^ (d + 1) + (2 * i + 1) = 2 * (2 ^ d + i) + 1 := by rw [pow_succ]; ring
    have l1 : 2 * i < 2 ^ (d + 1) := by rw [pow_succ]; omega
    have l2 : 2 * i + 1 < 2 ^ (d + 1) := by rw [pow_succ]; omega
    have d9 : ∀ e, 2 ^ e < tip0 k → e < 10 := fun e he => (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).1 (by omega)
    have fl := fits_of hk h0 hR hcp hbt hin aJ aT l (d + 1) (2 * i) l1 (by rw [two]; exact hl)
    have fr := fits_of hk h0 hR hcp hbt hin aJ aT r (d + 1) (2 * i + 1) l2 (by rw [two']; exact hr)
    rw [two, ← Nat.sub_sub] at fl
    rw [two', ← Nat.sub_sub] at fr
    refine ⟨by have := Nat.two_pow_pos d; omega, h0 ▸ h2, fun h => ?_, ?_, h5, fl, fr⟩
    · have dz : d ≠ 0 := by rintro rfl; simp at hi h; omega
      refine ⟨?_, aJ d i dz hi h2⟩
      rw [hcp, lg hi, ← (((rows_par k hk).2 d (d9 d (by omega)) (by omega) (by omega)).1)]
      exact h3.resolve_left h
    · rw [hbt, ← h4]
      by_cases g : 2 * (2 ^ d + i) < tip0 k
      · have g' : 2 ^ (d + 1) < tip0 k := by omega
        rw [if_pos g, (Nat.blt_eq ..).mpr g, cond_true, ← two, lg l1, ((rows_par k hk).2 (d + 1) (d9 _ g') (by omega) g').2]
      · rw [if_neg g, Bool.eq_false_iff.2 fun e => g ((Nat.blt_eq ..).mp e), cond_false]

/-! ### Headers -/

theorem hdr_ht : ∀ k < 4, tN k 0 2 = 0 ∧ ∀ d < 10, 2 ^ d < 2 * tip0 k → 2 ≤ 2 ^ d → (tN k d 6 + 2 ^ d * 2 ^ 16) % 2 ^ 64 = 2 * 2 ^ 8 + k * 2 ^ 12 + (htHeight k - d - 1) * 2 ^ 28 ∧ htHeight k - d - 1 < 32 := by decide +kernel
theorem hdr_fts : ∀ k < 7, 4 ≤ k → tN k 0 2 = 15 ∧ tN k k 6 = 5 * 2 ^ 8 ∧ tip0 k = 2 ^ k ∧ ∀ d < k, 2 ≤ 2 ^ d → (tN k d 6 + 2 ^ d * 2 ^ 16) % 2 ^ 64 = 6 * 2 ^ 8 + (k - d - 1) * 2 ^ 28 := by decide +kernel
theorem tip_bt_eq : ∀ k < 7, (if tN k 0 2 == 15 then 4 else 0) = mBitTip (min k 4) := by decide +kernel

theorem dep {k d i : Nat} (hk : k < 7) (h : 2 ^ d + i < 2 * tip0 k) : d < 10 ∧ 2 ^ d ≤ 512 := by
  have := (heads_ok k hk).2.1
  have h1 : d < 10 := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).1 (by omega)
  exact ⟨h1, (Nat.pow_le_pow_right (by decide) (by omega : d ≤ 9) : 2 ^ d ≤ 2 ^ 9)⟩

theorem shlN (i k : Nat) : (BitVec.ofNat 64 i <<< k : Word) = BitVec.ofNat 64 (2 ^ k * i) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod, Nat.mul_comm]

theorem pack_eq {kind l i h2 n : Nat} (hk : kind < 16) (hl : l < 16) (hi : i < 4096) (hh : h2 < 32) (hn : n < 128) :
    packHdr0 0 kind l i h2 n 0 = BitVec.ofNat 64 (kind * 2 ^ 8 + l * 2 ^ 12 + h2 * 2 ^ 28 + (n * 2 ^ 33 + i * 2 ^ 16)) := by
  unfold packHdr0
  rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hh, Nat.mod_eq_of_lt hn, Nat.zero_mod, Nat.zero_mod]
  congr 1; ring

theorem hdr_eq {A P i n kind l h2 : Nat} (hA : (A + P * 2 ^ 16) % 2 ^ 64 = kind * 2 ^ 8 + l * 2 ^ 12 + h2 * 2 ^ 28) (hk : kind < 16) (hl : l < 16) (hh : h2 < 32) (hP : P ≤ 512) (hi : i < P) (hn : n < 128) :
    (BitVec.ofNat 64 A + BitVec.ofNat 64 n <<< 33 + BitVec.ofNat 64 (P + i) <<< 16 : Word) = packHdr0 0 kind l i h2 n 0 := by
  rw [pack_eq hk hl (by omega) hh hn, ← hA, shlN, shlN, ad8, ad8, show A + 2 ^ 33 * n + 2 ^ 16 * (P + i) = (A + P * 2 ^ 16) + (n * 2 ^ 33 + i * 2 ^ 16) by ring]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_add_mod]

/-- The bound of `MsCase.fts`. -/
def Pos40 : Prop := ∀ {c : Ctx} {t : Tr} {H k w : Nat}, MsCase c t H k w → 4 ≤ k → w < 2 ^ 40

theorem fits_tab {c : Ctx} {t : Tr} {H k w : Nat} (h : MsCase c t H k w) (h40 : 4 ≤ k → w < 2 ^ 40) (F tb hp : Nat) : Fits (msT k F tb hp (BitVec.ofNat 64 w) (msLv c H)) c t 1 H 0 := by
  obtain ⟨hk, ht⟩ := case_tab h
  have ck := chk_tab k hk
  rw [← ht] at ck
  have nR := (heads_ok k hk).2.2.2.2.1
  have hw : ∀ d j, (msT k F tb hp (BitVec.ofNat 64 w) (msLv c H)).w d j = BitVec.ofNat 64 (tN k d j) := fun d j => wordN k d j
  have r2 : ∀ d, d ≠ 0 → 2 ≤ 2 ^ d := fun d hd => by obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd; rw [Nat.succ_eq_add_one, pow_succ]; have := Nat.two_pow_pos e; omega
  refine fits_of (T := msT k F tb hp (BitVec.ofNat 64 w) (msLv c H)) (H := H) (k := k) hk rfl rfl (fun _ => rfl) (fun i => by unfold msT; simp only [tip_bt_eq k hk]) rfl ?_ ?_ t 0 0 (by decide) ck
  · intro d i d0 hi hd
    obtain ⟨d10, d512⟩ := dep (d := d) (i := i) hk (by omega)
    change IsAsk _ (BitVec.ofNat 64 (2 ^ d + i) <<< 16 + (msT k F tb hp (BitVec.ofNat 64 w) (msLv c H)).w (2 ^ d + i).log2 6) (BitVec.ofNat 64 w)
    rw [lg hi, hw]
    have nz : BitVec.ofNat 64 0 <<< 33 = (0#64 : Word) := by decide
    cases h with
    | ht l tree nds hl htr =>
      obtain ⟨e1, e2⟩ := (hdr_ht k hl).2 d d10 (by omega) (r2 d d0)
      have q := hdr_eq (n := 0) e1 (by decide) (by omega) e2 d512 hi (by decide)
      rw [nz, BitVec.add_zero, BitVec.add_comm] at q
      exact ⟨_, _, _, _, _, _, q, rfl, fun _ _ => rfl⟩
    | fts pos tops u u4 u6 hpos =>
      obtain ⟨-, -, e0, e1⟩ := hdr_fts H hk u4
      have dk : d < H := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).1 (by omega)
      have e1 := e1 d dk (r2 d d0)
      have q := hdr_eq (n := 0) (kind := 6) (l := 0) (h2 := H - d - 1) (by rw [e1]; omega) (by decide) (by decide) (by omega) d512 hi (by decide)
      rw [nz, BitVec.add_zero, BitVec.add_comm] at q
      have p40 := h40 u4
      refine ⟨KIND_BGS_MERKLE, 0, bgsWord1 w 0 0, i, H - d - 1, 0, q, by unfold bgsWord1; congr 1; omega, fun a b => ?_⟩
      change (if H - d = 0 then _ else _) = _
      rw [if_neg (by omega)]; rfl
  · intro d i n hi h1 h2 hn
    obtain ⟨d10, d512⟩ := dep hk h2
    have hn : n < tN k 0 1 := hn
    have d0 : d ≠ 0 := by rintro rfl; have := (heads_ok k hk).1; simp at hi h1; omega
    change IsAsk _ ((msT k F tb hp (BitVec.ofNat 64 w) (msLv c H)).w (2 ^ d + i).log2 6 + (if (tN k 0 2 == 15) = true then BitVec.ofNat 64 n <<< 16 else BitVec.ofNat 64 n <<< 33 + BitVec.ofNat 64 (2 ^ d + i) <<< 16))
      (if (tN k 0 2 == 15) = true then BitVec.ofNat 64 w ||| ((BitVec.ofNat 64 (2 ^ d + i) - BitVec.ofNat 64 (tip0 k)) <<< 48) else BitVec.ofNat 64 w)
    rw [lg hi, hw]
    cases h with
    | ht l tree nds hl htr =>
      obtain ⟨e1, e2⟩ := (hdr_ht k hl).2 d d10 (by omega) (r2 d d0)
      rw [(hdr_ht k hl).1, if_neg (by decide), if_neg (by decide), ← BitVec.add_assoc]
      have n7 := heads_ht k hl
      exact ⟨_, _, _, _, _, _, hdr_eq (n := n) e1 (by decide) (by omega) e2 d512 hi (by omega), rfl, fun _ _ => rfl⟩
    | fts pos tops u u4 u6 hpos =>
      obtain ⟨f1, f2, e0, -⟩ := hdr_fts H hk u4
      have dk : d = H := by
        have a1 : d < H + 1 := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).1 (by rw [pow_succ]; omega)
        have a2 : H < d + 1 := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).1 (by rw [pow_succ 2 d]; omega)
        omega
      subst dk
      have p40 := h40 u4
      rw [f1, if_pos (by decide), if_pos (by decide), f2, e0]
      refine ⟨KIND_BGS_NODE, 0, bgsWord1 w 0 i, n, 0, 0, ?_, ?_, fun a b => ?_⟩
      · rw [pack_eq (by decide) (by decide) (by omega) (by decide) (by decide), shlN, ad8]
        congr 1; ring
      · have s1 : (BitVec.ofNat 64 (2 ^ d + i) - BitVec.ofNat 64 (2 ^ d) : Word) = BitVec.ofNat 64 i := by rw [← ad8, BitVec.add_comm, BitVec.add_sub_cancel]
        rw [s1]
        apply BitVec.eq_of_toNat_eq
        have e : (BitVec.ofNat 64 i <<< 48 : Word).toNat = 2 ^ 48 * i := by rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
        rw [BitVec.toNat_or, e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : w < 2 ^ 64), Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt (by omega : w < 2 ^ 48), BitVec.toNat_ofNat]
        unfold bgsWord1; omega
      · change (if d - d = 0 then _ else _) = _
        rw [if_pos (by omega)]; rfl

/-! ### Cycles -/

theorem hard_le {T : Tab} : ∀ (t : Tr) (i : Nat), 212 * t.hardAt ≤ wW T t i
  | .tip r, i => by simp only [Tr.hardAt, wW, cEnt, wTip, tailC]; omega
  | .join _ n l r, i => by
    have h1 := hard_le (T := T) l (2 * i)
    have h2 := hard_le (T := T) r (2 * i + 1)
    simp only [Tr.hardAt, wW, cEnt, cHlf, wJoin, tailC]; omega

/-! ### `MsSpec3` -/

theorem ms_core {image : Image} {b en : Word} {q : Nat} {fk : MachineState → MachineState} {cl : List Reg} (hc : SrAt image b) (hEn : FrameIn fk Pre image b en) (hLv : FrameOut fk cl image b q) (hq : q ≤ 17)
    (hB : BatchTop image b 212 (wT 212)) (h40 : Pos40) : MsSpecCSafe cl image en := by
  intro s c t H k w tab heap hpc hgp hcase k3 htab t8 sp1 t1 h32 h5 h6 hin hst a0 a1 a2
  obtain ⟨st8, st0, st1⟩ := hst
  obtain ⟨hk, -⟩ := case_tab hcase
  have q1 : MS_TAB_END = srTabHi := rfl
  have q2 : MS_STATE = 0x110000 := rfl
  set sp := (s.getReg .x2).toNat with hsp
  have f := fits_tab hcase (h40 hcase) (sp - 144) tab.toNat heap.toNat
  have sm := sum_ok hcase (sp - 144) tab.toNat heap.toNat (BitVec.ofNat 64 w) (msLv c H)
  have hT : TabOK (msT k (sp - 144) tab.toNat heap.toNat (BitVec.ofNat 64 w) (msLv c H)) := msT_ok hk (by omega) (by omega) (by omega) t8 (by omega) t1 (by omega) (by omega) h6
  have hL : Lim (msT k (sp - 144) tab.toNat heap.toNat (BitVec.ofNat 64 w) (msLv c H)) := msT_lim hk
  have et : BitVec.ofNat 64 tab.toNat = tab := by simp
  have eh : BitVec.ofNat 64 heap.toNat = heap := by simp
  have htab' : MsTabAt s (BitVec.ofNat 64 tab.toNat) k := by rw [et]; exact htab
  have P : Pre (msT k (sp - 144) tab.toNat heap.toNat (BitVec.ofNat 64 w) (msLv c H)) s := {
    sp := by
      change s.getReg .x2 = BitVec.ofNat 64 (sp - 144 + 144)
      rw [Nat.sub_add_cancel (by omega), hsp]; simp
    gp := hgp
    a0 := a0.trans et.symm
    a1 := a1.trans eh.symm
    a2 := a2
    tab := msT_w htab'
    inp := fun i h1 h2 => by
      have := hin i h1 h2
      rw [← eh, ad8, ad8] at this
      exact this
    w0 := msT_head hk
    hi := by change sp - 144 + 144 ≤ tab.toNat; omega }
  have h4 : 4 ≤ tip0 k := (by decide : ∀ k < 7, 4 ≤ tip0 k) k hk
  cases t with
  | tip r => have := f.1; change tip0 k ≤ 1 at this; omega
  | join β n tl tr =>
    have e := wAll_eq hT 212 f
    have w1 : ∀ (t : Tr) i, 212 * t.hardAt ≤ wT 212 (msT k (sp - 144) tab.toNat heap.toNat (BitVec.ofNat 64 w) (msLv c H)) t i := fun t i => (hard_le t i).trans (Nat.le_add_right _ _)
    have top := SafeSimRun.inv ((top_spec hc hEn hLv hq (lazyTop hc) hB hT hL h4 f (w1 tl 2) (w1 tr 3) P P.sp P.hi ((flag_tab k hk).trans (if_pos k3)) hpc).run (B := tl.hardAt + tr.hardAt) fun _ _ _ _ h => h.2.2.2.1) (fit_search c (.join β n tl tr) H)
    have le : topC (msT k (sp - 144) tab.toNat heap.toNat (BitVec.ofNat 64 w) (msLv c H)) 126 (wT 212) (.join β n tl tr) + 4 ≤ msCyc k := by have := left_ge k; rw [topC, e]; omega
    refine top.conseq (by omega) fun u y cst ⟨⟨⟨κ, m, _, h1, h2, h3, _, h5⟩, c1, c2⟩, hf⟩ _ => ⟨⟨h1, h2, out_sub h3 ?_⟩, ⟨by omega, c2⟩, ?_⟩
    · have e1 : sp - 144 + 144 = sp := by omega
      change ∀ x ∈ [(0x1000, 0x1060), (0x110000, srTabHi), (sp - 144 + 112, sp - 144 + 144)] ++ [(heap.toNat + 64, heap.toNat + 64 * tip0 k)] ++ [(sp - 144, sp - 144 + 144)], _
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_imp, forall_and, forall_eq, exists_eq_or_imp, exists_eq_left, stk]
      omega
    · cases y with
      | none => exact h5
      | some p =>
        have h5 : u.getReg .x10 = 1#64 ∧ VTAt u (BitVec.ofNat 64 heap.toNat) p.1 2 ∧ VTAt u (BitVec.ofNat 64 heap.toNat) p.2 3 := h5
        rw [eh] at h5; exact ⟨h5.1, hf p rfl, h5.2.1, h5.2.2⟩

theorem ms_core_kg (hc : SrAt keygenImage KG_B_ms_search) (hB : BatchTop keygenImage KG_B_ms_search 212 (wT 212)) (h40 : Pos40) : MsSpecKGSafe keygenImage KG_PC_ms_search := by
  intro s c t H k tab heap hpc hgp hcase k3 htab t8 hspTab t1 h32 h5 h6 hin hst hs6 hz1 hz2
  obtain ⟨st8, st0, st1⟩ := hst
  obtain ⟨hk, -⟩ := case_tab hcase
  have q1 : MS_TAB_END = srTabHi := rfl
  have q2 : MS_STATE = 0x110000 := rfl
  set sp := (s.getReg .x2).toNat with hsp
  have hspEq : sp = tab.toNat := by rw [hsp, hspTab]
  have f := fits_tab hcase (h40 hcase) (sp - 144) tab.toNat heap.toNat
  have sm := sum_ok hcase (sp - 144) tab.toNat heap.toNat 0#64 (msLv c H)
  have hT : TabOK (msT k (sp - 144) tab.toNat heap.toNat 0#64 (msLv c H)) := msT_ok hk (by omega) (by omega) (by omega) t8 (by omega) t1 (by omega) (by omega) h6
  have hL : Lim (msT k (sp - 144) tab.toNat heap.toNat 0#64 (msLv c H)) := msT_lim hk
  have et : BitVec.ofNat 64 tab.toNat = tab := by simp
  have eh : BitVec.ofNat 64 heap.toNat = heap := by simp
  have htab' : MsTabAt s (BitVec.ofNat 64 tab.toNat) k := by rw [et]; exact htab
  have P : PreKG (msT k (sp - 144) tab.toNat heap.toNat 0#64 (msLv c H)) s := {
    sp := by change s.getReg .x2 = BitVec.ofNat 64 (sp - 144 + 144); rw [Nat.sub_add_cancel (by omega), hsp]; simp
    tbEq := by change tab.toNat = sp - 144 + 144; omega
    gp := hgp
    s6 := hs6.trans eh.symm
    x2_0 := rfl
    tab := msT_w htab'
    inp := fun i h1 h2 => by have := hin i h1 h2; rw [← eh, ad8, ad8] at this; exact this
    w0 := msT_head hk
    z1 := hz1
    z2 := hz2 }
  have h4 : 4 ≤ tip0 k := (by decide : ∀ k < 7, 4 ≤ tip0 k) k hk
  cases t with
  | tip r => have := f.1; change tip0 k ≤ 1 at this; omega
  | join β n tl tr =>
    have e := wAll_eq hT 212 f
    have w1 : ∀ (t : Tr) i, 212 * t.hardAt ≤ wT 212 (msT k (sp - 144) tab.toNat heap.toNat 0#64 (msLv c H)) t i := fun t i => (hard_le t i).trans (Nat.le_add_right _ _)
    have top := SafeSimRun.inv ((top_spec hc frameIn_kg frameOut_kg (by decide) (lazyTop hc) hB hT hL h4 f (w1 tl 2) (w1 tr 3) P P.sp (by change sp - 144 + 144 ≤ tab.toNat; omega) ((flag_tab k hk).trans (if_pos k3)) hpc).run (B := tl.hardAt + tr.hardAt) fun _ _ _ _ h => h.2.2.2.1) (fit_search c (.join β n tl tr) H)
    have le : topC (msT k (sp - 144) tab.toNat heap.toNat 0#64 (msLv c H)) 126 (wT 212) (.join β n tl tr) + 4 ≤ msCyc k := by have := left_ge k; rw [topC, e]; omega
    refine top.conseq (by omega) fun u y cst ⟨⟨⟨κ, m, _, h1, h2, h3, _, h5⟩, c1, c2⟩, hf⟩ _ => ⟨⟨h1, h2, out_sub h3 ?_⟩, ⟨by omega, c2⟩, ?_⟩
    · have e1 : sp - 144 + 144 = sp := by omega
      change ∀ x ∈ [(0x1000, 0x1060), (0x110000, srTabHi), (sp - 144 + 112, sp - 144 + 144)] ++ [(heap.toNat + 64, heap.toNat + 64 * tip0 k)] ++ [(sp - 144, sp - 144 + 144)], _
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_imp, forall_and, forall_eq, exists_eq_or_imp, exists_eq_left, stk]
      omega
    · cases y with
      | none => exact h5
      | some p =>
        have h5 : u.getReg .x10 = 1#64 ∧ VTAt u (BitVec.ofNat 64 heap.toNat) p.1 2 ∧ VTAt u (BitVec.ofNat 64 heap.toNat) p.2 3 := h5
        rw [eh] at h5; exact ⟨h5.1, hf p rfl, h5.2.1, h5.2.2⟩

theorem srAt_sign : SrAt signImage SG_B_ms_search :=
  ⟨Or.inl codeAt_SG_ms_go, searchAt_sg, codeAt_SG_ms_base, codeAt_SG_ms_kids, codeAt_SG_ms_hjoin, codeAt_SG_ms_htip, codeAt_SG_ms_append, codeAt_SG_ms_link, codeAt_SG_ms_mark, codeAt_SG_ms_twins, codeAt_SG_ms_pair, codeAt_SG_ms_next_pair,
    codeAt_SG_ms_read, codeAt_SG_hash_merge_m, Or.inl codeAt_SG_hout_nodem⟩
theorem srAt_keygen : SrAt keygenImage KG_B_ms_search :=
  ⟨Or.inl codeAt_KG_ms_go, searchAt_kg, codeAt_KG_ms_base, codeAt_KG_ms_kids, codeAt_KG_ms_hjoin, codeAt_KG_ms_htip, codeAt_KG_ms_append, codeAt_KG_ms_link, codeAt_KG_ms_mark, codeAt_KG_ms_twins, codeAt_KG_ms_pair, codeAt_KG_ms_next_pair,
    codeAt_KG_ms_read, codeAt_KG_hash_merge_m, Or.inr codeAt_KG_hout_nodem⟩

/-- **Both images**, from the bound for few-time positions. -/
theorem ms_sign (h40 : Pos40) : MsSpec3 signImage SG_PC_ms_search :=
  MsSpecC.spec3 (MsSpecCSafe.toMsSpecC (ms_core (fk := id) (cl := callerClob) srAt_sign frameIn_sg (frameOut_of srAt_sign leave_sg) (by decide) (batch_all srAt_sign (by decide)) h40))
/-- Keygen: the short frame of `SrFrameKG`, skipping zeroing loops on already-zero memory. -/
theorem ms_keygen_safe (h40 : Pos40) : MsSpecKGSafe keygenImage KG_PC_ms_search :=
  ms_core_kg srAt_keygen (batch_all srAt_keygen (by decide)) h40

theorem ms_keygen (h40 : Pos40) : MsSpecKG keygenImage KG_PC_ms_search := (ms_keygen_safe h40).toMsSpecKG

end ShrincsGolfCandidate.S2769.Machine.Sr.TopE
end -- SrTopEnd

