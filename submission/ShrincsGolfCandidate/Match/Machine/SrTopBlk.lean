-- Modified 2026-12-19 (Yukon, size trim 2): doc and block comments removed to keep the submission under the 32 MiB limit; no code change.
-- Modified 2026-12-19 (Yukon, keygen K3): the keygen fallback's left entry load, `addi x4,x15,0` and full-width reduction (row loop 0x250c, bucket build 0x230c on the K2 image) become calls (`jal x1`) of one 23-word body `leftBodyK` after the row loop's `rowBodyK`, in keygen-only copies (`batchBuildCodeK`, `batchHeadUseCodeK`, `rowsCodeK`); the signer keeps the shared definitions; keygen 7,217 -> 7,145 bytes (-72).
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.Machine.SrBatchNeed
import ShrincsGolfCandidate.Match.Machine.IfaceSign
import ShrincsGolfCandidate.Match.Machine.SrRead
import ShrincsGolfCandidate.Match.Machine.SrTwins

section E1SrTop


namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs


theorem fitsHT {T : Tab} {c : Ctx} (hT : TabOK T) : ∀ {t i k x}, Fits T c t i k x → T.few = false
  | .tip _, _, _, _, h => (h.2.2.2.2 0 (h.2.2.1.symm ▸ hT.R.1)).1
  | .join .., _, _, _, h => fitsHT hT h.2.2.2.2.2.1

def tot : PSt → Nat
  | .tip es => es.length
  | .join es l r _ _ => es.length + tot l + tot r

def frC : Tr → Nat
  | .tip _ => 0
  | .join _ _ l _ => 43 * l.cap + 72

abbrev Wr (T : Tab) : List (Nat × Nat) := WrB T

def EntT (T : Tab) (s : MachineState) : Nat → PSt → Prop
  | i, .tip es => EntsAt s (T.eb i) es ∧ es.length ≤ T.room i
  | i, .join es l r _ _ => (i ≠ 1 → EntsAt s (T.eb i) es ∧ es.length ≤ T.room i) ∧ EntT T s (2 * i) l ∧ EntT T s (2 * i + 1) r

abbrev UseAt := UseB
abbrev ChgW := ChgB
def Wrk (a : Nat) : Prop := 0x118000 ≤ a ∧ a < 0x190000 ∨ 0x58c000 ≤ a ∧ a < 0x5b8000

def LazyTop (image : Image) (b : Word) (cL c0 : Nat) : Prop :=
  ∀ (T : Tab) (c : Ctx) (β n : Nat) (tl tr : Tr) (k : Nat) (s : MachineState), Signer.Plain c → TabOK T → Env T s → Fits T c (.join β n tl tr) 1 k 0 → s.pc = ad b 48 →
    s.getReg .x8 = 1#64 → s.getReg .x9 = BitVec.ofNat 64 T.tb → s.getReg .x24 = BitVec.ofNat 64 (Tab.sa 1) →
    LazyAt T s (.join β n tl tr) 1 0 (.join [] (PSt.init tl) (PSt.init tr) 0 []) →
    Amt image s (fillP β (nextP c tl (k - 1) 0) (nextP c tr (k - 1) 1) (tl.cap + tr.cap) ⟨PSt.init tl, PSt.init tr, 0, []⟩)
      (cL * (tl.hardAt + tr.hardAt) + c0) fun u y κ m =>
        Env T u ∧ RegsPreserved allClob s u ∧ MemEqOutside (Wr T) s u ∧ Chg T (Sub 1) s u ∧
        LazyAt T u (.join β n tl tr) 1 0 (.join [] y.2.l y.2.r y.2.s y.2.q) ∧
        y.2.l.es.length = (y.2.s + 1) / 2 ∧ y.2.r.es.length = y.2.s / 2 ∧ Even tl y.2.l ∧ Even tr y.2.r ∧
        m = tot y.2.l + tot y.2.r ∧ κ ≤ cL * m + c0 ∧
        match y.2.q with
        | [] => u.pc = ad b 116
        | p :: _ => u.pc = ad b 67 ∧ u.getReg .x9 = BitVec.ofNat 64 T.tb ∧ u.getReg .x10 = BitVec.ofNat 64 p.1 ∧ u.getReg .x11 = BitVec.ofNat 64 p.2

def BatchTopAt (μ : Tab → Nat → Nat) (image : Image) (b : Word) (cL : Nat) (W : Tab → Tr → Nat → Nat) : Prop :=
  ∀ (T : Tab) (c : Ctx) (t : Tr) (i k x : Nat) (st : PSt) (s : MachineState), Signer.Plain c → T.tip0 ≤ 512 → TabOK T → Lim T → Env T s → T.Nd i → Fits { T with bt := μ T } c t i k x → s.pc = ad b 118 → AtN T s i → MarkZ s →
    LazyAt T s t i st.es.length st → Even t st → Pd t st →
    Amt image s (batchP c t k x st) (W T t i - cL * tot st) fun u y κ m =>
      Env T u ∧ RegsPreserved allClob s u ∧ MemEqOutside (Wr T) s u ∧ ChgW T (Sub i) s u ∧ u.pc = ad b 304 ∧ AtN T u i ∧ MarkZ u ∧
      EntT T u i y.1 ∧ UseAt T u i y.1.es y.2.2 ∧ m + tot st ≤ t.hardAt ∧ κ + cL * tot st ≤ W T t i

abbrev BatchTop := BatchTopAt Tab.bt


def Wf : Tr → PSt → Prop
  | .tip r, .tip es => es.length ≤ r ∧ ∀ e ∈ es, InMerkle e.v
  | .join _ _ tl tr, .join es l r _ q => (∀ e ∈ es, InMerkle e.v ∧ e.li < l.es.length ∧ e.ri < r.es.length) ∧ (∀ p ∈ q, p.1 < l.es.length ∧ p.2 < r.es.length) ∧ Wf tl l ∧ Wf tr r
  | _, _ => False

theorem wf_init : ∀ t, Wf t (PSt.init t)
  | .tip _ => ⟨Nat.zero_le _, by simp⟩
  | .join _ _ l r => ⟨by simp, by simp, wf_init l, wf_init r⟩

theorem getD_mem {es : List PEnt} {j : Nat} (h : j < es.length) : es.getD j default ∈ es := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

theorem Wf.pick : ∀ {t : Tr} {st : PSt} {j : Nat}, Wf t st → j < st.es.length → Fit t (st.pick j)
  | .tip _, .tip _, _, h, hj => ⟨h.2 _ (getD_mem hj), lt_of_lt_of_le hj h.1⟩
  | .join .., .join .., _, h, hj => ⟨(h.1 _ (getD_mem hj)).1, Wf.pick h.2.2.1 (h.1 _ (getD_mem hj)).2.1, Wf.pick h.2.2.2 (h.1 _ (getD_mem hj)).2.2⟩

theorem newP_lt {b : Nat} {X Y : List PEnt} {s : Nat} {p : Nat × Nat} (h : p ∈ newP b X Y s) : p.1 < X.length ∧ p.2 < Y.length := by
  unfold newP at h
  split_ifs at h with hs
  · split at h
    · simp at h
    · rename_i e he
      have := (List.getElem?_eq_some_iff.1 he).1
      simp only [List.mem_map, List.mem_filter, List.mem_range] at h
      obtain ⟨j, hj, rfl⟩ := h
      exact ⟨this, by dsimp only; omega⟩
  · split at h
    · simp at h
    · rename_i e he
      have := (List.getElem?_eq_some_iff.1 he).1
      simp only [List.mem_map, List.mem_filter, List.mem_range] at h
      obtain ⟨j, hj, rfl⟩ := h
      exact ⟨by dsimp only; omega, this⟩

theorem inM (a : BitVec 256) : InMerkle (merkleNodeOf a) := inMerkle_merkleNodeOf a

theorem path_ask {c : Ctx} (plain : Signer.Plain c) {k i : Nat} {l r : PSt} {p : Nat × Nat} : PathInv (fun e : PEnt => InMerkle e.v ∧ e.li = p.1 ∧ e.ri = p.2) (askP c k i l r p) := by
  unfold Signer.Plain at plain
  simp only [askP, plain, pure_bind]
  exact fun a => ⟨inM a, rfl, rfl⟩
theorem path_tip {c : Ctx} (plain : Signer.Plain c) {k i n : Nat} : PathInv (fun e : PEnt => InMerkle e.v) (tipP c k i n) := by
  unfold Signer.Plain at plain
  simp only [tipP, plain, pure_bind]
  exact fun a => inM a

def NxW (t : Tr) (nx : PSt → OracleComp HashSpec (Bool × PSt)) : Prop := ∀ st, Wf t st → PathInv (fun y => Wf t y.2 ∧ st.es.length ≤ y.2.es.length) (nx st)

structure HW (tl tr : Tr) (h h' : HalfP) : Prop where
  l : Wf tl h'.l
  r : Wf tr h'.r
  ll : h.l.es.length ≤ h'.l.es.length
  rr : h.r.es.length ≤ h'.r.es.length
  q : ∀ p ∈ h'.q, p.1 < h'.l.es.length ∧ p.2 < h'.r.es.length

theorem fill_wf {b : Nat} {tl tr : Tr} {nl nr : PSt → OracleComp HashSpec (Bool × PSt)} (hl : NxW tl nl) (hr : NxW tr nr) : ∀ (f : Nat) (g h : HalfP), HW tl tr g h →
    PathInv (fun y => HW tl tr g y.2) (fillP b nl nr f h)
  | 0, _, _, w => w
  | f + 1, g, h, w => by
    rw [fillP]
    split_ifs with h1 h2
    · exact w
    · refine PathInv.bind (hl h.l w.l) fun y hy => ?_
      obtain ⟨ok, l'⟩ := y
      dsimp only at hy ⊢
      split_ifs
      · exact fill_wf hl hr f g _ ⟨hy.1, w.r, w.ll.trans hy.2, w.rr, fun p hp => newP_lt hp⟩
      · exact ⟨hy.1, w.r, w.ll.trans hy.2, w.rr, fun p hp => ⟨(w.q p hp).1.trans_le hy.2, (w.q p hp).2⟩⟩
    · refine PathInv.bind (hr h.r w.r) fun y hy => ?_
      obtain ⟨ok, r'⟩ := y
      dsimp only at hy ⊢
      split_ifs
      · exact fill_wf hl hr f g _ ⟨w.l, hy.1, w.ll, w.rr.trans hy.2, fun p hp => newP_lt hp⟩
      · exact ⟨w.l, hy.1, w.ll, w.rr.trans hy.2, fun p hp => ⟨(w.q p hp).1, (w.q p hp).2.trans_le hy.2⟩⟩

theorem next_wf (c : Ctx) (plain : Signer.Plain c) : ∀ (t : Tr) (k i : Nat), NxW t (nextP c t k i)
  | .tip r, k, i, .tip es, w => by
    rw [nextP]
    split_ifs with h
    · refine PathInv.bind (path_tip plain) fun e he => ?_
      refine ⟨⟨by simp only [List.length_append, List.length_singleton]; omega, fun x hx => ?_⟩, by simp [PSt.es]⟩
      rcases List.mem_append.1 hx with h | h
      · exact w.2 x h
      · rw [List.mem_singleton.1 h]; exact he
    · exact ⟨w, le_rfl⟩
  | .join b n tl tr, k, i, .join es l r s q, w => by
    rw [nextP]
    split_ifs with h
    · refine PathInv.bind (fill_wf (next_wf c plain tl _ _) (next_wf c plain tr _ _) _ ⟨l, r, s, q⟩ ⟨l, r, s, q⟩ ⟨w.2.2.1, w.2.2.2, le_rfl, le_rfl, w.2.1⟩) fun y hy => ?_
      obtain ⟨ok, hh⟩ := y
      dsimp only at hy ⊢
      have old : ∀ e ∈ es, InMerkle e.v ∧ e.li < hh.l.es.length ∧ e.ri < hh.r.es.length := fun e he =>
        ⟨(w.1 e he).1, (w.1 e he).2.1.trans_le hy.ll, (w.1 e he).2.2.trans_le hy.rr⟩
      split
      · rename_i p q' hq
        refine PathInv.bind (path_ask plain) fun e he => ?_
        have hp := hy.q p (by rw [hq]; exact List.mem_cons_self ..)
        refine ⟨⟨fun x hx => ?_, fun x hx => hy.q x (by rw [hq]; exact List.mem_cons_of_mem _ hx), hy.l, hy.r⟩, by simp [PSt.es]⟩
        rcases List.mem_append.1 hx with h | h
        · exact old x h
        · rw [List.mem_singleton.1 h]; exact ⟨he.1, he.2.1 ▸ hp.1, he.2.2 ▸ hp.2⟩
      · exact ⟨⟨old, hy.q, hy.l, hy.r⟩, le_rfl⟩
    · exact ⟨w, le_rfl⟩
  | .tip _, _, _, .join .., w => w.elim
  | .join .., _, _, .tip _, w => w.elim

theorem tips_wf (c : Ctx) (plain : Signer.Plain c) (k i : Nat) : ∀ (m : Nat) (es : List PEnt), (∀ e ∈ es, InMerkle e.v) →
    PathInv (fun es' : List PEnt => es'.length = es.length + m ∧ ∀ e ∈ es', InMerkle e.v) (tipsP c k i m es)
  | 0, _, h => ⟨rfl, h⟩
  | m + 1, es, h => by
    rw [tipsP]
    refine PathInv.bind (path_tip plain) fun e he => ?_
    refine PathInv.mono (tips_wf c plain k i m (es ++ [e]) fun x hx => ?_) fun es' h' => ⟨by rw [h'.1]; simp; omega, h'.2⟩
    rcases List.mem_append.1 hx with h1 | h1
    · exact h x h1
    · rw [List.mem_singleton.1 h1]; exact he

def EW (a b : Nat) (es : List PEnt) : Prop := ∀ e ∈ es, InMerkle e.v ∧ e.li < a ∧ e.ri < b

theorem EW.add {a b : Nat} {es : List PEnt} (h : EW a b es) {e : PEnt} (he : InMerkle e.v ∧ e.li < a ∧ e.ri < b) : EW a b (es ++ [e]) := fun x hx => by
  rcases List.mem_append.1 hx with h1 | h1
  · exact h x h1
  · rw [List.mem_singleton.1 h1]; exact he

theorem more_wf (c : Ctx) (plain : Signer.Plain c) (b n k i : Nat) (l r : PSt) (X Y : List PEnt) {A B : Nat} (hX : X.length ≤ A) (hY : Y.length ≤ B) : ∀ (f : Nat) (es : List PEnt) (s : Nat) (q : List (Nat × Nat)),
    EW A B es → (∀ p ∈ q, p.1 < A ∧ p.2 < B) → PathInv (fun es' => EW A B es' ∧ es.length ≤ es'.length) (moreP c b n k i l r X Y f es s q)
  | 0, _, _, _, h, _ => ⟨h, le_rfl⟩
  | f + 1, es, s, q, h, hq => by
    unfold moreP
    by_cases h1 : n ≤ es.length
    · rw [if_pos h1]; exact ⟨h, le_rfl⟩
    · rw [if_neg h1]
      cases q with
      | cons p q' =>
        dsimp only
        have hp := hq p (List.mem_cons_self ..)
        refine PathInv.bind (path_ask plain) fun e he => ?_
        exact PathInv.mono (more_wf c plain b n k i l r X Y hX hY f _ s q' (h.add ⟨he.1, he.2.1 ▸ hp.1, he.2.2 ▸ hp.2⟩) fun p hp => hq p (List.mem_cons_of_mem _ hp))
          fun es' h' => ⟨h'.1, by have := h'.2; simp only [List.length_append, List.length_singleton] at this; omega⟩
      | nil =>
        dsimp only
        split_ifs
        · exact more_wf c plain b n k i l r X Y hX hY f es (s + 1) _ h fun p hp => ⟨(newP_lt hp).1.trans_le hX, (newP_lt hp).2.trans_le hY⟩
        · exact ⟨h, le_rfl⟩

theorem use_wf (c : Ctx) (plain : Signer.Plain c) (k i : Nat) (l r : PSt) (F : List PEnt) {A B : Nat} : ∀ (ps : List (Nat × Nat)) (es : List PEnt) (out : List Nat), EW A B es → F.length ≤ es.length →
    (∀ p ∈ ps, p.1 < A ∧ p.2 < B) → (∀ j ∈ out, j < es.length) →
    PathInv (fun y : List PEnt × List Nat => EW A B y.1 ∧ es.length ≤ y.1.length ∧ ∀ j ∈ y.2, j < y.1.length) (useP c k i l r F ps es out)
  | [], _, _, h, _, _, ho => ⟨h, le_rfl, ho⟩
  | p :: ps, es, out, h, hF, hp, ho => by
    have p1 := hp p (List.mem_cons_self ..)
    have p2 : ∀ x ∈ ps, x.1 < A ∧ x.2 < B := fun x hx => hp x (List.mem_cons_of_mem _ hx)
    rw [useP]
    split
    · rename_i j hj
      refine use_wf c plain k i l r F ps es _ h hF p2 fun x hx => ?_
      rcases List.mem_append.1 hx with h1 | h1
      · exact ho x h1
      · rw [List.mem_singleton.1 h1]
        exact (List.findIdx?_eq_some_iff_getElem.1 hj).1.trans_le hF
    · refine PathInv.bind (path_ask plain) fun e he => ?_
      refine PathInv.mono (use_wf c plain k i l r F ps (es ++ [e]) _ (h.add ⟨he.1, he.2.1 ▸ p1.1, he.2.2 ▸ p1.2⟩) (by simp only [List.length_append]; omega) p2 fun x hx => ?_)
        fun y hy => ⟨hy.1, by have := hy.2.1; simp only [List.length_append, List.length_singleton] at this; omega, hy.2.2⟩
      simp only [List.length_append, List.length_singleton]
      rcases List.mem_append.1 hx with h1 | h1
      · have := ho x h1; omega
      · rw [List.mem_singleton.1 h1]; omega

theorem pairs_mem {b : Nat} {l r : PSt} {L R : List Nat} {p : Nat × Nat} (h : p ∈ pairsP b l r L R) : p.1 ∈ L ∧ p.2 ∈ R := by
  simp only [pairsP, List.mem_flatMap, List.mem_map, List.mem_filter] at h
  obtain ⟨x, hx, y, hy, rfl⟩ := h
  exact ⟨hx, hy.1⟩

theorem batch_wf (c : Ctx) (plain : Signer.Plain c) : ∀ (t : Tr) (k i : Nat) (st : PSt), Wf t st →
    PathInv (fun y : PSt × Nat × List Nat => Wf t y.1 ∧ st.es.length ≤ y.1.es.length ∧ ∀ j ∈ y.2.2, j < y.1.es.length) (batchP c t k i st)
  | .tip r, k, i, .tip es, w => by
    rw [batchP]
    refine PathInv.bind (tips_wf c plain k i _ es w.2) fun es' h => ?_
    have := w.1
    exact ⟨⟨by rw [h.1]; omega, h.2⟩, by show es.length ≤ es'.length; omega, fun j hj => List.mem_range.1 (List.mem_filter.1 hj).1⟩
  | .join b n tl tr, k, i, .join es l r s q, w => by
    rw [batchP]
    refine PathInv.bind (batch_wf c plain tl _ _ l w.2.2.1) fun y hy => PathInv.bind (batch_wf c plain tr _ _ r w.2.2.2) fun z hz => ?_
    obtain ⟨l', nl, ul⟩ := y
    obtain ⟨r', nr, ur⟩ := z
    dsimp only at hy hz ⊢
    have old : EW l'.es.length r'.es.length es := fun e he => ⟨(w.1 e he).1, (w.1 e he).2.1.trans_le hy.2.1, (w.1 e he).2.2.trans_le hz.2.1⟩
    have oq : ∀ p ∈ q, p.1 < l'.es.length ∧ p.2 < r'.es.length := fun p hp => ⟨(w.2.1 p hp).1.trans_le hy.2.1, (w.2.1 p hp).2.trans_le hz.2.1⟩
    refine PathInv.bind (more_wf c plain b n k i l' r' _ _ (List.length_take_le' _ _) (List.length_take_le' _ _) _ es s q old oq) fun F hF => ?_
    refine PathInv.bind (use_wf c plain k i l' r' F _ F [] hF.1 le_rfl (fun p hp => ?_) (by simp)) fun u hu => ?_
    · have := pairs_mem (List.mem_of_mem_take hp)
      exact ⟨hy.2.2 _ this.1, hz.2.2 _ this.2⟩
    · obtain ⟨es', out⟩ := u
      exact ⟨⟨hu.1, oq, hy.1, hz.1⟩, hF.2.trans hu.2.1, fun j hj => hu.2.2 j (List.mem_filter.1 hj).1⟩
  | .tip _, _, _, .join .., w => w.elim
  | .join .., _, _, .tip _, w => w.elim

theorem fit_search (c : Ctx) (plain : Signer.Plain c) (t : Tr) (k : Nat) : PathInv (fun r : Option (VT × VT) => ∀ p, r = some p → FitPair t p) (searchP c t k) := by
  cases t with
  | tip _ => intro p hp; cases hp
  | join b n tl tr =>
    rw [searchP]
    refine PathInv.bind (fill_wf (next_wf c plain tl _ _) (next_wf c plain tr _ _) _ _ _ ⟨wf_init tl, wf_init tr, le_rfl, le_rfl, by simp⟩) fun y hy => ?_
    obtain ⟨ok, h⟩ := y
    dsimp only at hy ⊢
    split
    · rename_i p q' hq _
      intro x hx
      cases hx
      have := hy.q p (by rw [hq]; exact List.mem_cons_self ..)
      exact ⟨hy.l.pick this.1, hy.r.pick this.2⟩
    · refine PathInv.bind (batch_wf c plain tl _ _ _ hy.l) fun y hy' => PathInv.bind (batch_wf c plain tr _ _ _ hy.r) fun z hz => ?_
      intro x hx
      obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hx
      have := pairs_mem (List.mem_of_mem_head? hp)
      exact ⟨hy'.1.pick (hy'.2.2 _ this.1), hz.1.pick (hz.2.2 _ this.2)⟩

end ShrincsGolfCandidate.S2769.Machine.Sr

end E1SrTop

section E1SrTopBlk


namespace ShrincsGolfCandidate.S2769.Machine.Sr.Top

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

abbrev bS (i n : Nat) : List (BitVec 32) := (CODE_ms_search.drop i).take n

shrincs_block kE := symRun {} (bS 0 18) 0x1000#64 18
shrincs_block kE2 := symRun {} (bS 18 6) 0x1000#64 6
shrincs_block kZ1 := symRun {} (bS 24 3) 0x1000#64 9
shrincs_block kZ2 := symRun {} (bS 27 1) 0x1000#64 1
shrincs_block kZ3 := symRun {} (bS 29 10) 0x1000#64 19
shrincs_block kL := symRun {} (bS 39 3) 0x1000#64 3
shrincs_block kF1 := symRun {} (bS 68 1) 0x1000#64 1
shrincs_block kF2 := symRun {} (bS 69 2) 0x1000#64 2
shrincs_block kV := symRun {} (bS 71 1) 0x1000#64 9
shrincs_block kV2 := symRun {} (bS 72 2) 0x1000#64 2
shrincs_block kR := symRun {} (bS 74 3) 0x1000#64 3
shrincs_block kR2 := symRun {} (bS 78 1) 0x1000#64 9
shrincs_block kN := symRun {} (bS 79 3) 0x1000#64 9
shrincs_block kP0 := symRun {} (bS 83 2) 0x1000#64 2
shrincs_block kPV := symRun {} (bS 85 1) 0x1000#64 9
shrincs_block kPV2 := symRun {} (bS 86 2) 0x1000#64 2
shrincs_block kP1 := symRun {} (bS 89 10) 0x1000#64 10
shrincs_block kP2 := symRun {} (bS 99 2) 0x1000#64 2
shrincs_block kP2end := symRun {} (bS 102 1) 0x1000#64 1
shrincs_block kP3 := symRun {} (bS 103 8) 0x1000#64 8
shrincs_block kPN := symRun {} (bS 111 3) 0x1000#64 9
shrincs_block kPE := symRun {} (bS 114 2) 0x1000#64 2
shrincs_block kS := symRun {} (bS 117 1) 0x1000#64 1
shrincs_block kD := symRun {} (bS 118 1) 0x1000#64 9
shrincs_block kD2 := symRun {} (bS 119 3) 0x1000#64 3
shrincs_block kM := symRun {} (bS 304 3) 0x1000#64 9
shrincs_block kM2 := symRun {} (bS 307 5) 0x1000#64 9
shrincs_block kQ0 := symRun {} (bS 313 7) 0x1000#64 7
shrincs_block kQ1 := symRun {} (bS 320 2) 0x1000#64 9
shrincs_block kQ2 := symRun {} (bS 322 2) 0x1000#64 2
shrincs_block kQ3 := symRun {} (bS 325 14) 0x1000#64 14
shrincs_block kQ4 := symRun {} (bS 339 3) 0x1000#64 3
shrincs_block kQ5 := symRun {} (bS 342 3) 0x1000#64 9
shrincs_block kQ6 := symRun {} (bS 345 1) 0x1000#64 1
shrincs_block kX := symRun {} (bS 346 14) 0x1000#64 14

variable {image : Image} {b : Word}

theorem tE (hc : CodeAt image b (CODE_ms_search.take 42)) (s : MachineState) (hpc : s.pc = ad b 0) (h0 : Ok (s.getReg .x2 + 18446744073709551472#64)) (h1 : Ok (s.getReg .x2 + 18446744073709551480#64)) (h2 : Ok (s.getReg .x2 + 18446744073709551488#64)) (h3 : Ok (s.getReg .x2 + 18446744073709551496#64)) (h4 : Ok (s.getReg .x2 + 18446744073709551504#64)) (h5 : Ok (s.getReg .x2 + 18446744073709551512#64)) (h6 : Ok (s.getReg .x2 + 18446744073709551520#64)) (h7 : Ok (s.getReg .x2 + 18446744073709551528#64)) (h8 : Ok (s.getReg .x2 + 18446744073709551536#64)) (h9 : Ok (s.getReg .x2 + 18446744073709551544#64)) (h10 : Ok (s.getReg .x2 + 18446744073709551552#64)) (h11 : Ok (s.getReg .x2 + 18446744073709551560#64)) (h12 : Ok (s.getReg .x2 + 18446744073709551568#64)) (h13 : Ok (s.getReg .x2 + 18446744073709551576#64)) :
    ∃ t, Stp image b 18 18 [.x2, .x9, .x18, .x19] s t ∧
      t.getReg .x2 = s.getReg .x2 + 18446744073709551472#64 ∧
      t.getReg .x9 = s.getReg .x10 ∧
      t.getReg .x18 = s.getReg .x12 ∧
      t.getReg .x19 = s.getReg .x11 ∧
      ∀ a, t.getMem a = if a = s.getReg .x2 + 18446744073709551576#64 then s.getReg .x10 else if a = s.getReg .x2 + 18446744073709551568#64 then s.getReg .x27 else if a = s.getReg .x2 + 18446744073709551560#64 then s.getReg .x26 else if a = s.getReg .x2 + 18446744073709551552#64 then s.getReg .x25 else if a = s.getReg .x2 + 18446744073709551544#64 then s.getReg .x24 else if a = s.getReg .x2 + 18446744073709551536#64 then s.getReg .x23 else if a = s.getReg .x2 + 18446744073709551528#64 then s.getReg .x22 else if a = s.getReg .x2 + 18446744073709551520#64 then s.getReg .x21 else if a = s.getReg .x2 + 18446744073709551512#64 then s.getReg .x20 else if a = s.getReg .x2 + 18446744073709551504#64 then s.getReg .x19 else if a = s.getReg .x2 + 18446744073709551496#64 then s.getReg .x18 else if a = s.getReg .x2 + 18446744073709551488#64 then s.getReg .x9 else if a = s.getReg .x2 + 18446744073709551480#64 then s.getReg .x8 else if a = s.getReg .x2 + 18446744073709551472#64 then s.getReg .x1 else s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kE rfl (CodeAt.sub hc 0 18 (by decide)) s hpc (by simp only [Result.obligs, kE.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), (rfl), (rfl), fun a => by simp only [SymState.toState_getMem, kE.res, memEval, Addr.eval, E.eval, BitVec.add_zero] <;> rfl⟩
  rw [SymState.toState_pc]; dsimp only [kE.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tE2 (hc : CodeAt image b (CODE_ms_search.take 42)) (s : MachineState) (hpc : s.pc = ad b 18) (h0 : Ok (s.getReg .x10)) (h1 : Ok (s.getReg .x10 + 8#64)) (h2 : Ok (s.getReg .x10 + 16#64)) :
    ∃ t, Stp image b 6 24 [.x5, .x6, .x20, .x21, .x22, .x23] s t ∧
      t.getReg .x20 = s.getMem (s.getReg .x10) ∧
      t.getReg .x21 = s.getMem (s.getReg .x10 + 8#64) ∧
      t.getReg .x23 = s.getMem (s.getReg .x10 + 16#64) ∧
      t.getReg .x22 = 0x110000#64 ∧
      t.getReg .x5 = 0x110000#64 ∧
      t.getReg .x6 = 0x130000#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kE2 rfl (CodeAt.sub hc 18 6 (by decide)) s hpc (by simp only [Result.obligs, kE2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h2, h1, h0⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), (rfl), (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kE2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tZ1 (hc : CodeAt image b (CODE_ms_search.take 42)) (s : MachineState) (hpc : s.pc = ad b 24) (h0 : Ok (s.getReg .x5)) :
    ∃ t, Stp image b 3 (if (s.getReg .x5 + 8#64).toNat < (s.getReg .x6).toNat then 24 else 27) [.x5] s t ∧
      t.getReg .x5 = s.getReg .x5 + 8#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x5 then 0#64 else s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kZ1 rfl (CodeAt.sub hc 24 3 (by decide)) s hpc (by simp only [Result.obligs, kZ1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact h0), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), fun a => by simp only [SymState.toState_getMem, kZ1.res, memEval, Addr.eval, E.eval, BitVec.add_zero] <;> rfl⟩
  rw [SymState.toState_pc]; dsimp only [kZ1.res, E.eval]; exact pcT (by sr_c) rfl rfl

theorem tZ2 (hc : CodeAt image b (CODE_ms_search.take 42)) (s : MachineState) (hpc : s.pc = ad b 27) :
    ∃ t, Stp image b 1 28 [.x5] s t ∧
      t.getReg .x5 = 0x5b8000#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kZ2 rfl (CodeAt.sub hc 27 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kZ2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tZ3 (hc : CodeAt image b (CODE_ms_search.take 42)) (s : MachineState) (hpc : s.pc = ad b 29) (h0 : Ok (s.getReg .x5)) (h1 : Ok (s.getReg .x5 + 8#64)) (h2 : Ok (s.getReg .x5 + 16#64)) (h3 : Ok (s.getReg .x5 + 24#64)) (h4 : Ok (s.getReg .x5 + 32#64)) (h5 : Ok (s.getReg .x5 + 40#64)) (h6 : Ok (s.getReg .x5 + 48#64)) (h7 : Ok (s.getReg .x5 + 56#64)) :
    ∃ t, Stp image b 10 (if (s.getReg .x5 + 64#64).toNat < (s.getReg .x6).toNat then 29 else 39) [.x5] s t ∧
      t.getReg .x5 = s.getReg .x5 + 64#64 ∧
      ∀ a, t.getMem a = if a = s.getReg .x5 + 56#64 then 0#64 else if a = s.getReg .x5 + 48#64 then 0#64 else if a = s.getReg .x5 + 40#64 then 0#64 else if a = s.getReg .x5 + 32#64 then 0#64 else if a = s.getReg .x5 + 24#64 then 0#64 else if a = s.getReg .x5 + 16#64 then 0#64 else if a = s.getReg .x5 + 8#64 then 0#64 else if a = s.getReg .x5 then 0#64 else s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kZ3 rfl (CodeAt.sub hc 29 10 (by decide)) s hpc (by simp only [Result.obligs, kZ3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h7, h6, h5, h4, h3, h2, h1, h0⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), fun a => by simp only [SymState.toState_getMem, kZ3.res, memEval, Addr.eval, E.eval, BitVec.add_zero] <;> rfl⟩
  rw [SymState.toState_pc]; dsimp only [kZ3.res, E.eval]; exact pcT (by sr_c) rfl rfl

theorem tL (hc : CodeAt image b (CODE_ms_search.take 42)) (s : MachineState) (hpc : s.pc = ad b 39) :
    ∃ t, Stp image b 3 48 [.x8, .x24] s t ∧
      t.getReg .x8 = 1#64 ∧
      t.getReg .x24 = s.getReg .x22 + 32#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kL rfl (CodeAt.sub hc 39 3 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kL.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

def MainAt (image : Image) (b : Word) : Prop :=
  CodeAt image b CODE_ms_search ∨ CodeAt image b CODE_SG_ms_search

theorem MainAt.cut (hc : MainAt image b) (i n : Nat)
    (h : i + n ≤ CODE_ms_search.length)
    (he : (CODE_SG_ms_search.drop i).take n = bS i n := by rfl) :
    CodeAt image (ad b i) (bS i n) := by
  rcases hc with h0 | h0
  · exact CodeAt.sub h0 i n h
  · rw [← he]; exact CodeAt.sub h0 i n h

theorem mainOfWalk {T : Tab} {δ : Nat} (hc : WalkAt image b T δ) : MainAt image b :=
  hc.path.elim (fun h => Or.inl h.1.search) (fun h => Or.inr h.1.search)

theorem tF1 (hc : MainAt image b) (s : MachineState) (hpc : s.pc = ad b 68) (h0 : Ok (s.getReg .x19 + 120#64)) :
    ∃ t, Stp image b 1 69 [] s t ∧
      ∀ a, t.getMem a = if a = s.getReg .x19 + 120#64 then s.getReg .x11 else s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kF1 rfl (hc.cut 68 1 (by decide)) s hpc (by simp only [Result.obligs, kF1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact h0), ?_, SymState.regsPreserved rfl s _⟩,
    fun a => by simp only [SymState.toState_getMem, kF1.res, memEval, Addr.eval, E.eval, BitVec.add_zero] <;> rfl⟩
  rw [SymState.toState_pc]; dsimp only [kF1.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tF2 (hc : MainAt image b) (s : MachineState) (hpc : s.pc = ad b 69) :
    ∃ t, Stp image b 2 71 [.x8, .x27] s t ∧
      t.getReg .x8 = 2#64 ∧
      t.getReg .x27 = 2#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kF2 rfl (hc.cut 69 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kF2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tV (hc : CodeAt image b (CODE_ms_search.take 101)) (s : MachineState) (hpc : s.pc = ad b 71) :
    ∃ t, Stp image b 1 (if s.getReg .x8 = s.getReg .x27 then 72 else 74) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kV rfl (CodeAt.sub hc 71 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kV.res, E.eval]; exact pcF (by sr_c) rfl rfl

theorem tV2 (hc : CodeAt image b (CODE_ms_search.take 101)) (s : MachineState) (hpc : s.pc = ad b 72) :
    ∃ t, Stp image b 2 74 [.x9, .x27] s t ∧
      t.getReg .x27 = s.getReg .x27 <<< 1 ∧
      t.getReg .x9 = s.getReg .x9 + 64#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kV2 rfl (CodeAt.sub hc 72 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kV2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tR (hc : CodeAt image b (CODE_ms_search.take 101)) (s : MachineState) (hpc : s.pc = ad b 74) (h0 : Ok (s.getReg .x22 + s.getReg .x8 <<< 5)) :
    ∃ t, Stp image b 3 77 [.x5, .x25] s t ∧
      t.getReg .x25 = s.getMem (s.getReg .x22 + s.getReg .x8 <<< 5) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kR rfl (CodeAt.sub hc 74 3 (by decide)) s hpc (by simp only [Result.obligs, kR.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact h0), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kR.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tR2 (hc : CodeAt image b (CODE_ms_search.take 101)) (s : MachineState) (hpc : s.pc = ad b 78) :
    ∃ t, Stp image b 1 (if s.getReg .x17 = 0#64 then 79 else 116) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kR2 rfl (CodeAt.sub hc 78 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kR2.res, E.eval]; exact pcF (by sr_c) rfl rfl

theorem tN (hc : CodeAt image b (CODE_ms_search.take 101)) (s : MachineState) (hpc : s.pc = ad b 79) :
    ∃ t, Stp image b 3 (if (s.getReg .x8 + 1#64).toNat < (s.getReg .x20 <<< 1).toNat then 71 else 82) [.x5, .x8] s t ∧
      t.getReg .x8 = s.getReg .x8 + 1#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kN rfl (CodeAt.sub hc 79 3 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kN.res, E.eval]; exact pcT (by sr_c) rfl rfl

theorem tP0 (hc : CodeAt image b (CODE_ms_search.take 101)) (s : MachineState) (hpc : s.pc = ad b 83) :
    ∃ t, Stp image b 2 85 [.x8, .x27] s t ∧
      t.getReg .x8 = 2#64 ∧
      t.getReg .x27 = 2#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kP0 rfl (CodeAt.sub hc 83 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kP0.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tPV (hc : CodeAt image b (CODE_ms_search.take 101)) (s : MachineState) (hpc : s.pc = ad b 85) :
    ∃ t, Stp image b 1 (if s.getReg .x8 = s.getReg .x27 then 86 else 88) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kPV rfl (CodeAt.sub hc 85 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kPV.res, E.eval]; exact pcF (by sr_c) rfl rfl

theorem tPV2 (hc : CodeAt image b (CODE_ms_search.take 101)) (s : MachineState) (hpc : s.pc = ad b 86) :
    ∃ t, Stp image b 2 88 [.x9, .x27] s t ∧
      t.getReg .x27 = s.getReg .x27 <<< 1 ∧
      t.getReg .x9 = s.getReg .x9 + 64#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kPV2 rfl (CodeAt.sub hc 86 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kPV2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tP1 (hc : CodeAt image b (CODE_ms_search.take 101)) (s : MachineState) (hpc : s.pc = ad b 89) (h0 : Ok ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64)) (h1 : Ok ((s.getReg .x13 + (s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64) <<< 1 + s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64)) <<< 3))) (h2 : Ok ((s.getReg .x13 + (s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64) <<< 1 + s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64)) <<< 3) + 8#64)) (h3 : Ok ((s.getReg .x13 + (s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64) <<< 1 + s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64)) <<< 3) + 16#64)) :
    ∃ t, Stp image b 10 99 [.x5, .x7, .x14, .x15, .x16, .x28, .x31] s t ∧
      t.getReg .x31 = (s.getReg .x19 + s.getReg .x8 <<< 5) ∧
      t.getReg .x14 = s.getMem (s.getReg .x13 + (s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64) <<< 1 + s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64)) <<< 3) ∧
      t.getReg .x15 = s.getMem ((s.getReg .x13 + (s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64) <<< 1 + s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64)) <<< 3) + 8#64) ∧
      t.getReg .x16 = s.getMem ((s.getReg .x13 + (s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64) <<< 1 + s.getMem ((s.getReg .x19 + s.getReg .x8 <<< 5) + 24#64)) <<< 3) + 16#64) ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kP1 rfl (CodeAt.sub hc 89 10 (by decide)) s hpc (by simp only [Result.obligs, kP1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h3, h2, h1, h0⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kP1.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tP2 {T : Tab} {d : Nat} (hc : WalkAt image b T d) (s : MachineState) (hpc : s.pc = ad b 99) (flag : s.getReg .x23 = if T.few then 127#64 else 0#64) (h0 : Ok (s.getReg .x31)) (h1 : Ok (s.getReg .x31 + 8#64)) (h2 : Ok (s.getReg .x31 + 16#64)) :
    ∃ t, Stp image b (4 + d) (if (s.getReg .x8).toNat < (s.getReg .x20).toNat then 103 else 111) [] s t ∧
      ∀ a, t.getMem a = if a = s.getReg .x31 + 16#64 then 0#64 else if a = s.getReg .x31 + 8#64 then s.getReg .x15 else if a = s.getReg .x31 then s.getReg .x14 else s.getMem a := by
  have a := symRun_reloc kP2 rfl (CodeAt.sub hc.search 99 2 (by decide)) s hpc (by
    simp only [Result.obligs, kP2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]
    exact ⟨h1,h0⟩)
  have p : kP2.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 99) - 0x1000#64) = ad b 101 := by
    dsimp only [kP2.res,E.eval]; exact bv_reloc_off _ _ _ _ rfl
  rw [p] at a
  let u := kP2.res.st.toState s (ad b 101)
  let v := (u.setMem (s.getReg .x31 + 16#64) 0#64).setPC (ad b 102)
  have z := hc.clear u rfl flag h2
  have suf : CodeAt image (ad b 102) (bS 102 1) := by
    rcases hc.path with ⟨h,_⟩ | ⟨h,_⟩ <;> exact CodeAt.sub h.search 102 1 (by decide)
  have r := symRun_reloc kP2end rfl suf v rfl trivial
  refine ⟨_,⟨((a.trans z).trans r).of_eq (by simp only [kP2.res,kP2end.res]; omega)
    (by simp only [kP2.res,kP2end.res]; omega),?_,fun reg _ => by cases reg <;> rfl⟩,fun w => ?_⟩
  · rw [SymState.toState_pc]; dsimp only [kP2end.res, E.eval]; exact pcF (by sr_c) rfl rfl
  · change (u.setMem (s.getReg .x31 + 16#64) 0#64).getMem w = _
    by_cases h : w = s.getReg .x31 + 16#64
    · rw [h, MachineState.getMem_setMem_eq, if_pos rfl]
    rw [MachineState.getMem_setMem_ne h, if_neg h]
    simp only [u, SymState.toState_getMem, kP2.res, memEval, Addr.eval, E.eval, BitVec.add_zero]

theorem tP3 {T : Tab} {d : Nat} (hc : WalkAt image b T d) (s : MachineState) (hpc : s.pc = ad b 103) (h0 : Ok (s.getReg .x19 + s.getReg .x8 <<< 6 + 24#64)) (h1 : Ok (s.getReg .x19 + s.getReg .x8 <<< 6 + 56#64)) :
    ∃ t, Stp image b 8 111 [.x5, .x6] s t ∧
      ∀ a, t.getMem a = if a = s.getReg .x19 + s.getReg .x8 <<< 6 + 56#64 then (s.getReg .x16 <<< 32) >>> 48 else if a = s.getReg .x19 + s.getReg .x8 <<< 6 + 24#64 then (s.getReg .x16 <<< 48) >>> 48 else s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kP3 rfl (show CodeAt image (ad b 103) (bS 103 8) by
    rcases hc.path with ⟨h,_⟩ | ⟨h,_⟩ <;> exact CodeAt.sub h.search 103 8 (by decide)) s hpc (by simp only [Result.obligs, kP3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h1, h0⟩), ?_, SymState.regsPreserved rfl s _⟩,
    fun a => by simp only [SymState.toState_getMem, kP3.res, memEval, Addr.eval, E.eval, BitVec.add_zero] <;> rfl⟩
  rw [SymState.toState_pc]; dsimp only [kP3.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tPN {T : Tab} {d : Nat} (hc : WalkAt image b T d) (s : MachineState) (hpc : s.pc = ad b 111) :
    ∃ t, Stp image b 3 (if (s.getReg .x8 + 1#64).toNat < (s.getReg .x20 <<< 1).toNat then 85 else 114) [.x5, .x8] s t ∧
      t.getReg .x8 = s.getReg .x8 + 1#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kPN rfl (show CodeAt image (ad b 111) (bS 111 3) by
    rcases hc.path with ⟨h,_⟩ | ⟨h,_⟩ <;> exact CodeAt.sub h.search 111 3 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kPN.res, E.eval]; exact pcT (by sr_c) rfl rfl

theorem tPE {T : Tab} {d : Nat} (hc : WalkAt image b T d) (s : MachineState) (hpc : s.pc = ad b 114) :
    ∃ t, Stp image b 2 346 [.x10] s t ∧
      t.getReg .x10 = 1#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kPE rfl (show CodeAt image (ad b 114) (bS 114 2) by
    rcases hc.path with ⟨h,_⟩ | ⟨h,_⟩ <;> exact CodeAt.sub h.search 114 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kPE.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tS (hc : MainAt image b) (s : MachineState) (hpc : s.pc = ad b 117) :
    ∃ t, Stp image b 1 118 [.x8] s t ∧
      t.getReg .x8 = 1#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kS rfl (hc.cut 117 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kS.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tD (hc : MainAt image b) (s : MachineState) (hpc : s.pc = ad b 118) :
    ∃ t, Stp image b 1 (if (s.getReg .x8).toNat < (s.getReg .x20).toNat then 119 else 122) [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kD rfl (hc.cut 118 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kD.res, E.eval]; exact pcF (by sr_c) rfl rfl

theorem tD2 (hc : MainAt image b) (s : MachineState) (hpc : s.pc = ad b 119) :
    ∃ t, Stp image b 3 118 [.x8, .x9] s t ∧
      t.getReg .x8 = s.getReg .x8 <<< 1 ∧
      t.getReg .x9 = s.getReg .x9 + 64#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kD2 rfl (hc.cut 119 3 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kD2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tM (hc : MainAt image b) (s : MachineState) (hpc : s.pc = ad b 304) :
    ∃ t, Stp image b 3 (if s.getReg .x8 &&& 1#64 = 0#64 then 118 else 307) [.x5, .x8] s t ∧
      t.getReg .x8 = s.getReg .x8 + 1#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kM rfl (hc.cut 304 3 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kM.res, E.eval]; exact pcT (by sr_c) rfl rfl

theorem tM2 (hc : MainAt image b) (s : MachineState) (hpc : s.pc = ad b 307) :
    ∃ t, Stp image b 5 (if (s.getReg .x8 + 18446744073709551615#64) >>> 1 = 1#64 then 312 else 137) [.x5, .x8, .x9] s t ∧
      t.getReg .x8 = (s.getReg .x8 + 18446744073709551615#64) >>> 1 ∧
      t.getReg .x9 = s.getReg .x9 + 18446744073709551552#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kM2 rfl (hc.cut 307 5 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kM2.res, E.eval]; exact pcF (by sr_c) rfl rfl

theorem tQ0 (hc : MainAt image b) (s : MachineState) (hpc : s.pc = ad b 313) (h1 : Ok (s.getReg .x9 + 120#64)) (h2 : Ok (BinOp.sll.eval (s.getReg .x8 <<< 1) (s.getReg .x6) + s.getMem (s.getReg .x9 + 120#64))) :
    ∃ t, Stp image b 7 320 [.x5, .x6, .x27] s t ∧
      t.getReg .x27 = (s.getMem (BinOp.sll.eval (s.getReg .x8 <<< 1) (s.getReg .x6) + s.getMem (s.getReg .x9 + 120#64)) <<< 32) >>> 32 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kQ0 rfl (hc.cut 313 7 (by decide)) s hpc (by simp only [Result.obligs, kQ0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h2, h1⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kQ0.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tQ1 (hc : MainAt image b) (s : MachineState) (hpc : s.pc = ad b 320) :
    ∃ t, Stp image b 2 (if s.getReg .x27 = 0#64 then 346 else 322) [.x10] s t ∧
      t.getReg .x10 = 0#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kQ1 rfl (hc.cut 320 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kQ1.res, E.eval]; exact pcT (by sr_c) rfl rfl

theorem tQ2 (hc : MainAt image b) (s : MachineState) (hpc : s.pc = ad b 322) :
    ∃ t, Stp image b 2 324 [.x10, .x11] s t ∧
      t.getReg .x10 = s.getReg .x27 + 18446744073709551615#64 ∧
      t.getReg .x11 = 0#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kQ2 rfl (hc.cut 322 2 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kQ2.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tQ3 (hc : MainAt image b) (s : MachineState) (hpc : s.pc = ad b 325) (h0 : Ok (s.getReg .x10)) (h1 : Ok (s.getReg .x9 + 88#64)) (h2 : Ok (s.getReg .x9 + 104#64)) (h3 : Ok (s.getReg .x9 + 120#64)) (h4 : Ok ((BinOp.sll.eval 3#64 (s.getMem (s.getReg .x9 + 104#64)) + s.getMem (s.getReg .x9 + 120#64) + (s.getMem (s.getReg .x10) &&& s.getMem (s.getReg .x9 + 88#64)) <<< 3))) :
    ∃ t, Stp image b 14 339 [.x5, .x6, .x11, .x30, .x31] s t ∧
      t.getReg .x5 = (s.getMem (BinOp.sll.eval 3#64 (s.getMem (s.getReg .x9 + 104#64)) + s.getMem (s.getReg .x9 + 120#64) + (s.getMem (s.getReg .x10) &&& s.getMem (s.getReg .x9 + 88#64)) <<< 3) <<< 32) >>> 32 ∧
      t.getReg .x11 = (s.getMem (BinOp.sll.eval 3#64 (s.getMem (s.getReg .x9 + 104#64)) + s.getMem (s.getReg .x9 + 120#64) + (s.getMem (s.getReg .x10) &&& s.getMem (s.getReg .x9 + 88#64)) <<< 3) <<< 32) >>> 32 + 18446744073709551615#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kQ3 rfl (hc.cut 325 14 (by decide)) s hpc (by simp only [Result.obligs, kQ3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h4, h3, h2, h1, h0⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kQ3.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tQ4 (hc : MainAt image b) (s : MachineState) (hpc : s.pc = ad b 339) (h0 : Ok (s.getReg .x19 + 120#64)) (h1 : Ok (s.getReg .x19 + 88#64)) :
    ∃ t, Stp image b 3 342 [.x6] s t ∧
      ∀ a, t.getMem a = if a = s.getReg .x19 + 88#64 then s.getReg .x27 + 18446744073709551615#64 else if a = s.getReg .x19 + 120#64 then s.getReg .x11 else s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kQ4 rfl (hc.cut 339 3 (by decide)) s hpc (by simp only [Result.obligs, kQ4.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h1, h0⟩), ?_, SymState.regsPreserved rfl s _⟩,
    fun a => by simp only [SymState.toState_getMem, kQ4.res, memEval, Addr.eval, E.eval, BitVec.add_zero] <;> rfl⟩
  rw [SymState.toState_pc]; dsimp only [kQ4.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tQ5 (hc : MainAt image b) (s : MachineState) (hpc : s.pc = ad b 342) (h0 : Ok (s.getReg .x10 + 16#64)) :
    ∃ t, Stp image b 3 (if s.getReg .x5 = 0#64 then 320 else 345) [.x27] s t ∧
      t.getReg .x27 = s.getMem (s.getReg .x10 + 16#64) >>> 48 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kQ5 rfl (hc.cut 342 3 (by decide)) s hpc (by simp only [Result.obligs, kQ5.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact h0), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kQ5.res, E.eval]; exact pcT (by sr_c) rfl rfl

theorem tQ6 (hc : MainAt image b) (s : MachineState) (hpc : s.pc = ad b 345) :
    ∃ t, Stp image b 1 82 [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kQ6 rfl (hc.cut 345 1 (by decide)) s hpc (by trivial), ?_, SymState.regsPreserved rfl s _⟩,
    SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kQ6.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

theorem tX (hc : CodeAt image (ad b 346) (bS 346 14)) (s : MachineState) (hpc : s.pc = ad b 346) (h0 : Ok (s.getReg .x2)) (h1 : Ok (s.getReg .x2 + 8#64)) (h2 : Ok (s.getReg .x2 + 16#64)) (h3 : Ok (s.getReg .x2 + 24#64)) (h4 : Ok (s.getReg .x2 + 32#64)) (h5 : Ok (s.getReg .x2 + 40#64)) (h6 : Ok (s.getReg .x2 + 48#64)) (h7 : Ok (s.getReg .x2 + 56#64)) (h8 : Ok (s.getReg .x2 + 64#64)) (h9 : Ok (s.getReg .x2 + 72#64)) (h10 : Ok (s.getReg .x2 + 80#64)) (h11 : Ok (s.getReg .x2 + 88#64)) (h12 : Ok (s.getReg .x2 + 96#64)) :
    ∃ t, Stp image b 14 360 [.x2, .x1, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] s t ∧
      t.getReg .x1 = s.getMem (s.getReg .x2) ∧
      t.getReg .x8 = s.getMem (s.getReg .x2 + 8#64) ∧
      t.getReg .x9 = s.getMem (s.getReg .x2 + 16#64) ∧
      t.getReg .x18 = s.getMem (s.getReg .x2 + 24#64) ∧
      t.getReg .x19 = s.getMem (s.getReg .x2 + 32#64) ∧
      t.getReg .x20 = s.getMem (s.getReg .x2 + 40#64) ∧
      t.getReg .x21 = s.getMem (s.getReg .x2 + 48#64) ∧
      t.getReg .x22 = s.getMem (s.getReg .x2 + 56#64) ∧
      t.getReg .x23 = s.getMem (s.getReg .x2 + 64#64) ∧
      t.getReg .x24 = s.getMem (s.getReg .x2 + 72#64) ∧
      t.getReg .x25 = s.getMem (s.getReg .x2 + 80#64) ∧
      t.getReg .x26 = s.getMem (s.getReg .x2 + 88#64) ∧
      t.getReg .x27 = s.getMem (s.getReg .x2 + 96#64) ∧
      t.getReg .x2 = s.getReg .x2 + 144#64 ∧
      ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kX rfl hc s hpc (by simp only [Result.obligs, kX.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact ⟨h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1, h0⟩), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), (rfl), (rfl), (rfl), (rfl), (rfl), (rfl), (rfl), (rfl), (rfl), (rfl), (rfl), (rfl), SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]; dsimp only [kX.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

end ShrincsGolfCandidate.S2769.Machine.Sr.Top

end E1SrTopBlk

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf OracleComp OracleSpec ShrincsGolfCandidate.S2795.Machine.Base

open ShrincsGolf.Riscv RiscvZkvm.Rv64

namespace Z

def AtJ (T : Tab) (s : MachineState) (i n : Nat) : Prop := ∃ n', AtS T s i n' ∧ (i ≠ 1 → n' = n)

structure HalfOK (T : Tab) (β n : Nat) (tl tr : Tr) (i rd : Nat) (es : List PEnt) (h : HalfP) (s : MachineState) : Prop where
  lazy : LazyAt T s (.join β n tl tr) i rd (.join es h.l h.r h.s h.q)
  ll : h.l.es.length = (h.s + 1) / 2
  lr : h.r.es.length = h.s / 2
  el : Even tl h.l
  er : Even tr h.r

def most : Tr → Nat
  | .tip r => r
  | .join _ n l r => n + most l + most r

end Z

namespace Top

def cc (T : Tab) (i : Nat) : Nat := if i < T.tip0 then T.cap i else T.R
def srtC (m : Nat) : Nat := Nat.clog 2 m * (16 * m + 21) + 36 * m + 17
def twC (T : Tab) : Nat → Nat → Nat
  | 0, _ => 0
  | N + 1, i => srtC (cc T i) + 11 + twC T N (i + 1)

theorem path_triv {α : Type} (oa : OracleComp HashSpec α) : PathInv (fun _ => True) oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact trivial
  | query_bind q k ih => exact fun v => ih v

end Top


variable {image : Image} {b : Word} {T : Tab} {c : Ctx}

theorem Own.rangeZ (hT : TabOK T) {j a : Nat} (hj : j < 2 * T.tip0) (h : Own T j a) : 0x110000 ≤ a ∧ a < srTabHi := by
  have h0 := hT.tip0.2
  rcases h with h | ⟨h, h1 | h1 | h1⟩
  · unfold Tab.sa at h; omega
  · have := hT.eb j h; omega
  · have := hT.lb j h; omega
  · have := hT.ub j h; omega

theorem own_scrZ (hT : TabOK T) {j a : Nat} (hj : j < 2 * T.tip0) (h : Own T j a) : ¬ Scr T a ∧ a < MEMORY_BYTES := by
  have := Own.rangeZ hT hj h
  have := hT.F
  unfold Scr MEMORY_BYTES; omega

theorem NodeL.frameZ {s t : MachineState} {i rd : Nat} {es : List PEnt} (hi : T.Nd i) (hm : ∀ a, Own T i a → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a))
    (h : NodeL T s i rd es) : NodeL T t i rd es := by
  have hr := h.room
  have he : ∀ j < es.length, ∀ z < 24, t.getMem (BitVec.ofNat 64 (T.eb i + 24 * j + z)) = s.getMem (BitVec.ofNat 64 (T.eb i + 24 * j + z)) := fun j hj z hz =>
    hm _ (Or.inr ⟨hi, Or.inl ⟨by omega, by omega⟩⟩)
  have hl : ∀ j < es.length, lw t (T.eb i) j = lw s (T.eb i) j := fun j hj => by unfold lw; rw [he j hj 16 (by omega)]
  have hf : ∀ f, ∀ j < es.length, fld f t (T.eb i) j = fld f s (T.eb i) j := fun f j hj => by unfold fld; rw [hl j hj]
  refine ⟨(hm _ (Or.inl ⟨le_rfl, by omega⟩)).trans h.cnt, hr, h.le, fun j hj => ?_, fun j hj h' => (hf _ j hj).trans (h.nx j hj h'), fun j hj => ?_, fun x hx => ?_⟩
  · obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := h.ents j hj
    exact ⟨⟨(he j hj 0 (by omega)).trans h1, (he j hj 8 (by omega)).trans h2, h3⟩, by rw [hl j hj]; exact h4, h5⟩
  · rw [hf _ j hj]; exact h.us j hj
  · obtain ⟨h1, h2⟩ := h.bk x hx
    refine ⟨(hm _ (Or.inr ⟨hi, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩)).trans h1, ?_⟩
    have key : ∀ l : List Nat, (∀ j ∈ l, j < es.length) → Chain 32 s (T.eb i) l → Chain 32 t (T.eb i) l := by
      intro l; induction l with
      | nil => exact fun _ _ => trivial
      | cons j l ih => exact fun hl ⟨a, b⟩ => ⟨(hf _ j (hl j List.mem_cons_self)).trans a, ih (fun k hk => hl k (List.mem_cons_of_mem _ hk)) b⟩
    refine key _ (fun j hj => ?_) h2
    have := List.mem_range.mp (List.mem_of_mem_filter hj)
    exact lt_of_lt_of_le this h.le

theorem Chain.frameZ {s t : MachineState} {f eb n : Nat} (hm : ∀ j < n, t.getMem (BitVec.ofNat 64 (eb + 24 * j + 16)) = s.getMem (BitVec.ofNat 64 (eb + 24 * j + 16))) :
    ∀ l : List Nat, (∀ j ∈ l, j < n) → Chain f s eb l → Chain f t eb l
  | [], _, _ => trivial
  | j :: l, hl, ⟨a, b⟩ => ⟨by rw [← a]; unfold fld lw; rw [hm j (hl j List.mem_cons_self)], Chain.frameZ hm l (fun k hk => hl k (List.mem_cons_of_mem _ hk)) b⟩

theorem WaitAt.frameZ {s t : MachineState} {i st : Nat} {q : List (Nat × Nat)} {nl nr : Nat} (h : WaitAt T s i st q) (hq : ∀ p ∈ q, p.1 < nl ∧ p.2 < nr)
    (h1 : ∀ a, Tab.sa i + 8 ≤ a → a < Tab.sa i + 32 → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a))
    (h2 : ∀ j < nl, t.getMem (BitVec.ofNat 64 (T.eb (2 * i) + 24 * j + 16)) = s.getMem (BitVec.ofNat 64 (T.eb (2 * i) + 24 * j + 16)))
    (h3 : ∀ j < nr, t.getMem (BitVec.ofNat 64 (T.eb (2 * i + 1) + 24 * j + 16)) = s.getMem (BitVec.ofNat 64 (T.eb (2 * i + 1) + 24 * j + 16))) : WaitAt T t i st q := by
  obtain ⟨e, ps, rfl, a, b, d⟩ := h
  refine ⟨e, ps, rfl, (h1 _ (by omega) (by omega)).trans a, (h1 _ (by omega) (by omega)).trans b, ?_⟩
  rcases Nat.mod_two_eq_zero_or_one st with h0 | h0
  · rw [h0] at d ⊢
    exact Chain.frameZ h2 ps (fun j hj => by simpa [h0] using (hq _ (List.mem_map.mpr ⟨j, hj, rfl⟩)).1) d
  · rw [h0] at d ⊢
    exact Chain.frameZ h3 ps (fun j hj => by simpa [h0] using (hq _ (List.mem_map.mpr ⟨j, hj, rfl⟩)).2) d

theorem Sub.reflZ (i : Nat) : Sub i i := ⟨0, by simp⟩
theorem Sub.upZ {i j e : Nat} (he : e < 2) (h : Sub (2 * i + e) j) : Sub i j := by
  obtain ⟨k, h⟩ := h
  exact ⟨k + 1, by rw [pow_succ, ← Nat.div_div_eq_div_mul, h]; omega⟩
theorem Sub.geZ {i j : Nat} (h : Sub i j) : i ≤ j := by obtain ⟨k, rfl⟩ := h; exact Nat.div_le_self _ _
theorem Sub.neZ {i j : Nat} (hi : 1 ≤ i) (h : Sub (2 * i) j) (h' : Sub (2 * i + 1) j) : False := by
  obtain ⟨k, h⟩ := h
  obtain ⟨m, h'⟩ := h'
  rcases lt_trichotomy k m with hk | rfl | hk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hk
    rw [show k + d + 1 = k + (d + 1) by omega, pow_add, ← Nat.div_div_eq_div_mul, h] at h'
    have := Nat.div_le_self (2 * i) (2 ^ (d + 1)); omega
  · omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hk
    rw [show m + d + 1 = m + (d + 1) by omega, pow_add, ← Nat.div_div_eq_div_mul, h', pow_succ'] at h
    have : (2 * i + 1) / (2 * 2 ^ d) ≤ (2 * i + 1) / 2 := Nat.div_le_div_left (by have := Nat.one_le_two_pow (n := d); omega) (by decide)
    omega

theorem LazyAt.nodeZ {s : MachineState} {t : Tr} {i rd : Nat} {st : PSt} (h : LazyAt T s t i rd st) (hi : i ≠ 1) : NodeL T s i rd st.es := by
  cases t <;> cases st <;> first | exact h.elim | exact h.1 | exact h.1 hi

theorem Fits.ltZ {t : Tr} {i k x : Nat} (h : Fits T c t i k x) : i < 2 * T.tip0 := by
  cases t with
  | tip r => exact h.2.1
  | join b n l r => have := h.2.1; omega

namespace TopE

def Sits (T : Tab) : Tr → Nat → Prop
  | .tip r, i => T.tip0 ≤ i ∧ i < 2 * T.tip0 ∧ r = T.R
  | .join b n l r, i => 1 ≤ i ∧ i < T.tip0 ∧ (i ≠ 1 → n = T.cap i) ∧
      T.bt (2 * i) = b ∧ l.cap = r.cap ∧ Sits T l (2 * i) ∧ Sits T r (2 * i + 1)

end TopE

theorem Fits.sits : ∀ {t : Tr} {i k x : Nat}, Fits T c t i k x → TopE.Sits T t i
  | .tip _, _, _, _, f => ⟨f.1,f.2.1,f.2.2.1⟩
  | .join .., _, _, _, f => by
    obtain ⟨a,b,c,d,e,l,r⟩ := f
    exact ⟨a,b,fun h => (c h).1,d,e,Fits.sits l,Fits.sits r⟩

theorem LazyAt.frameLayout (hT : TabOK T) {s u : MachineState} : ∀ {t : Tr} {i rd : Nat} {st : PSt}, TopE.Sits T t i → 1 ≤ i →
    (∀ j, Sub i j → j < 2 * T.tip0 → ∀ a, Own T j a → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)) → LazyAt T s t i rd st → LazyAt T u t i rd st
  | .tip r, i, rd, .tip es, hF, hi, hm, ⟨h1, h2, h3⟩ => by
      have := hT.tip0.1
      have := hF.1
      exact ⟨h1.frameZ ⟨by omega, hF.2.1⟩ (hm i (Sub.reflZ i) hF.2.1), h2, h3⟩
  | .join b n tl tr, i, rd, .join es l r st q, hF, hi, hm, ⟨h1, h2, h3, h4, h5, h6, h7⟩ => by
      obtain ⟨_, f2, _, _, _, f6, f7⟩ := hF
      have g := hm i (Sub.reflZ i) (by omega)
      have n6 := h6.nodeZ (by omega)
      have n7 := h7.nodeZ (by omega)
      refine ⟨fun h => (h1 h).frameZ ⟨by omega, by omega⟩ g, (g _ (Or.inl ⟨by omega, by omega⟩)).trans h2, h3.frameZ h5 (fun a h h' => g a (Or.inl ⟨by omega, by omega⟩)) ?_ ?_, h4, h5, ?_, ?_⟩
      · exact fun j hj => hm (2 * i) (Sub.upZ (e := 0) (by omega) (Sub.reflZ _)) (by omega) _ (Or.inr ⟨⟨by omega, (by omega)⟩, Or.inl ⟨by omega, by have := n6.room; omega⟩⟩)
      · exact fun j hj => hm (2 * i + 1) (Sub.upZ (e := 1) (by omega) (Sub.reflZ _)) (by omega) _ (Or.inr ⟨⟨by omega, (by omega)⟩, Or.inl ⟨by omega, by have := n7.room; omega⟩⟩)
      · exact LazyAt.frameLayout hT f6 (by omega) (fun j hj => hm j (Sub.upZ (e := 0) (by omega) hj)) h6
      · exact LazyAt.frameLayout hT f7 (by omega) (fun j hj => hm j (Sub.upZ (e := 1) (by omega) hj)) h7
  | .tip _, _, _, .join .., _, _, _, h => h.elim
  | .join .., _, _, .tip _, _, _, _, h => h.elim

theorem LazyAt.frameZ (hT : TabOK T) {s u : MachineState} : ∀ {t : Tr} {i rd k x : Nat} {st : PSt}, Fits T c t i k x → 1 ≤ i →
    (∀ j, Sub i j → j < 2 * T.tip0 → ∀ a, Own T j a → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)) → LazyAt T s t i rd st → LazyAt T u t i rd st
  := fun f => LazyAt.frameLayout hT f.sits

end ShrincsGolfCandidate.S2769.Machine.Sr

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Packed

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv

def BatchBuckets (s : MachineState) (b m eb : Nat) (r : PSt) (R : List Nat) : Prop :=
  ∀ z < m, Queue s (slot b z 1) eb (inResidue m r.es R z)

def batchLookupCode := indexCode ++ headCode

theorem batch_lookup_run {image : Image} {pc : Word} (hc : CodeAt image pc batchLookupCode)
    (s : MachineState) (hp : s.pc = pc) {a m b eb : Nat}
    (hm : 0 < m) (hu : m ≤ 2 ^ 20) (ba : b % 8 = 0) (be : b + 8 * m ≤ MEMORY_BYTES)
    (row : RowAt s a m b) (base : s.getReg .x9 = BitVec.ofNat 64 a)
    (side : s.getReg .x17 = 0) (l r : PSt) (x : Nat) (L R : List Nat)
    (buckets : BatchBuckets s b m eb r R)
    (hv : InMerkle (l.at' x) ∨ m = 1) (lo : s.getReg .x13 = nodeLo0 (l.at' x))
    (hi : s.getReg .x14 = nodeLo1 (l.at' x)) :
    let ys := inResidue m r.es R ((l.at' x).toNat % m)
    ∃ t, Steps image s 15 27 t ∧ t.pc = pc + 60 ∧
      (t.getReg .x7).toNat = hd1 ys ∧ Chain 32 t eb ys ∧
      pairsP m l r (x :: L) R = ys.map (fun y => (x,y)) ++ pairsP m l r L R ∧
      RegsPreserved [.x6,.x7,.x13,.x14,.x28] s t ∧ (∀ p, t.getMem p = s.getMem p) := by
  let z := (l.at' x).toNat % m
  have hz : z < m := Nat.mod_lt _ hm
  have ci : CodeAt image pc indexCode := by
    have h := CodeAt.sub hc 0 14 (by decide)
    rwa [show pc + BitVec.ofNat 64 (4 * 0) = pc from BitVec.add_zero pc] at h
  have ch : CodeAt image (pc + 56) headCode := CodeAt.sub hc 14 1 (by decide)
  obtain ⟨u, run, pu, addr, _, ru, mu⟩ :=
    index_run ci s hp a m b 0 hm hu (by decide) row base side (l.at' x) hv lo hi
  have align : slot b z 1 % 2 = 0 := by unfold slot; omega
  have bound : slot b z 1 + 2 ≤ MEMORY_BYTES := by unfold slot; omega
  obtain ⟨t, read, pt, hd, rt, mt⟩ := head_run ch u pu _ addr align bound
  have mem (p : Word) : t.getMem p = s.getMem p := (mt p).trans (mu p)
  have q := buckets z hz
  refine ⟨t, run.trans read, by rw [pt, BitVec.add_assoc]; rfl, ?_, ?_,
    pairsP_cons_mod _ _ _ _ _ _, ru.trans rt (by decide) (by decide), mem⟩
  · rw [hd, MachineState.getHalfword, mu]
    exact q.1
  · exact Chain.congr (fun _ _ => by unfold fld lw; rw [mem]) q.2.2

theorem batch_head_step (m : Nat) (l r : PSt) (x : Nat) (L R : List Nat) :
    let ys := inResidue m r.es R ((l.at' x).toNat % m)
    (pairsP m l r (x :: L) R).head? =
      if hd1 ys = 0 then (pairsP m l r L R).head? else some (x, hd1 ys - 1) := by
  rw [pairsP_cons_mod]
  generalize inResidue m r.es R ((l.at' x).toNat % m) = ys
  cases ys <;> simp [hd1]

set_option maxRecDepth 8000

private def rootGateCode : List (BitVec 32) := [0x06060463#32]
private def rootLoadCode : List (BitVec 32) := [
  0xfff60793#32, 0x00179813#32, 0x00f80833#32, 0x00381813#32,
  0x010507b3#32, 0x0007b683#32, 0x0087b703#32]
private def rootChooseCode : List (BitVec 32) := [0x00039863#32]
private def rootNextCode : List (BitVec 32) := [0x0147e603#32, 0xf9dff06f#32]

def batchRootCode := rootGateCode ++ rootLoadCode ++ batchLookupCode ++ rootChooseCode ++ rootNextCode

shrincs_block rootGateBlock := symRun {} rootGateCode 0x1000#64 1
shrincs_block rootLoadBlock := symRun {} rootLoadCode 0x1000#64 7
shrincs_block rootChooseBlock := symRun {} rootChooseCode 0x1000#64 1
shrincs_block rootNextBlock := symRun {} rootNextCode 0x1000#64 2

variable {image : Image} {pc : Word}

private theorem root_gate (hc : CodeAt image pc rootGateCode) (s : MachineState) (hp : s.pc = pc) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = (if s.getReg .x12 = 0 then pc + 104 else pc + 4) ∧
      RegsPreserved [] s t ∧ (∀ p, t.getMem p = s.getMem p) := by
  refine ⟨_, symRun_reloc rootGateBlock rfl hc s hp trivial, ?_,
    SymState.regsPreserved rfl s _, fun _ => rfl⟩
  rw [SymState.toState_pc]
  change (if s.getReg .x12 == 0#64 then 4200#64 else 4100#64) + (pc - 4096#64) = _
  by_cases h : s.getReg .x12 = 0#64
  · simpa [h] using bv_reloc_pc0 pc 104
  · simpa [h] using bv_reloc_pc0 pc 4

private theorem left_entry_address (s : MachineState)
    {eb x : Nat} (hb : eb + 24 * (x+1) ≤ MEMORY_BYTES)
    (base : s.getReg .x10 = BitVec.ofNat 64 eb) (idx : s.getReg .x12 = BitVec.ofNat 64 (x+1)) :
    s.getReg .x10 + (((s.getReg .x12 + 18446744073709551615#64) <<< ((1#64).toNat % 64) +
      s.getReg .x12 + 18446744073709551615#64) <<< ((3#64).toNat % 64)) =
      BitVec.ofNat 64 (eb + 24*x) := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have addr : s.getReg .x10 + ((((s.getReg .x12 + (-1 : Word)) <<< 1) +
      (s.getReg .x12 + (-1 : Word))) <<< 3) = BitVec.ofNat 64 (eb + 24*x) := by
    rw [base, idx, ← bv_ofNat_add x 1]
    simp only [BitVec.add_assoc, show BitVec.ofNat 64 1 + (-1 : Word) = 0#64 from rfl, BitVec.add_zero]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  rw [BitVec.add_assoc ((s.getReg .x12 + 18446744073709551615#64) <<< ((1#64).toNat % 64))]
  exact addr

private theorem root_load (hc : CodeAt image pc rootLoadCode) (s : MachineState) (hp : s.pc = pc)
    {eb x : Nat} (ha : eb % 8 = 0) (hb : eb + 24 * (x+1) ≤ MEMORY_BYTES)
    (base : s.getReg .x10 = BitVec.ofNat 64 eb) (idx : s.getReg .x12 = BitVec.ofNat 64 (x+1)) :
    let a := BitVec.ofNat 64 (eb + 24*x)
    ∃ t, Steps image s 7 7 t ∧ t.pc = pc + 28 ∧ t.getReg .x15 = a ∧
      t.getReg .x13 = s.getMem a ∧ t.getReg .x14 = s.getMem (a + 8) ∧
      RegsPreserved [.x13,.x14,.x15,.x16] s t ∧ (∀ p, t.getMem p = s.getMem p) := by
  dsimp only
  have hm : MEMORY_BYTES = 2^24 := rfl
  have addr' := left_entry_address s hb base idx
  have run := symRun_reloc rootLoadBlock rfl hc s hp (by
    simp only [Result.obligs, rootLoadBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
    rw [addr']
    simp only [accessValid, rangeValid, Bool.and_eq_true, decide_eq_true_eq,
      BitVec.toNat_add, BitVec.toNat_ofNat]
    omega)
  let t := rootLoadBlock.res.st.toState s (rootLoadBlock.res.pc.eval s + (pc-4096#64))
  refine ⟨t,run,bv_reloc_pc0 pc 28,?_,?_,?_,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  all_goals
    simp only [t, SymState.toState_getReg, rootLoadBlock.res, RegFile.get, E.eval, BinOp.eval]
    rw [addr'] <;> rfl

def batchLeftLoadCode := rootLoadCode

theorem batch_left_load_run (hc : CodeAt image pc batchLeftLoadCode) (s : MachineState)
    (hp : s.pc = pc) {eb x : Nat} (l : PSt)
    (align : eb%8 = 0) (bound : eb+24*l.es.length ≤ MEMORY_BYTES) (valid : x < l.es.length)
    (base : s.getReg .x10 = BitVec.ofNat 64 eb) (idx : s.getReg .x12 = BitVec.ofNat 64 (x+1))
    (ents : EntsAt s eb l.es) :
    ∃ t, Steps image s 7 7 t ∧ t.pc = pc+28 ∧
      t.getReg .x13 = nodeLo0 (l.at' x) ∧ t.getReg .x14 = nodeLo1 (l.at' x) ∧
      RegsPreserved [.x13,.x14,.x15,.x16] s t ∧ (∀ p, t.getMem p = s.getMem p) := by
  obtain ⟨t,run,pt,_,lo,hi,g,mem⟩ := root_load hc s hp align (by omega) base idx
  have e := (ents x valid).1
  refine ⟨t,run,pt,lo.trans e.1,?_,g,mem⟩
  rw [hi]
  change s.getMem (BitVec.ofNat 64 (eb+24*x) + 8#64) = _
  rw [bv_ofNat_add (eb+24*x) 8]
  exact e.2.1

private def leftSelectCode : List (BitVec 32) := [0x00078213#32]
shrincs_block leftSelectBlock := symRun {} leftSelectCode 0x1000#64 1

def batchLeftPrepareCode := batchLeftLoadCode ++ leftSelectCode

theorem batch_left_prepare_run (hc : CodeAt image pc batchLeftPrepareCode) (s : MachineState)
    (hp : s.pc = pc) {eb x : Nat} (l : PSt)
    (align : eb%8 = 0) (bound : eb+24*l.es.length ≤ MEMORY_BYTES) (valid : x < l.es.length)
    (base : s.getReg .x10 = BitVec.ofNat 64 eb) (idx : s.getReg .x12 = BitVec.ofNat 64 (x+1))
    (ents : EntsAt s eb l.es) :
    ∃ t, Steps image s 8 8 t ∧ t.pc = pc+32 ∧ t.getReg .x4 = BitVec.ofNat 64 (eb+24*x) ∧
      t.getReg .x13 = nodeLo0 (l.at' x) ∧ t.getReg .x14 = nodeLo1 (l.at' x) ∧
      RegsPreserved [.x4,.x13,.x14,.x15,.x16] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  have first : CodeAt image pc rootLoadCode := by
    have h := CodeAt.sub hc 0 7 (by decide)
    rwa [show pc+BitVec.ofNat 64 (4*0) = pc from BitVec.add_zero pc] at h
  obtain ⟨u,run,pu,addr,lo,hi,regs,mem⟩ := root_load first s hp align (by omega) base idx
  have next : CodeAt image (pc+28) leftSelectCode := CodeAt.sub hc 7 1 (by decide)
  have last := symRun_reloc leftSelectBlock rfl next u pu trivial
  let t := leftSelectBlock.res.st.toState u (leftSelectBlock.res.pc.eval u + ((pc+28)-4096#64))
  have pt : t.pc = pc+32 := (bv_reloc_pc0 (pc+28) 4).trans (BitVec.add_assoc ..)
  have gt : RegsPreserved [.x4] u t := SymState.regsPreserved rfl u _
  have x4 : t.getReg .x4 = u.getReg .x15 := rfl
  have value := (ents x valid).1
  refine ⟨t,run.trans last,pt,x4.trans addr,(gt _ (by decide)).trans (lo.trans value.1),?_,
    regs.trans gt (by decide) (by decide),mem⟩
  rw [gt _ (by decide),hi]
  change s.getMem (BitVec.ofNat 64 (eb+24*x) + 8#64) = _
  rw [bv_ofNat_add (eb+24*x) 8]
  exact value.2.1

def batchLeftAdvanceCode := rootLoadCode.take 5 ++ [0x0147d603#32]

shrincs_block leftAdvanceBlock := symRun {} batchLeftAdvanceCode 0x1000#64 6

theorem batch_left_advance_run (hc : CodeAt image pc batchLeftAdvanceCode) (s : MachineState)
    (hp : s.pc = pc) {eb x : Nat} (L : List Nat)
    (align : eb%8 = 0) (bound : eb+24*(x+1) ≤ MEMORY_BYTES)
    (base : s.getReg .x10 = BitVec.ofNat 64 eb) (idx : s.getReg .x12 = BitVec.ofNat 64 (x+1))
    (chain : Chain 32 s eb (x::L)) :
    ∃ t, Steps image s 6 6 t ∧ t.pc = pc+24 ∧ t.getReg .x12 = BitVec.ofNat 64 (hd1 L) ∧
      Chain 32 t eb L ∧ RegsPreserved [.x12,.x15,.x16] s t ∧ (∀ p, t.getMem p = s.getMem p) := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have addr := left_entry_address s bound base idx
  have run := symRun_reloc leftAdvanceBlock rfl hc s hp (by
    simp only [Result.obligs,leftAdvanceBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval]
    rw [addr]
    simp only [accessValid,rangeValid,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  refine ⟨_,run,bv_reloc_pc0 pc 24,?_,?_,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  · rw [← chain.1]
    simp only [SymState.toState_getReg,leftAdvanceBlock.res,RegFile.get,E.eval,BinOp.eval,addr]
    rw [bv_ofNat_add (eb+24*x) 16]
    apply BitVec.eq_of_toNat_eq
    simp [UnOp.eval,LoadKind.fromWord,extractHalfword,fld,lw,Nat.shiftRight_eq_div_pow]
  · exact Chain.congr (s := s) (fun _ _ => rfl) chain.2

private theorem root_choose (hc : CodeAt image pc rootChooseCode) (s : MachineState) (hp : s.pc = pc) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = (if s.getReg .x7 = 0 then pc + 4 else pc + 16) ∧
      RegsPreserved [] s t ∧ (∀ p, t.getMem p = s.getMem p) := by
  refine ⟨_, symRun_reloc rootChooseBlock rfl hc s hp trivial, ?_,
    SymState.regsPreserved rfl s _, fun _ => rfl⟩
  rw [SymState.toState_pc]
  change (if s.getReg .x7 != 0#64 then 4112#64 else 4100#64) + (pc - 4096#64) = _
  by_cases h : s.getReg .x7 = 0#64
  · simpa [h] using bv_reloc_pc0 pc 4
  · simpa [h] using bv_reloc_pc0 pc 16

private theorem root_next (hc : CodeAt image (pc+96) rootNextCode)
    (s : MachineState) (hp : s.pc = pc+96) {eb x : Nat}
    (ha : eb % 8 = 0) (hb : eb + 24 * (x+1) ≤ MEMORY_BYTES)
    (ptr : s.getReg .x15 = BitVec.ofNat 64 (eb+24*x))
    (upper : fld 48 s eb x = 0) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = pc ∧
      t.getReg .x12 = BitVec.ofNat 64 (fld 32 s eb x) ∧
      RegsPreserved [.x12] s t ∧ (∀ p, t.getMem p = s.getMem p) := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  refine ⟨_, symRun_reloc rootNextBlock rfl hc s hp ?_, ?_, ?_,
    SymState.regsPreserved rfl s _, fun _ => rfl⟩
  · simp only [Result.obligs, rootNextBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, ptr,
      accessValid, rangeValid, Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · rw [SymState.toState_pc]
    dsimp only [rootNextBlock.res, E.eval]
    exact bv_reloc_off pc 96 4000 0 rfl |>.trans (BitVec.add_zero pc)
  · simp only [SymState.toState_getReg, rootNextBlock.res, RegFile.get, E.eval, BinOp.eval, ptr]
    rw [bv_ofNat_add (eb+24*x) 16]
    simp only [UnOp.eval, LoadKind.fromWord]
    apply BitVec.eq_of_toNat_eq
    simp [extractWord32, fld, lw, Nat.shiftRight_eq_div_pow, BitVec.zeroExtend,
      BitVec.truncate] at upper ⊢
    have bound := (s.getMem (BitVec.ofNat 64 (eb+24*x+16))).isLt
    omega

theorem batch_root_run (hc : CodeAt image pc batchRootCode) {a m b eb other : Nat}
    (hm : 0 < m) (hu : m ≤ 2 ^ 20) (ba : b % 8 = 0) (be : b + 8*m ≤ MEMORY_BYTES)
    (ea : eb % 8 = 0) (l r : PSt) (L R : List Nat) (s : MachineState) (hp : s.pc = pc)
    (row : RowAt s a m b) (base : s.getReg .x9 = BitVec.ofNat 64 a)
    (left : s.getReg .x10 = BitVec.ofNat 64 eb) (side : s.getReg .x17 = 0)
    (idx : s.getReg .x12 = BitVec.ofNat 64 (hd1 L))
    (bound : eb + 24*l.es.length ≤ MEMORY_BYTES)
    (ents : EntsAt s eb l.es) (links : Chain 32 s eb L)
    (valid : ∀ x ∈ L, x < l.es.length ∧ (InMerkle (l.at' x) ∨ m = 1) ∧ fld 48 s eb x = 0)
    (buckets : BatchBuckets s b m other r R) :
    ∃ t n c, Steps image s n c t ∧ c ≤ 38*L.length+1 ∧
      RegsPreserved [.x6,.x7,.x12,.x13,.x14,.x15,.x16,.x28] s t ∧ (∀ p, t.getMem p = s.getMem p) ∧
      match (pairsP m l r L R).head? with
      | none => t.pc = pc + 104
      | some p => t.pc = pc + 108 ∧ t.getReg .x12 = BitVec.ofNat 64 (p.1+1) ∧
          (t.getReg .x7).toNat = p.2+1 := by
  have cg : CodeAt image pc rootGateCode := by
    have h := CodeAt.sub hc 0 1 (by decide)
    rwa [show pc + BitVec.ofNat 64 (4 * 0) = pc from BitVec.add_zero pc] at h
  have cl : CodeAt image (pc+4) rootLoadCode := CodeAt.sub hc 1 7 (by decide)
  have cm : CodeAt image (pc+32) batchLookupCode := CodeAt.sub hc 8 15 (by decide)
  have cc : CodeAt image (pc+92) rootChooseCode := CodeAt.sub hc 23 1 (by decide)
  have cn : CodeAt image (pc+96) rootNextCode := CodeAt.sub hc 24 2 (by decide)
  have eq_at {s t : MachineState} (h : ∀ p, t.getMem p = s.getMem p) (e j f : Nat) :
      fld f t e j = fld f s e j := by unfold fld lw; rw [h]
  have row_same {s t : MachineState} (mem : ∀ p, t.getMem p = s.getMem p)
      (row : RowAt s a m b) : RowAt t a m b := by
    refine ⟨row.align,row.bound,?_,?_,?_⟩ <;> rw [mem]
    · exact row.modulus
    · exact row.buckets
    · exact row.radix
  have buckets_same {s t : MachineState} (mem : ∀ p, t.getMem p = s.getMem p)
      (buckets : BatchBuckets s b m other r R) : BatchBuckets t b m other r R := by
    intro j hj
    obtain ⟨first,last,chain⟩ := buckets j hj
    exact ⟨by simpa only [MachineState.getHalfword, mem] using first,
      by simpa only [MachineState.getHalfword, mem] using last,
      Chain.congr (fun k _ => eq_at mem other k 32) chain⟩
  induction L generalizing s with
  | nil =>
    obtain ⟨t,run,pt,g,mem⟩ := root_gate cg s hp
    refine ⟨t,1,1,run,by simp,g.mono (by decide),mem,?_⟩
    simpa [pairsP, idx, hd1] using pt
  | cons x L ih =>
    have hx := valid x (by simp)
    have hxmax : x+1 < 2^64 := by have h : MEMORY_BYTES = 2^24 := rfl; omega
    obtain ⟨u,gate,pu,gu,mu⟩ := root_gate cg s hp
    have idx' : s.getReg .x12 = BitVec.ofNat 64 (x+1) := idx
    rw [if_neg (by rw [idx', ← BitVec.toNat_inj, bv_ofNat_toNat_of_lt hxmax]; simp)] at pu
    obtain ⟨v,read,pv,ptr,lo,hi,gv,mv⟩ :=
      root_load cl u pu ea (by omega) ((gu _ (by decide)).trans left) ((gu _ (by decide)).trans idx')
    have memv (p : Word) : v.getMem p = s.getMem p := (mv p).trans (mu p)
    have g₁ : RegsPreserved [.x13,.x14,.x15,.x16] s v := gu.trans gv (by decide) (by decide)
    have e := (ents x hx.1).1
    have lob : v.getReg .x13 = nodeLo0 (l.at' x) := lo.trans ((mu _).trans e.1)
    have hib : v.getReg .x14 = nodeLo1 (l.at' x) := by
      rw [hi, mu]
      change s.getMem (BitVec.ofNat 64 (eb+24*x) + 8#64) = _
      rw [bv_ofNat_add (eb+24*x) 8]
      exact e.2.1
    rw [BitVec.add_assoc] at pv
    obtain ⟨w,look,pw,head,_,_,gw,mw⟩ := batch_lookup_run cm v pv hm hu ba be (row_same memv row)
      ((g₁ _ (by decide)).trans base) ((g₁ _ (by decide)).trans side) l r x L R
      (buckets_same memv buckets) hx.2.1 lob hib
    rw [BitVec.add_assoc] at pw
    obtain ⟨t,branch,pt,gt,mt⟩ := root_choose cc w pw
    have g₂ : RegsPreserved [.x6,.x7,.x13,.x14,.x15,.x16,.x28] s w := g₁.trans gw (by decide) (by decide)
    have keep : RegsPreserved [.x6,.x7,.x13,.x14,.x15,.x16,.x28] s t := g₂.trans gt (by decide) (by decide)
    have memt (p : Word) : t.getMem p = s.getMem p := (mt p).trans ((mw p).trans (memv p))
    have run := ((gate.trans read).trans look).trans branch
    rw [batch_head_step]
    by_cases zero : hd1 (inResidue m r.es R ((l.at' x).toNat % m)) = 0
    · have hzero : w.getReg .x7 = 0 := by rw [← BitVec.toNat_inj, head, zero]; rfl
      rw [if_pos zero]
      rw [if_pos hzero, BitVec.add_assoc] at pt
      have ptr' : t.getReg .x15 = BitVec.ofNat 64 (eb+24*x) :=
        (gt _ (by decide)).trans ((gw _ (by decide)).trans ptr)
      obtain ⟨z,next,pz,zidx,gz,mz⟩ := root_next cn t pt ea (by omega) ptr'
        ((eq_at memt eb x 48).trans hx.2.2)
      have memz (p : Word) : z.getMem p = s.getMem p := (mz p).trans (memt p)
      have entZ : EntsAt z eb l.es := by
        intro j hj
        simpa only [EntAt, Val, lw, memz] using ents j hj
      have kz : RegsPreserved [.x6,.x7,.x12,.x13,.x14,.x15,.x16,.x28] s z := keep.trans gz (by decide) (by decide)
      have hidx : z.getReg .x12 = BitVec.ofNat 64 (hd1 L) := by
        rw [zidx, eq_at memt eb x 32, links.1]
      obtain ⟨out,n,c,rest,bill,k,memory,result⟩ := ih z pz (row_same memz row) ((kz _ (by decide)).trans base)
        ((kz _ (by decide)).trans left) ((kz _ (by decide)).trans side) hidx entZ
        (Chain.congr (fun j _ => eq_at memz eb j 32) links.2)
        (fun j hj => by rw [eq_at memz]; exact valid j (List.mem_cons_of_mem _ hj)) (buckets_same memz buckets)
      exact ⟨out,_,_,(run.trans next).trans rest,by simp only [List.length_cons]; omega,
        kz.trans k (by decide) (by decide),fun p => (memory p).trans (memz p),result⟩
    · have hnz : w.getReg .x7 ≠ 0 := by
        intro h; apply zero; rw [← head, h]; rfl
      rw [if_neg zero]
      rw [if_neg hnz, BitVec.add_assoc] at pt
      refine ⟨t,_,_,run,by simp only [List.length_cons]; omega,keep.mono (by decide),memt,pt,(keep _ (by decide)).trans idx',?_⟩
      rw [gt .x7 (by decide), head]
      omega

theorem BatchBuckets.prepend {s t : MachineState} {b m eb : Nat}
    {r : PSt} {R : List Nat} {j : Nat} (old : BatchBuckets s b m eb r R)
    (hm : 0 < m)
    (head : (t.getHalfword (BitVec.ofNat 64 (slot b ((r.at' j).toNat % m) 1))).toNat = j+1)
    (tail : let p := slot b ((r.at' j).toNat % m) 1
      (t.getHalfword (BitVec.ofNat 64 (p+2))).toNat =
        if (s.getHalfword (BitVec.ofNat 64 p)).toNat = 0 then j+1
        else (s.getHalfword (BitVec.ofNat 64 (p+2))).toNat)
    (next : fld 32 t eb j = (s.getHalfword (BitVec.ofNat 64 (slot b ((r.at' j).toNat % m) 1))).toNat)
    (half : ∀ z < m, z ≠ (r.at' j).toNat % m → ∀ d ∈ [0,2],
      t.getHalfword (BitVec.ofNat 64 (slot b z 1+d)) = s.getHalfword (BitVec.ofNat 64 (slot b z 1+d)))
    (link : ∀ k ∈ R, fld 32 t eb k = fld 32 s eb k) :
    BatchBuckets t b m eb r (j :: R) := by
  let z := (r.at' j).toNat % m
  have hz : z < m := Nat.mod_lt _ hm
  have keep (L : List Nat) (h : ∀ k ∈ L, k ∈ R) (hc : Chain 32 s eb L) :=
    Chain.congr (fun k hk => link k (h k hk)) hc
  intro x hx
  have q := old x hx
  simp only [inResidue, List.filter_cons]
  change Queue t (slot b x 1) eb
    (if z == x then j :: inResidue m r.es R x else inResidue m r.es R x)
  split
  · rename_i h
    have e : z = x := beq_iff_eq.mp h
    subst x
    refine ⟨head, ?_, next.trans (old z hz).1, keep _ (fun k hk => List.mem_of_mem_filter hk) q.2.2⟩
    have tail' : (t.getHalfword (BitVec.ofNat 64 (slot b z 1+2))).toNat =
        if (s.getHalfword (BitVec.ofNat 64 (slot b z 1))).toNat = 0 then j+1
        else (s.getHalfword (BitVec.ofNat 64 (slot b z 1+2))).toNat := tail
    rw [q.1,q.2.1] at tail'
    generalize inResidue m r.es R z = L at tail' ⊢
    cases L with
    | nil => exact tail'
    | cons h L =>
      simp only [List.reverse_cons, List.append_assoc]
      cases he : L.reverse <;> simpa [he, hd1] using tail'
  · rename_i h
    have ne : x ≠ z := fun e => h (by simp [e])
    refine ⟨?_,?_,keep _ (fun k hk => List.mem_of_mem_filter hk) q.2.2⟩
    · have h₀ := half x hx ne 0 (by simp)
      rw [Nat.add_zero] at h₀
      exact (congrArg BitVec.toNat h₀).trans q.1
    · simpa only [half x hx ne 2 (by simp)] using q.2.1

private theorem batch_aligned (a d : Nat) (ha : a % 8 = 0)
    (hd : d < 8) (hb : a+8 ≤ MEMORY_BYTES) :
    alignToDword (BitVec.ofNat 64 (a+d)) = BitVec.ofNat 64 a ∧
      byteOffset (BitVec.ofNat 64 (a+d)) = d := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have h₀ := bv_ofNat_toNat_of_lt (show a < 2^64 by omega)
  have h₁ := bv_ofNat_toNat_of_lt (show a+d < 2^64 by omega)
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, h₀, h₁]
    omega
  · rw [byteOffset_eq,h₁]
    omega

private theorem batch_half (s : MachineState) (a d : Nat) (ha : a % 8 = 0)
    (hd : d < 8) (hb : a+8 ≤ MEMORY_BYTES) :
    (s.getHalfword (BitVec.ofNat 64 (a+d))).toNat =
      (s.getMem (BitVec.ofNat 64 a)).toNat / 2^(16*(d/2)) % 65536 := by
  obtain ⟨al,off⟩ := batch_aligned a d ha hd hb
  rw [MachineState.getHalfword, al, off]
  simp [extractHalfword, Nat.shiftRight_eq_div_pow, Nat.mul_comm]

private theorem batch_upper (w : Word) (v : BitVec 32) :
    (replaceWord32 w 1 v).toNat = w.toNat % 2^32 + 2^32 * v.toNat := by
  have h : w &&& 4294967295#64 = BitVec.ofNat 64 (w.toNat % 2^32) := by
    apply BitVec.eq_of_toNat_eq
    rw [show (4294967295#64 : Word) = BitVec.ofNat 64 (2^32-1) by rfl,
      BitVec.toNat_and, bv_ofNat_toNat_of_lt (by decide), Nat.and_two_pow_sub_one_eq_mod,
      bv_ofNat_toNat_of_lt (by omega)]
  change (w &&& 4294967295#64 ||| v.zeroExtend 64 <<< 32).toNat = _
  rw [h, show v.zeroExtend 64 = BitVec.ofNat 64 v.toNat by
    apply BitVec.eq_of_toNat_eq; simp,
    two_halves (Nat.mod_lt _ (by decide)) v.isLt,
    bv_ofNat_toNat_of_lt (by have := v.isLt; omega)]

private def prependLinkCode : List (BitVec 32) :=
  [0x004e6303#32, 0x03031393#32, 0x0303d393#32, 0x0077aa23#32]

private def prependSlotCode : List (BitVec 32) :=
  [0x01035313#32, 0x0013be93#32, 0x40660f33#32, 0x03df0f33#32,
    0x01e30333#32, 0x01031313#32, 0x00c36333#32, 0x006e2223#32]

shrincs_block prependLinkBlock := symRun { noAlias := true } prependLinkCode 0x1000#64 4
shrincs_block prependSlotBlock := symRun {} prependSlotCode 0x1000#64 8

set_option maxHeartbeats 800000 in
private theorem prepend_link (hc : CodeAt image pc prependLinkCode)
    (s : MachineState) (hp : s.pc = pc) (a e : Nat)
    (aa : a%8 = 0) (ea : e%8 = 0) (ab : a+8 ≤ MEMORY_BYTES) (eb : e+8 ≤ MEMORY_BYTES)
    (slotReg : s.getReg .x28 = BitVec.ofNat 64 a)
    (entryReg : s.getReg .x15 = BitVec.ofNat 64 (e-16)) (el : 16 ≤ e) :
    let w := (s.getMem (BitVec.ofNat 64 a)).toNat / 2^32
    ∃ t, Steps image s 4 4 t ∧ t.pc = pc+16 ∧ RegsPreserved [.x6,.x7] s t ∧
      t.getReg .x6 = BitVec.ofNat 64 w ∧ t.getReg .x7 = BitVec.ofNat 64 (w % 65536) ∧
      ∀ p, t.getMem p = if p = BitVec.ofNat 64 e then
        replaceWord32 (s.getMem p) 1 (BitVec.ofNat 32 (w % 65536)) else s.getMem p := by
  dsimp only
  have hm : MEMORY_BYTES = 2^24 := rfl
  have wa : e-16+16 = e := by omega
  set w := (s.getMem (BitVec.ofNat 64 a)).toNat / 2^32
  have hw : w < 2^32 := by have := (s.getMem (BitVec.ofNat 64 a)).isLt; omega
  have v : (extractWord32 (s.getMem (BitVec.ofNat 64 a)) 1).zeroExtend 64 = BitVec.ofNat 64 w := by
    apply BitVec.eq_of_toNat_eq
    simp [extractWord32,Nat.shiftRight_eq_div_pow]
    change w % 2^32 % 2^64 = w % 2^64
    rw [Nat.mod_eq_of_lt hw]
  have h : (BitVec.ofNat 64 w <<< 48) >>> 48 = BitVec.ofNat 64 (w % 65536) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  refine ⟨_,symRun_reloc prependLinkBlock rfl hc s hp ?_,bv_reloc_pc0 pc 16,
    SymState.regsPreserved rfl s _,?_,?_,?_⟩
  · simp only [Result.obligs,prependLinkBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      slotReg,entryReg,accessValid,rangeValid,Bool.and_eq_true,decide_eq_true_eq,
      BitVec.toNat_ofNat, BitVec.toNat_add]
    omega
  · simp only [SymState.toState_getReg,prependLinkBlock.res,RegFile.get,E.eval,
      UnOp.eval,LoadKind.fromWord,slotReg,v]
  · simp only [SymState.toState_getReg,prependLinkBlock.res,RegFile.get,E.eval,BinOp.eval,
      UnOp.eval,LoadKind.fromWord,slotReg,v]
    exact h
  · intro j
    simp only [SymState.toState_getMem,prependLinkBlock.res,memEval,Addr.eval,E.eval,BinOp.eval,
      UnOp.eval,LoadKind.fromWord,StoreKind.merge,slotReg,entryReg,bv_ofNat_add,wa,v]
    have hh : BitVec.ofNat 64 w <<< ((48#64).toNat % 64) >>> ((48#64).toNat % 64) =
        BitVec.ofNat 64 (w%65536) := h
    rw [hh]
    split <;> rename_i eq
    · subst j
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp
    · rfl

set_option maxHeartbeats 800000 in
private theorem prepend_slot (hc : CodeAt image pc prependSlotCode)
    (s : MachineState) (hp : s.pc = pc) (a w j : Nat)
    (aa : a%8 = 0) (ab : a+8 ≤ MEMORY_BYTES) (hw : w < 2^32) (hj : j+1 < 65536)
    (ptr : s.getReg .x28 = BitVec.ofNat 64 a)
    (slotReg : s.getReg .x6 = BitVec.ofNat 64 w) (headReg : s.getReg .x7 = BitVec.ofNat 64 (w % 65536))
    (index : s.getReg .x12 = BitVec.ofNat 64 (j+1)) :
    let z := j+1 + 65536*(if w % 65536 = 0 then j+1 else w/65536)
    ∃ t, Steps image s 8 11 t ∧ t.pc = pc+32 ∧ RegsPreserved [.x6,.x29,.x30] s t ∧
      ∀ p, t.getMem p = if p = BitVec.ofNat 64 a then
        replaceWord32 (s.getMem p) 1 (BitVec.ofNat 32 z) else s.getMem p := by
  dsimp only
  have hm : MEMORY_BYTES = 2^24 := rfl
  let old := BitVec.ofNat 64 (w/65536)
  let new := BitVec.ofNat 64 (j+1)
  have sh : BitVec.ofNat 64 w >>> 16 = old := by
    apply BitVec.eq_of_toNat_eq
    simp [old, Nat.shiftRight_eq_div_pow]
    omega
  have eq : BitVec.ult (BitVec.ofNat 64 (w % 65536)) 1#64 = true ↔ w % 65536 = 0 := by
    simp [BitVec.ult,bv_ofNat_toNat_of_lt (by omega : w % 65536 < 2^64)]
  have select : old + (new - old) * (if BitVec.ult (BitVec.ofNat 64 (w % 65536)) 1#64 then 1 else 0) =
      BitVec.ofNat 64 (if w % 65536 = 0 then j+1 else w/65536) := by
    by_cases h : w % 65536 = 0
    · rw [if_pos (eq.mpr h),if_pos h]
      change old + (new - old) * 1#64 = new
      rw [BitVec.mul_one,BitVec.add_comm,BitVec.sub_add_cancel]
    · rw [if_neg (eq.not.mpr h),if_neg h]
      change old + (new - old) * 0#64 = old
      rw [BitVec.mul_zero,BitVec.add_zero]
  set tail := if w % 65536 = 0 then j+1 else w/65536
  have ht : tail < 65536 := by unfold tail; split <;> omega
  have pack : (BitVec.ofNat 64 tail <<< 16) ||| new = BitVec.ofNat 64 (j+1 + 65536*tail) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, new,
      bv_ofNat_toNat_of_lt (show tail < 2^64 by omega), bv_ofNat_toNat_of_lt (show j+1 < 2^64 by omega),
      bv_ofNat_toNat_of_lt (show j+1+65536*tail < 2^64 by omega)]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mul_comm tail,
      ← Nat.two_pow_add_eq_or_of_lt (show j+1 < 2^16 by omega), Nat.add_comm]
  refine ⟨_,symRun_reloc prependSlotBlock rfl hc s hp ?_,bv_reloc_pc0 pc 32,
    SymState.regsPreserved rfl s _,?_⟩
  · simp only [Result.obligs,prependSlotBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      ptr,accessValid,rangeValid,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_ofNat, BitVec.toNat_add]
    omega
  · intro q
    simp only [SymState.toState_getMem,prependSlotBlock.res,memEval,Addr.eval,E.eval,BinOp.eval,
      StoreKind.merge,BitVec.add_zero,ptr,slotReg,headReg,index]
    have sh' : BitVec.ofNat 64 w >>> ((16#64).toNat % 64) = old := sh
    rw [sh']
    change (if q = BitVec.ofNat 64 a then replaceWord32 (s.getMem (BitVec.ofNat 64 a)) 1
      (((old + (new-old) * (if BitVec.ult (BitVec.ofNat 64 (w%65536)) 1#64 then 1 else 0)) <<< 16 ||| new).truncate 32)
      else s.getMem q) = _
    rw [select,pack]
    split <;> rename_i h
    · subst q
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp
    · rfl

private def bucketBaseCode : List (BitVec 32) := [0x00030e13#32]
shrincs_block bucketBaseBlock := symRun {} bucketBaseCode 0x1000#64 1

def batchPrependCode := rootLoadCode ++ indexCode ++ bucketBaseCode ++ prependLinkCode ++ prependSlotCode

set_option maxHeartbeats 800000 in
theorem batch_prepend_run (hc : CodeAt image pc batchPrependCode)
    (s : MachineState) (hp : s.pc = pc) {a m b eb : Nat}
    (hm : 0 < m) (hu : m ≤ 2^20) (ba : b%8 = 0) (be : b+8*m ≤ MEMORY_BYTES)
    (ea : eb%8 = 0) (r : PSt) (R : List Nat) (j : Nat)
    (room : eb+24*r.es.length ≤ b) (hj : j < r.es.length) (hj' : j+1 < 65536)
    (hr : ∀ k ∈ R, k < r.es.length) (fresh : j ∉ R)
    (row : RowAt s a m b) (base : s.getReg .x9 = BitVec.ofNat 64 a)
    (slab : s.getReg .x10 = BitVec.ofNat 64 eb) (side : s.getReg .x17 = 1)
    (idx : s.getReg .x12 = BitVec.ofNat 64 (j+1))
    (ents : EntsAt s eb r.es) (hv : InMerkle (r.at' j) ∨ m=1)
    (buckets : BatchBuckets s b m eb r R) :
    let z := (r.at' j).toNat % m
    ∃ t, Steps image s 34 49 t ∧ t.pc = pc+136 ∧
      RegsPreserved [.x6,.x7,.x13,.x14,.x15,.x16,.x28,.x29,.x30] s t ∧
      MemEqOutside [(eb+24*j+16,eb+24*(j+1)),(b+8*z,b+8*(z+1))] s t ∧
      Payload s t eb r.es.length ∧ fld 48 t eb j = 0 ∧
      BatchBuckets t b m eb r (j :: R) := by
  let z := (r.at' j).toNat % m
  let e := eb+24*j+16
  let p := b+8*z
  have hb : MEMORY_BYTES = 2^24 := rfl
  have hz : z < m := Nat.mod_lt _ hm
  have pe : e+8 ≤ b := by dsimp [e]; omega
  have pb : p+8 ≤ MEMORY_BYTES := by dsimp [p]; omega
  have pa : p%8 = 0 := by dsimp [p]; omega
  have cl : CodeAt image pc rootLoadCode := by
    have h := CodeAt.sub hc 0 7 (by decide)
    rwa [show pc + BitVec.ofNat 64 (4*0) = pc from BitVec.add_zero pc] at h
  have ci : CodeAt image (pc+28) indexCode := CodeAt.sub hc 7 14 (by decide)
  have cb : CodeAt image (pc+84) bucketBaseCode := CodeAt.sub hc 21 1 (by decide)
  have ce : CodeAt image (pc+88) prependLinkCode := CodeAt.sub hc 22 4 (by decide)
  have cp : CodeAt image (pc+104) prependSlotCode := CodeAt.sub hc 26 8 (by decide)
  obtain ⟨u,ru,pu,ptr,lo,hi,gu,mu⟩ := root_load cl s hp ea (by omega) slab idx
  have ent := (ents j hj).1
  have lo' : u.getReg .x13 = nodeLo0 (r.at' j) := lo.trans ent.1
  have hi' : u.getReg .x14 = nodeLo1 (r.at' j) := by
    rw [hi]
    change s.getMem (BitVec.ofNat 64 (eb+24*j) + 8#64) = _
    rw [bv_ofNat_add (eb+24*j) 8]
    exact ent.2.1
  have rowu : RowAt u a m b := by
    refine ⟨row.align,row.bound,?_,?_,?_⟩ <;> rw [mu]
    · exact row.modulus
    · exact row.buckets
    · exact row.radix
  obtain ⟨v,rv,pv,opposite,_,gv,mv⟩ :=
    index_run ci u pu a m b 1 hm hu (by decide) rowu ((gu _ (by decide)).trans base)
      ((gu _ (by decide)).trans side) (r.at' j) hv lo' hi'
  have pv' : v.pc = pc+84 := by rw [pv,BitVec.add_assoc]; rfl
  let w := bucketBaseBlock.res.st.toState v (bucketBaseBlock.res.pc.eval v + ((pc+84)-4096#64))
  have moveRun : Steps image v 1 1 w := symRun_reloc bucketBaseBlock rfl cb v pv' trivial
  have pw : w.pc = pc+88 := by
    change (4096#64 + 4#64) + ((pc+84)-4096#64) = _
    exact (bv_reloc_pc0 (pc+84) 4).trans (BitVec.add_assoc pc 84 4)
  have gw : RegsPreserved [.x28] v w := SymState.regsPreserved rfl v _
  have g : RegsPreserved [.x6,.x7,.x13,.x14,.x15,.x16,.x28] s w :=
    (gu.trans gv (c := [.x6,.x7,.x13,.x14,.x15,.x16,.x28]) (by decide) (by decide)).trans gw (by decide) (by decide)
  have memw (q : Word) : w.getMem q = s.getMem q := (mv q).trans (mu q)
  have w28 : w.getReg .x28 = BitVec.ofNat 64 p := by
    simp only [w,SymState.toState_getReg,bucketBaseBlock.res,RegFile.get,E.eval,opposite]
    rfl
  have w15 : w.getReg .x15 = BitVec.ofNat 64 (e-16) := by
    rw [gw _ (by decide),gv _ (by decide),ptr]
    simp [e]
  obtain ⟨y,ry,py,gy,y6,y7,my⟩ :=
    prepend_link ce w pw p e pa (by dsimp [e]; omega) pb (by omega) w28 w15 (by unfold e; omega)
  rw [BitVec.add_assoc] at py
  set old := (s.getMem (BitVec.ofNat 64 p)).toNat / 2^32
  have oldlt : old < 2^32 := by have := (s.getMem (BitVec.ofNat 64 p)).isLt; omega
  rw [memw] at y6 y7
  obtain ⟨t,rt,pt,gt,mt⟩ := prepend_slot cp y py p old j pa pb oldlt hj'
    ((gy _ (by decide)).trans w28) y6 y7 ((gy _ (by decide)).trans ((g _ (by decide)).trans idx))
  let tail := if old % 65536 = 0 then j+1 else old/65536
  have tailLt : tail < 65536 := by unfold tail; split <;> omega
  have pNe : BitVec.ofNat 64 p ≠ BitVec.ofNat 64 e := by
    rw [ne_eq,← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]
    unfold p
    omega
  have writes (q : Word) : t.getMem q =
      if q = BitVec.ofNat 64 p then replaceWord32 (s.getMem q) 1 (BitVec.ofNat 32 (j+1+65536*tail))
      else if q = BitVec.ofNat 64 e then replaceWord32 (s.getMem q) 1 (BitVec.ofNat 32 (old%65536))
      else s.getMem q := by
    rw [mt,my,memw]
    by_cases h : q = BitVec.ofNat 64 p
    · subst q
      simp only [if_neg pNe,tail]
    · simp only [if_neg h,memw,old]
  have atP : (t.getMem (BitVec.ofNat 64 p)).toNat =
      (s.getMem (BitVec.ofNat 64 p)).toNat%2^32 + 2^32*(j+1+65536*tail) := by
    rw [writes,if_pos rfl,batch_upper,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j+1+65536*tail < 2^32)]
  have atE : (t.getMem (BitVec.ofNat 64 e)).toNat =
      (s.getMem (BitVec.ofNat 64 e)).toNat%2^32 + 2^32*(old%65536) := by
    rw [writes,if_neg (Ne.symm pNe),if_pos rfl,batch_upper,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : old%65536 < 2^32)]
  have frame : MemEqOutside [(e,e+8),(p,p+8)] s t := by
    intro q hq
    have ne (d : Nat) (hd : d+8 ≤ MEMORY_BYTES) (hf : q.toNat < d ∨ d+8 ≤ q.toNat) :
        q ≠ BitVec.ofNat 64 d := by
      rw [ne_eq,← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega)]
      omega
    rw [writes,if_neg (ne p pb (hq (p,p+8) (by simp))),if_neg (ne e (by omega) (hq (e,e+8) (by simp)))]
  have same (d : Nat) (hde : d+8 ≤ e ∨ e+8 ≤ d) (hdp : d+8 ≤ p ∨ p+8 ≤ d)
      (hd : d < MEMORY_BYTES) : t.getMem (BitVec.ofNat 64 d) = s.getMem (BitVec.ofNat 64 d) := by
    apply frame
    intro rng hrng
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hrng
    rcases hrng with rfl | rfl <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  have headAt (u : MachineState) (d : Nat) (hd : d < 4) :
      (u.getHalfword (BitVec.ofNat 64 (slot b z 1+d))).toNat =
        (u.getMem (BitVec.ofNat 64 p)).toNat / 2^(16*((4+d)/2)) % 65536 := by
    have h : slot b z 1+d = p+(4+d) := by simp [slot,p,Nat.add_assoc]
    rw [h,batch_half _ _ _ pa (by omega) pb]
  have links (k : Nat) (hk : k < r.es.length) (ne : k ≠ j) :
      lw t eb k = lw s eb k := by
    unfold lw
    rw [same _ (by dsimp [e]; omega) (by dsimp [p]; omega) (by omega)]
  have queues : BatchBuckets t b m eb r (j::R) := by
    apply BatchBuckets.prepend buckets hm
    · change (t.getHalfword (BitVec.ofNat 64 (slot b z 1))).toNat = j+1
      rw [← Nat.add_zero (slot b z 1),headAt t 0 (by decide),atP]
      omega
    · change (t.getHalfword (BitVec.ofNat 64 (slot b z 1+2))).toNat =
        if (s.getHalfword (BitVec.ofNat 64 (slot b z 1))).toNat = 0 then j+1
        else (s.getHalfword (BitVec.ofNat 64 (slot b z 1+2))).toNat
      have oldHead : (s.getHalfword (BitVec.ofNat 64 (slot b z 1))).toNat = old%65536 :=
        headAt s 0 (by decide)
      have oldTail : (s.getHalfword (BitVec.ofNat 64 (slot b z 1+2))).toNat = old/65536 := by
        rw [headAt s 2 (by decide)]
        change (s.getMem (BitVec.ofNat 64 p)).toNat / 2^48 % 65536 = old/65536
        omega
      have newTail : (t.getHalfword (BitVec.ofNat 64 (slot b z 1+2))).toNat = tail := by
        rw [headAt t 2 (by decide),atP]
        change ((s.getMem (BitVec.ofNat 64 p)).toNat%2^32 + 2^32*(j+1+65536*tail)) / 2^48 % 65536 = tail
        omega
      rw [oldHead,oldTail,newTail]
    · change fld 32 t eb j = (s.getHalfword (BitVec.ofNat 64 (slot b z 1))).toNat
      rw [← Nat.add_zero (slot b z 1),headAt s 0 (by decide)]
      unfold fld lw
      change (t.getMem (BitVec.ofNat 64 e)).toNat / 2^32 % 2^16 = _
      rw [atE]
      omega
    · intro k hk ne d hd
      have dd : d=0 ∨ d=2 := by simpa using hd
      have coord : slot b k 1+d = b+8*k+(4+d) := by simp [slot,Nat.add_assoc]
      rw [coord,MachineState.getHalfword,MachineState.getHalfword,
        (batch_aligned (b+8*k) (4+d) (by omega) (by omega) (by omega)).1,
        same _ (by omega) (by dsimp [p]; omega) (by omega)]
    · intro k hk
      unfold fld
      rw [links k (hr k hk) (fun h => fresh (h ▸ hk))]
  refine ⟨t,((((ru.trans rv).trans moveRun).trans ry).trans rt),?_,
    (g.trans gy (c := [.x6,.x7,.x13,.x14,.x15,.x16,.x28]) (by decide) (by decide)).trans gt
      (by decide) (by decide),?_,?_,?_,queues⟩
  · rw [pt,BitVec.add_assoc]; rfl
  · change MemEqOutside [(e,e+8),(p,p+8)] s t at frame
    simpa only [e,p,show eb+24*j+16+8 = eb+24*(j+1) by omega,
      show b+8*z+8 = b+8*(z+1) by omega] using frame
  · intro k hk
    refine ⟨same _ (by dsimp [e]; omega) (by dsimp [p]; omega) (by omega),
      same _ (by dsimp [e]; omega) (by dsimp [p]; omega) (by omega),?_,?_⟩
    · by_cases h : k = j
      · subst k
        change (t.getMem (BitVec.ofNat 64 e)).toNat % 2^32 = _
        rw [atE]
        unfold lw
        change _ = (s.getMem (BitVec.ofNat 64 e)).toNat % 2^32
        omega
      · rw [links k hk h]
    · by_cases h : k = j
      · subst k
        intro _
        unfold fld lw
        change (t.getMem (BitVec.ofNat 64 e)).toNat / 2^48 % 2^16 = 0
        rw [atE]
        omega
      · unfold fld; rw [links k hk h]; exact id
  · unfold fld lw
    change (t.getMem (BitVec.ofNat 64 e)).toNat / 2^48 % 2^16 = 0
    rw [atE]
    omega

private def buildGateCode : List (BitVec 32) := [0x09458c63#32]
private def buildLoadCode : List (BitVec 32) := [0x0005d603#32]
private def buildAdvanceCode : List (BitVec 32) := [0x00258593#32, 0xf6dff06f#32]

def batchBuildCode := buildGateCode ++ buildLoadCode ++ batchPrependCode ++ buildAdvanceCode

shrincs_block buildGateBlock := symRun {} buildGateCode 0x1000#64 1
shrincs_block buildAdvanceBlock := symRun {} buildAdvanceCode 0x1000#64 2

private theorem build_gate (hc : CodeAt image pc buildGateCode) (s : MachineState) (hp : s.pc = pc) :
    ∃ t, Steps image s 1 1 t ∧
      t.pc = (if s.getReg .x11 = s.getReg .x20 then pc+152 else pc+4) ∧
      RegsPreserved [] s t ∧ (∀ p, t.getMem p = s.getMem p) := by
  refine ⟨_,symRun_reloc buildGateBlock rfl hc s hp trivial,?_,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩
  rw [SymState.toState_pc]
  change (if s.getReg .x11 == s.getReg .x20 then 4248#64 else 4100#64) + (pc-4096#64) = _
  by_cases h : s.getReg .x11 = s.getReg .x20
  · simpa [h] using bv_reloc_pc0 pc 152
  · simpa [h] using bv_reloc_pc0 pc 4

private theorem build_load (hc : CodeAt image pc buildLoadCode) (s : MachineState) (hp : s.pc = pc)
    (a j : Nat) (al : a%2 = 0) (ab : a+2 ≤ MEMORY_BYTES)
    (ptr : s.getReg .x11 = BitVec.ofNat 64 a)
    (read : (s.getHalfword (BitVec.ofNat 64 a)).toNat = j+1) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = pc+4 ∧ t.getReg .x12 = BitVec.ofNat 64 (j+1) ∧
      RegsPreserved [.x12] s t ∧ (∀ p, t.getMem p = s.getMem p) := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have hfetch : fetch image s = some (.base (.LHU .x12 .x11 0)) := by
    exact (CodeAt.fetch_at hc 0 0x0005d603#32 rfl s (by simpa using hp)).trans rfl
  have hv : accessValid (BitVec.ofNat 64 a) 2 = true := by
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  let value := (s.getHalfword (BitVec.ofNat 64 a)).zeroExtend 64
  let t := (s.setReg .x12 value).setPC (pc+4)
  have st : ordinaryStep s (.base (.LHU .x12 .x11 0)) = some t := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,ptr,hv,t,value,hp,
      show signExtend12 0#12 = 0#64 by rfl]
  refine ⟨t,Steps.step hfetch st (Steps.refl _),rfl,?_,?_,fun _ => rfl⟩
  · change value = _
    apply BitVec.eq_of_toNat_eq
    simp [value,read]
  · intro r hr
    exact MachineState.getReg_setReg_ne s .x12 r _ (fun h => hr (by simp [h]))

private theorem build_advance (hc : CodeAt image (pc+144) buildAdvanceCode)
    (s : MachineState) (hp : s.pc = pc+144) (a : Nat) (ptr : s.getReg .x11 = BitVec.ofNat 64 a) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = pc ∧ t.getReg .x11 = BitVec.ofNat 64 (a+2) ∧
      RegsPreserved [.x11] s t ∧ (∀ p, t.getMem p = s.getMem p) := by
  refine ⟨_,symRun_reloc buildAdvanceBlock rfl hc s hp trivial,?_,?_,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩
  · rw [SymState.toState_pc]
    dsimp only [buildAdvanceBlock.res,E.eval]
    exact bv_reloc_off pc 144 3952 0 rfl |>.trans (BitVec.add_zero pc)
  · change s.getReg .x11 + 2#64 = _
    rw [ptr,bv_ofNat_add a 2]

set_option maxHeartbeats 800000 in
theorem batch_build_run (hc : CodeAt image pc batchBuildCode) {a m b eb : Nat}
    (hm : 0 < m) (hu : m ≤ 2^20) (ba : b%8 = 0) (be : b+8*m ≤ MEMORY_BYTES)
    (ea : eb%8 = 0) (r : PSt) (room : eb+24*r.es.length ≤ b)
    (small : r.es.length < 65536) (rowRoom : a+56 ≤ eb)
    (todo done : List Nat) (distinct : (todo.reverse ++ done).Nodup)
    (valid : ∀ j ∈ todo, j < r.es.length ∧ (InMerkle (r.at' j) ∨ m=1))
    (old : ∀ j ∈ done, j < r.es.length)
    (s : MachineState) (hp : s.pc = pc) (start stop : Nat)
    (al : start%2 = 0) (sz : start+2*todo.length = stop)
    (bound : stop ≤ MEMORY_BYTES) (sep : stop ≤ eb ∨ b+8*m ≤ start)
    (scan : s.getReg .x11 = BitVec.ofNat 64 start) (last : s.getReg .x20 = BitVec.ofNat 64 stop)
    (indices : ∀ j < todo.length,
      (s.getHalfword (BitVec.ofNat 64 (start+2*j))).toNat = todo.getD j 0+1)
    (row : RowAt s a m b) (base : s.getReg .x9 = BitVec.ofNat 64 a)
    (slab : s.getReg .x10 = BitVec.ofNat 64 eb) (side : s.getReg .x17 = 1)
    (ents : EntsAt s eb r.es) (buckets : BatchBuckets s b m eb r done) :
    ∃ t, Steps image s (38*todo.length+1) (53*todo.length+1) t ∧ t.pc = pc+152 ∧
      RegsPreserved [.x6,.x7,.x11,.x12,.x13,.x14,.x15,.x16,.x28,.x29,.x30] s t ∧
      MemEqOutside [(eb,eb+24*r.es.length),(b,b+8*m)] s t ∧ Payload s t eb r.es.length ∧
      t.getReg .x11 = BitVec.ofNat 64 stop ∧ BatchBuckets t b m eb r (todo.reverse ++ done) := by
  have cg : CodeAt image pc buildGateCode := by
    have h := CodeAt.sub hc 0 1 (by decide)
    rwa [show pc + BitVec.ofNat 64 (4*0) = pc from BitVec.add_zero pc] at h
  have cl : CodeAt image (pc+4) buildLoadCode := CodeAt.sub hc 1 1 (by decide)
  have cp : CodeAt image (pc+8) batchPrependCode := CodeAt.sub hc 2 34 (by decide)
  have ca : CodeAt image (pc+144) buildAdvanceCode := CodeAt.sub hc 36 2 (by decide)
  have hmem : MEMORY_BYTES = 2^24 := rfl
  induction todo generalizing s done start with
  | nil =>
    obtain ⟨t,run,pt,g,mem⟩ := build_gate cg s hp
    have eq : start = stop := by simpa using sz
    rw [scan,last,eq,if_pos rfl] at pt
    have keepBuckets : BatchBuckets t b m eb r done := by
      intro k hk
      obtain ⟨h,q,l⟩ := buckets k hk
      exact ⟨by simpa only [MachineState.getHalfword,mem] using h,
        by simpa only [MachineState.getHalfword,mem] using q,
        Chain.congr (fun _ _ => by unfold fld lw; rw [mem]) l⟩
    exact ⟨t,run,pt,g.mono (by decide),fun q _ => mem q,payload_of_mem (fun _ _ _ => mem _),
      (g _ (by decide)).trans (scan.trans (congrArg (BitVec.ofNat 64) eq)),keepBuckets⟩
  | cons j todo ih =>
    have len : start+2*(todo.length+1) = stop := sz
    have h₀ := valid j (by simp)
    have distinct' : (todo.reverse ++ j::done).Nodup := by simpa using distinct
    have fresh : j ∉ done := (List.nodup_cons.mp (List.nodup_append.mp distinct').2.1).1
    obtain ⟨u,gate,pu,gu,mu⟩ := build_gate cg s hp
    rw [if_neg (by rw [scan,last,← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega),
      bv_ofNat_toNat_of_lt (by omega)]; omega)] at pu
    have jIdx : (u.getHalfword (BitVec.ofNat 64 start)).toNat = j+1 := by
      simpa only [MachineState.getHalfword,mu,Nat.mul_zero,Nat.add_zero,List.getD_cons_zero] using indices 0 (by simp)
    obtain ⟨v,read,pv,idx,gv,mv⟩ :=
      build_load cl u pu start j al (by omega) ((gu _ (by decide)).trans scan) jIdx
    have gr : RegsPreserved [.x12] s v := gu.trans gv (by decide) (by decide)
    have mem (q : Word) : v.getMem q = s.getMem q := (mv q).trans (mu q)
    have rowv : RowAt v a m b := by
      refine ⟨row.align,row.bound,?_,?_,?_⟩ <;> rw [mem]
      · exact row.modulus
      · exact row.buckets
      · exact row.radix
    have entv : EntsAt v eb r.es := by
      intro k hk
      simpa only [EntAt,Val,lw,mem] using ents k hk
    have bv : BatchBuckets v b m eb r done := by
      intro k hk
      obtain ⟨h,q,l⟩ := buckets k hk
      exact ⟨by simpa only [MachineState.getHalfword,mem] using h,
        by simpa only [MachineState.getHalfword,mem] using q,
        Chain.congr (fun _ _ => by unfold fld lw; rw [mem]) l⟩
    rw [BitVec.add_assoc] at pv
    obtain ⟨w,put,pw,gw,frame,payload,_,bw⟩ := batch_prepend_run cp v pv hm hu ba be ea r done j
      room h₀.1 (by omega) old fresh rowv ((gr _ (by decide)).trans base)
      ((gr _ (by decide)).trans slab) ((gr _ (by decide)).trans side) idx entv h₀.2 bv
    rw [BitVec.add_assoc] at pw
    obtain ⟨x,advance,px,x11,gx,mx⟩ := build_advance ca w pw start
      ((gw _ (by decide)).trans ((gr _ (by decide)).trans scan))
    have gp : RegsPreserved [.x6,.x7,.x12,.x13,.x14,.x15,.x16,.x28,.x29,.x30] s w :=
      gr.trans gw (by decide) (by decide)
    have g : RegsPreserved [.x6,.x7,.x11,.x12,.x13,.x14,.x15,.x16,.x28,.x29,.x30] s x :=
      gp.trans gx (by decide) (by decide)
    have fr : MemEqOutside [(eb,eb+24*r.es.length),(b,b+8*m)] s x := by
      intro q hq
      have lo := hq (eb,eb+24*r.es.length) (by simp)
      have hi := hq (b,b+8*m) (by simp)
      change q.toNat < eb ∨ eb+24*r.es.length ≤ q.toNat at lo
      change q.toNat < b ∨ b+8*m ≤ q.toNat at hi
      have hz := Nat.mod_lt (r.at' j).toNat hm
      rw [mx,frame,mem]
      intro rng hrng
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hrng
      rcases hrng with rfl | rfl
      · change q.toNat < eb+24*j+16 ∨ eb+24*(j+1) ≤ q.toNat
        omega
      · change q.toNat < b+8*((r.at' j).toNat % m) ∨ b+8*((r.at' j).toNat % m+1) ≤ q.toNat
        omega
    have entry : Payload s x eb r.es.length := (payload_of_mem (fun _ _ _ => mem _)).trans
      (payload.trans (payload_of_mem (fun _ _ _ => mx _)))
    have entx : EntsAt x eb r.es := by
      intro k hk
      obtain ⟨e0,e1,e2,_⟩ := entry k hk
      simpa only [EntAt,Val,e0,e1,e2] using ents k hk
    have bx : BatchBuckets x b m eb r (j::done) := by
      intro k hk
      obtain ⟨h,q,l⟩ := bw k hk
      exact ⟨by simpa only [MachineState.getHalfword,mx] using h,
        by simpa only [MachineState.getHalfword,mx] using q,
        Chain.congr (fun _ _ => by unfold fld lw; rw [mx]) l⟩
    have before (d : Nat) (hd : d < eb) : x.getMem (BitVec.ofNat 64 d) = s.getMem (BitVec.ofNat 64 d) := by
      apply fr
      intro rng hrng
      have ha := bv_ofNat_toNat_of_lt (show d < 2^64 by omega)
      rw [ha]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hrng
      rcases hrng with rfl | rfl
      · exact Or.inl hd
      · exact Or.inl (by omega : d < b)
    have rowx : RowAt x a m b := by
      refine ⟨row.align,row.bound,?_,?_,?_⟩ <;> rw [before _ (by omega)]
      · exact row.modulus
      · exact row.buckets
      · exact row.radix
    have nextIndices (k : Nat) (hk : k < todo.length) :
        (x.getHalfword (BitVec.ofNat 64 (start+2+2*k))).toNat = todo.getD k 0+1 := by
      have eq : start+2+2*k = start+2*(k+1) := by omega
      have at_ : (BitVec.ofNat 64 (start+2+2*k)).toNat = start+2+2*k :=
        bv_ofNat_toNat_of_lt (by omega)
      have hh := indices (k+1) (by simp; omega)
      rw [MachineState.getHalfword, fr]
      · rw [eq]
        exact hh
      · intro rng hrng
        rw [alignToDword_toNat,at_]
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hrng
        rcases hrng with rfl | rfl
        · change _ < eb ∨ eb+24*r.es.length ≤ _
          omega
        · change _ < b ∨ b+8*m ≤ _
          omega
    obtain ⟨out,rest,pout,keep,mout,data,lastOut,qs⟩ :=
      ih (j::done) distinct' (fun k hk => valid k (by simp [hk]))
        (fun k hk => by
          rcases List.mem_cons.mp hk with rfl | h
          · exact h₀.1
          · exact old k h)
        x px (start+2) (by omega) (by omega) (by omega) x11 ((g _ (by decide)).trans last)
        nextIndices rowx ((g _ (by decide)).trans base) ((g _ (by decide)).trans slab)
        ((g _ (by decide)).trans side) entx bx
    have run := ((((gate.trans read).trans put).trans advance).trans rest)
    rw [List.length_cons]
    refine ⟨out,?_,pout,g.trans keep (by decide) (by decide),fr.trans mout,entry.trans data,lastOut,?_⟩
    · convert run using 1 <;> omega
    · simpa using qs


def leftBodyK := batchLeftPrepareCode ++ indexCode ++ [0x00008067#32]

theorem left_body_callK {jw : BitVec 32} {off : BitVec 21} {bd : Word}
    (hc : CodeAt image pc [jw]) (dj : decodeInstruction jw = some (.base (.JAL .x1 off)))
    (tgt : pc+signExtend21 off = bd) (hbody : CodeAt image bd leftBodyK) (s : MachineState) (hp : s.pc = pc)
    {a m b eb x side : Nat} (l : PSt) (align : eb%8 = 0) (bound : eb+24*l.es.length ≤ MEMORY_BYTES)
    (valid : x < l.es.length) (slab : s.getReg .x10 = BitVec.ofNat 64 eb)
    (idx : s.getReg .x12 = BitVec.ofNat 64 (x+1)) (ents : EntsAt s eb l.es)
    (hm : 0 < m) (hu : m ≤ 2^20) (hs : side < 2) (row : RowAt s a m b)
    (base : s.getReg .x9 = BitVec.ofNat 64 a) (par : s.getReg .x17 = BitVec.ofNat 64 side)
    (hv : InMerkle (l.at' x) ∨ m = 1) :
    ∃ t, Steps image s 24 36 t ∧ t.pc = pc+4 ∧ t.getReg .x4 = BitVec.ofNat 64 (eb+24*x) ∧
      t.getReg .x15 = BitVec.ofNat 64 (eb+24*x) ∧
      t.getReg .x6 = BitVec.ofNat 64 (slot b ((l.at' x).toNat % m) (1-side)) ∧
      t.getReg .x28 = BitVec.ofNat 64 (slot b ((l.at' x).toNat % m) side) ∧
      RegsPreserved [.x1,.x4,.x6,.x7,.x13,.x14,.x15,.x16,.x28] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  have hf : fetch image s = some (.base (.JAL .x1 off)) :=
    (CodeAt.fetch_at hc 0 jw rfl s (by simpa using hp)).trans dj
  have go := Steps.of_jal_ra hf
  let z := (s.setReg .x1 (s.pc+4#64)).setPC (s.pc+signExtend21 off)
  have pz : z.pc = bd := by change s.pc+signExtend21 off = bd; rw [hp]; exact tgt
  have gz : RegsPreserved [.x1] s z := fun r hr => jal_getReg_ne s _ _ (fun e => hr (e ▸ List.mem_cons_self))
  have mz (p : Word) : z.getMem p = s.getMem p := jal_getMem s _ _ p
  have rz : z.getReg .x1 = pc+4 := by rw [jal_getReg_x1, hp]; try rfl
  have cl : CodeAt image bd rootLoadCode := by
    have h := CodeAt.sub hbody 0 7 (by decide)
    rwa [show bd+BitVec.ofNat 64 (4*0) = bd from BitVec.add_zero bd] at h
  have e := (ents x valid).1
  obtain ⟨u,ru,pu,ptr,lo,hi,gu,mu⟩ := root_load cl z pz align (by omega) ((gz _ (by decide)).trans slab)
    ((gz _ (by decide)).trans idx)
  have cs : CodeAt image (bd+28) leftSelectCode := CodeAt.sub hbody 7 1 (by decide)
  have sel := symRun_reloc leftSelectBlock rfl cs u pu trivial
  let w := leftSelectBlock.res.st.toState u (leftSelectBlock.res.pc.eval u + ((bd+28)-4096#64))
  have pw : w.pc = bd+32 := (bv_reloc_pc0 (bd+28) 4).trans (BitVec.add_assoc ..)
  have gw : RegsPreserved [.x4] u w := SymState.regsPreserved rfl u _
  have mw (p : Word) : w.getMem p = s.getMem p := (mu p).trans (mz p)
  have roww : RowAt w a m b := by
    refine ⟨row.align,row.bound,?_,?_,?_⟩ <;> rw [mw]
    · exact row.modulus
    · exact row.buckets
    · exact row.radix
  have lo' : w.getReg .x13 = nodeLo0 (l.at' x) := ((gw _ (by decide)).trans lo).trans ((mz _).trans e.1)
  have e1 : s.getMem (BitVec.ofNat 64 (eb+24*x) + 8#64) = nodeLo1 (l.at' x) := by
    rw [bv_ofNat_add (eb+24*x) 8]; exact e.2.1
  have hi' : w.getReg .x14 = nodeLo1 (l.at' x) := ((gw _ (by decide)).trans hi).trans ((mz _).trans e1)
  have keep : RegsPreserved [.x1,.x4,.x13,.x14,.x15,.x16] s w :=
    (gz.trans gu (c := [.x1,.x4,.x13,.x14,.x15,.x16]) (by decide) (by decide)).trans gw (by decide) (by decide)
  have ci : CodeAt image (bd+32) indexCode := CodeAt.sub hbody 8 14 (by decide)
  obtain ⟨t,rt,pt,o6,o28,gt,mt⟩ := index_run ci w pw a m b side hm hu hs roww
    ((keep _ (by decide)).trans base) ((keep _ (by decide)).trans par) (l.at' x) hv lo' hi'
  have back := Steps.of_ret hbody 22 rfl t (by rw [pt,BitVec.add_assoc]; rfl)
  have x1t : t.getReg .x1 = pc+4 :=
    (gt _ (by decide)).trans ((gw _ (by decide)).trans ((gu _ (by decide)).trans rz))
  have pe : t.getReg .x1 &&& ~~~1#64 = pc+4 := by
    rw [x1t]
    apply ShrincsGolfCandidate.S2795.Machine.MemPreds.bv_and_not_one_of_even
    have := hc.2.1
    have := hc.2.2.1
    rw [BitVec.toNat_add,show BitVec.toNat (4 : Word) = 4 from rfl]; omega
  have x4t : t.getReg .x4 = BitVec.ofNat 64 (eb+24*x) := by
    rw [gt _ (by decide)]; exact (show w.getReg .x4 = u.getReg .x15 from rfl).trans ptr
  have x15t : t.getReg .x15 = BitVec.ofNat 64 (eb+24*x) := by
    rw [gt _ (by decide),gw _ (by decide)]; exact ptr
  refine ⟨_,(((go.trans ru).trans sel).trans rt).trans back,pe,?_,?_,?_,?_,?_,?_⟩
  · rw [MachineState.getReg_setPC]; exact x4t
  · rw [MachineState.getReg_setPC]; exact x15t
  · rw [MachineState.getReg_setPC]; exact o6
  · rw [MachineState.getReg_setPC]; exact o28
  · intro r hr
    rw [MachineState.getReg_setPC]
    exact keep.trans gt (by decide) (by decide) r hr
  · intro p
    rw [MachineState.getMem_setPC]
    exact (mt p).trans (mw p)

private def buildGateCodeK : List (BitVec 32) := [0x05458463#32]
private def buildAdvanceCodeK : List (BitVec 32) := [0x00258593#32, 0xfbdff06f#32]

def batchPrependCodeK (jw : BitVec 32) := [jw] ++ bucketBaseCode ++ prependLinkCode ++ prependSlotCode

def batchBuildCodeK (jw : BitVec 32) := buildGateCodeK ++ buildLoadCode ++ batchPrependCodeK jw ++ buildAdvanceCodeK

shrincs_block buildGateBlockK := symRun {} buildGateCodeK 0x1000#64 1
shrincs_block buildAdvanceBlockK := symRun {} buildAdvanceCodeK 0x1000#64 2

theorem batch_prepend_runK {jw : BitVec 32} {off : BitVec 21} {bd : Word}
    (hc : CodeAt image pc (batchPrependCodeK jw)) (dj : decodeInstruction jw = some (.base (.JAL .x1 off)))
    (tgt : pc+signExtend21 off = bd) (hbody : CodeAt image bd leftBodyK)
    (s : MachineState) (hp : s.pc = pc) {a m b eb : Nat}
    (hm : 0 < m) (hu : m ≤ 2^20) (ba : b%8 = 0) (be : b+8*m ≤ MEMORY_BYTES)
    (ea : eb%8 = 0) (r : PSt) (R : List Nat) (j : Nat)
    (room : eb+24*r.es.length ≤ b) (hj : j < r.es.length) (hj' : j+1 < 65536)
    (hr : ∀ k ∈ R, k < r.es.length) (fresh : j ∉ R)
    (row : RowAt s a m b) (base : s.getReg .x9 = BitVec.ofNat 64 a)
    (slab : s.getReg .x10 = BitVec.ofNat 64 eb) (side : s.getReg .x17 = 1)
    (idx : s.getReg .x12 = BitVec.ofNat 64 (j+1))
    (ents : EntsAt s eb r.es) (hv : InMerkle (r.at' j) ∨ m=1)
    (buckets : BatchBuckets s b m eb r R) :
    let z := (r.at' j).toNat % m
    ∃ t, Steps image s 37 52 t ∧ t.pc = pc+56 ∧
      RegsPreserved [.x1,.x4,.x6,.x7,.x13,.x14,.x15,.x16,.x28,.x29,.x30] s t ∧
      MemEqOutside [(eb+24*j+16,eb+24*(j+1)),(b+8*z,b+8*(z+1))] s t ∧
      Payload s t eb r.es.length ∧ fld 48 t eb j = 0 ∧
      BatchBuckets t b m eb r (j :: R) := by
  let z := (r.at' j).toNat % m
  let e := eb+24*j+16
  let p := b+8*z
  have hb : MEMORY_BYTES = 2^24 := rfl
  have hz : z < m := Nat.mod_lt _ hm
  have pe : e+8 ≤ b := by dsimp [e]; omega
  have pb : p+8 ≤ MEMORY_BYTES := by dsimp [p]; omega
  have pa : p%8 = 0 := by dsimp [p]; omega
  have len : (batchPrependCodeK jw).length = 14 := rfl
  have cj : CodeAt image pc [jw] := by
    have h := CodeAt.sub hc 0 1 (by rw [len]; try decide)
    rwa [show pc + BitVec.ofNat 64 (4*0) = pc from BitVec.add_zero pc] at h
  have cb : CodeAt image (pc+4) bucketBaseCode := CodeAt.sub hc 1 1 (by rw [len]; try decide)
  have ce : CodeAt image (pc+8) prependLinkCode := CodeAt.sub hc 2 4 (by rw [len]; try decide)
  have cp : CodeAt image (pc+24) prependSlotCode := CodeAt.sub hc 6 8 (by rw [len]; try decide)
  obtain ⟨v,rv,pv',_,ptr,opposite,_,gv,mv⟩ := left_body_callK cj dj tgt hbody s hp r ea (by omega) hj slab idx
    ents hm hu (side := 1) (by decide) row base side hv
  let w := bucketBaseBlock.res.st.toState v (bucketBaseBlock.res.pc.eval v + ((pc+4)-4096#64))
  have moveRun : Steps image v 1 1 w := symRun_reloc bucketBaseBlock rfl cb v pv' trivial
  have pw : w.pc = pc+8 := by
    change (4096#64 + 4#64) + ((pc+4)-4096#64) = _
    exact (bv_reloc_pc0 (pc+4) 4).trans (BitVec.add_assoc pc 4 4)
  have gw : RegsPreserved [.x28] v w := SymState.regsPreserved rfl v _
  have g : RegsPreserved [.x1,.x4,.x6,.x7,.x13,.x14,.x15,.x16,.x28] s w := gv.trans gw (by decide) (by decide)
  have memw (q : Word) : w.getMem q = s.getMem q := mv q
  have w28 : w.getReg .x28 = BitVec.ofNat 64 p := by
    simp only [w,SymState.toState_getReg,bucketBaseBlock.res,RegFile.get,E.eval,opposite]
    rfl
  have w15 : w.getReg .x15 = BitVec.ofNat 64 (e-16) := by
    rw [gw _ (by decide),ptr]
    simp [e]
  obtain ⟨y,ry,py,gy,y6,y7,my⟩ :=
    prepend_link ce w pw p e pa (by dsimp [e]; omega) pb (by omega) w28 w15 (by unfold e; omega)
  rw [BitVec.add_assoc] at py
  set old := (s.getMem (BitVec.ofNat 64 p)).toNat / 2^32
  have oldlt : old < 2^32 := by have := (s.getMem (BitVec.ofNat 64 p)).isLt; omega
  rw [memw] at y6 y7
  obtain ⟨t,rt,pt,gt,mt⟩ := prepend_slot cp y py p old j pa pb oldlt hj'
    ((gy _ (by decide)).trans w28) y6 y7 ((gy _ (by decide)).trans ((g _ (by decide)).trans idx))
  let tail := if old % 65536 = 0 then j+1 else old/65536
  have tailLt : tail < 65536 := by unfold tail; split <;> omega
  have pNe : BitVec.ofNat 64 p ≠ BitVec.ofNat 64 e := by
    rw [ne_eq,← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]
    unfold p
    omega
  have writes (q : Word) : t.getMem q =
      if q = BitVec.ofNat 64 p then replaceWord32 (s.getMem q) 1 (BitVec.ofNat 32 (j+1+65536*tail))
      else if q = BitVec.ofNat 64 e then replaceWord32 (s.getMem q) 1 (BitVec.ofNat 32 (old%65536))
      else s.getMem q := by
    rw [mt,my,memw]
    by_cases h : q = BitVec.ofNat 64 p
    · subst q
      simp only [if_neg pNe,tail]
    · simp only [if_neg h,memw,old]
  have atP : (t.getMem (BitVec.ofNat 64 p)).toNat =
      (s.getMem (BitVec.ofNat 64 p)).toNat%2^32 + 2^32*(j+1+65536*tail) := by
    rw [writes,if_pos rfl,batch_upper,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j+1+65536*tail < 2^32)]
  have atE : (t.getMem (BitVec.ofNat 64 e)).toNat =
      (s.getMem (BitVec.ofNat 64 e)).toNat%2^32 + 2^32*(old%65536) := by
    rw [writes,if_neg (Ne.symm pNe),if_pos rfl,batch_upper,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : old%65536 < 2^32)]
  have frame : MemEqOutside [(e,e+8),(p,p+8)] s t := by
    intro q hq
    have ne (d : Nat) (hd : d+8 ≤ MEMORY_BYTES) (hf : q.toNat < d ∨ d+8 ≤ q.toNat) :
        q ≠ BitVec.ofNat 64 d := by
      rw [ne_eq,← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega)]
      omega
    rw [writes,if_neg (ne p pb (hq (p,p+8) (by simp))),if_neg (ne e (by omega) (hq (e,e+8) (by simp)))]
  have same (d : Nat) (hde : d+8 ≤ e ∨ e+8 ≤ d) (hdp : d+8 ≤ p ∨ p+8 ≤ d)
      (hd : d < MEMORY_BYTES) : t.getMem (BitVec.ofNat 64 d) = s.getMem (BitVec.ofNat 64 d) := by
    apply frame
    intro rng hrng
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hrng
    rcases hrng with rfl | rfl <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  have headAt (u : MachineState) (d : Nat) (hd : d < 4) :
      (u.getHalfword (BitVec.ofNat 64 (slot b z 1+d))).toNat =
        (u.getMem (BitVec.ofNat 64 p)).toNat / 2^(16*((4+d)/2)) % 65536 := by
    have h : slot b z 1+d = p+(4+d) := by simp [slot,p,Nat.add_assoc]
    rw [h,batch_half _ _ _ pa (by omega) pb]
  have links (k : Nat) (hk : k < r.es.length) (ne : k ≠ j) :
      lw t eb k = lw s eb k := by
    unfold lw
    rw [same _ (by dsimp [e]; omega) (by dsimp [p]; omega) (by omega)]
  have queues : BatchBuckets t b m eb r (j::R) := by
    apply BatchBuckets.prepend buckets hm
    · change (t.getHalfword (BitVec.ofNat 64 (slot b z 1))).toNat = j+1
      rw [← Nat.add_zero (slot b z 1),headAt t 0 (by decide),atP]
      omega
    · change (t.getHalfword (BitVec.ofNat 64 (slot b z 1+2))).toNat =
        if (s.getHalfword (BitVec.ofNat 64 (slot b z 1))).toNat = 0 then j+1
        else (s.getHalfword (BitVec.ofNat 64 (slot b z 1+2))).toNat
      have oldHead : (s.getHalfword (BitVec.ofNat 64 (slot b z 1))).toNat = old%65536 :=
        headAt s 0 (by decide)
      have oldTail : (s.getHalfword (BitVec.ofNat 64 (slot b z 1+2))).toNat = old/65536 := by
        rw [headAt s 2 (by decide)]
        change (s.getMem (BitVec.ofNat 64 p)).toNat / 2^48 % 65536 = old/65536
        omega
      have newTail : (t.getHalfword (BitVec.ofNat 64 (slot b z 1+2))).toNat = tail := by
        rw [headAt t 2 (by decide),atP]
        change ((s.getMem (BitVec.ofNat 64 p)).toNat%2^32 + 2^32*(j+1+65536*tail)) / 2^48 % 65536 = tail
        omega
      rw [oldHead,oldTail,newTail]
    · change fld 32 t eb j = (s.getHalfword (BitVec.ofNat 64 (slot b z 1))).toNat
      rw [← Nat.add_zero (slot b z 1),headAt s 0 (by decide)]
      unfold fld lw
      change (t.getMem (BitVec.ofNat 64 e)).toNat / 2^32 % 2^16 = _
      rw [atE]
      omega
    · intro k hk ne d hd
      have dd : d=0 ∨ d=2 := by simpa using hd
      have coord : slot b k 1+d = b+8*k+(4+d) := by simp [slot,Nat.add_assoc]
      rw [coord,MachineState.getHalfword,MachineState.getHalfword,
        (batch_aligned (b+8*k) (4+d) (by omega) (by omega) (by omega)).1,
        same _ (by omega) (by dsimp [p]; omega) (by omega)]
    · intro k hk
      unfold fld
      rw [links k (hr k hk) (fun h => fresh (h ▸ hk))]
  refine ⟨t,(((rv.trans moveRun).trans ry).trans rt),?_,
    (g.trans gy (c := [.x1,.x4,.x6,.x7,.x13,.x14,.x15,.x16,.x28]) (by decide) (by decide)).trans gt
      (by decide) (by decide),?_,?_,?_,queues⟩
  · rw [pt,BitVec.add_assoc]; rfl
  · change MemEqOutside [(e,e+8),(p,p+8)] s t at frame
    simpa only [e,p,show eb+24*j+16+8 = eb+24*(j+1) by omega,
      show b+8*z+8 = b+8*(z+1) by omega] using frame
  · intro k hk
    refine ⟨same _ (by dsimp [e]; omega) (by dsimp [p]; omega) (by omega),
      same _ (by dsimp [e]; omega) (by dsimp [p]; omega) (by omega),?_,?_⟩
    · by_cases h : k = j
      · subst k
        change (t.getMem (BitVec.ofNat 64 e)).toNat % 2^32 = _
        rw [atE]
        unfold lw
        change _ = (s.getMem (BitVec.ofNat 64 e)).toNat % 2^32
        omega
      · rw [links k hk h]
    · by_cases h : k = j
      · subst k
        intro _
        unfold fld lw
        change (t.getMem (BitVec.ofNat 64 e)).toNat / 2^48 % 2^16 = 0
        rw [atE]
        omega
      · unfold fld; rw [links k hk h]; exact id
  · unfold fld lw
    change (t.getMem (BitVec.ofNat 64 e)).toNat / 2^48 % 2^16 = 0
    rw [atE]
    omega

private theorem build_gateK (hc : CodeAt image pc buildGateCodeK) (s : MachineState) (hp : s.pc = pc) :
    ∃ t, Steps image s 1 1 t ∧
      t.pc = (if s.getReg .x11 = s.getReg .x20 then pc+72 else pc+4) ∧
      RegsPreserved [] s t ∧ (∀ p, t.getMem p = s.getMem p) := by
  refine ⟨_,symRun_reloc buildGateBlockK rfl hc s hp trivial,?_,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩
  rw [SymState.toState_pc]
  change (if s.getReg .x11 == s.getReg .x20 then 4168#64 else 4100#64) + (pc-4096#64) = _
  by_cases h : s.getReg .x11 = s.getReg .x20
  · simpa [h] using bv_reloc_pc0 pc 72
  · simpa [h] using bv_reloc_pc0 pc 4

private theorem build_advanceK (hc : CodeAt image (pc+64) buildAdvanceCodeK)
    (s : MachineState) (hp : s.pc = pc+64) (a : Nat) (ptr : s.getReg .x11 = BitVec.ofNat 64 a) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = pc ∧ t.getReg .x11 = BitVec.ofNat 64 (a+2) ∧
      RegsPreserved [.x11] s t ∧ (∀ p, t.getMem p = s.getMem p) := by
  refine ⟨_,symRun_reloc buildAdvanceBlockK rfl hc s hp trivial,?_,?_,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩
  · rw [SymState.toState_pc]
    dsimp only [buildAdvanceBlockK.res,E.eval]
    exact bv_reloc_off pc 64 4032 0 rfl |>.trans (BitVec.add_zero pc)
  · change s.getReg .x11 + 2#64 = _
    rw [ptr,bv_ofNat_add a 2]

set_option maxHeartbeats 800000 in
theorem batch_build_runK {jw : BitVec 32} {off : BitVec 21} {bd : Word}
    (hc : CodeAt image pc (batchBuildCodeK jw)) (dj : decodeInstruction jw = some (.base (.JAL .x1 off)))
    (tgt : pc+8+signExtend21 off = bd) (hbody : CodeAt image bd leftBodyK) {a m b eb : Nat}
    (hm : 0 < m) (hu : m ≤ 2^20) (ba : b%8 = 0) (be : b+8*m ≤ MEMORY_BYTES)
    (ea : eb%8 = 0) (r : PSt) (room : eb+24*r.es.length ≤ b)
    (small : r.es.length < 65536) (rowRoom : a+56 ≤ eb)
    (todo done : List Nat) (distinct : (todo.reverse ++ done).Nodup)
    (valid : ∀ j ∈ todo, j < r.es.length ∧ (InMerkle (r.at' j) ∨ m=1))
    (old : ∀ j ∈ done, j < r.es.length)
    (s : MachineState) (hp : s.pc = pc) (start stop : Nat)
    (al : start%2 = 0) (sz : start+2*todo.length = stop)
    (bound : stop ≤ MEMORY_BYTES) (sep : stop ≤ eb ∨ b+8*m ≤ start)
    (scan : s.getReg .x11 = BitVec.ofNat 64 start) (last : s.getReg .x20 = BitVec.ofNat 64 stop)
    (indices : ∀ j < todo.length,
      (s.getHalfword (BitVec.ofNat 64 (start+2*j))).toNat = todo.getD j 0+1)
    (row : RowAt s a m b) (base : s.getReg .x9 = BitVec.ofNat 64 a)
    (slab : s.getReg .x10 = BitVec.ofNat 64 eb) (side : s.getReg .x17 = 1)
    (ents : EntsAt s eb r.es) (buckets : BatchBuckets s b m eb r done) :
    ∃ t, Steps image s (41*todo.length+1) (56*todo.length+1) t ∧ t.pc = pc+72 ∧
      RegsPreserved [.x1,.x4,.x6,.x7,.x11,.x12,.x13,.x14,.x15,.x16,.x28,.x29,.x30] s t ∧
      MemEqOutside [(eb,eb+24*r.es.length),(b,b+8*m)] s t ∧ Payload s t eb r.es.length ∧
      t.getReg .x11 = BitVec.ofNat 64 stop ∧ BatchBuckets t b m eb r (todo.reverse ++ done) := by
  have len : (batchBuildCodeK jw).length = 18 := rfl
  have cg : CodeAt image pc buildGateCodeK := by
    have h := CodeAt.sub hc 0 1 (by rw [len]; try decide)
    rwa [show pc + BitVec.ofNat 64 (4*0) = pc from BitVec.add_zero pc] at h
  have cl : CodeAt image (pc+4) buildLoadCode := CodeAt.sub hc 1 1 (by rw [len]; try decide)
  have cp : CodeAt image (pc+8) (batchPrependCodeK jw) := CodeAt.sub hc 2 14 (by rw [len]; try decide)
  have ca : CodeAt image (pc+64) buildAdvanceCodeK := CodeAt.sub hc 16 2 (by rw [len]; try decide)
  have hmem : MEMORY_BYTES = 2^24 := rfl
  induction todo generalizing s done start with
  | nil =>
    obtain ⟨t,run,pt,g,mem⟩ := build_gateK cg s hp
    have eq : start = stop := by simpa using sz
    rw [scan,last,eq,if_pos rfl] at pt
    have keepBuckets : BatchBuckets t b m eb r done := by
      intro k hk
      obtain ⟨h,q,l⟩ := buckets k hk
      exact ⟨by simpa only [MachineState.getHalfword,mem] using h,
        by simpa only [MachineState.getHalfword,mem] using q,
        Chain.congr (fun _ _ => by unfold fld lw; rw [mem]) l⟩
    exact ⟨t,run,pt,g.mono (by decide),fun q _ => mem q,payload_of_mem (fun _ _ _ => mem _),
      (g _ (by decide)).trans (scan.trans (congrArg (BitVec.ofNat 64) eq)),keepBuckets⟩
  | cons j todo ih =>
    have len : start+2*(todo.length+1) = stop := sz
    have h₀ := valid j (by simp)
    have distinct' : (todo.reverse ++ j::done).Nodup := by simpa using distinct
    have fresh : j ∉ done := (List.nodup_cons.mp (List.nodup_append.mp distinct').2.1).1
    obtain ⟨u,gate,pu,gu,mu⟩ := build_gateK cg s hp
    rw [if_neg (by rw [scan,last,← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega),
      bv_ofNat_toNat_of_lt (by omega)]; omega)] at pu
    have jIdx : (u.getHalfword (BitVec.ofNat 64 start)).toNat = j+1 := by
      simpa only [MachineState.getHalfword,mu,Nat.mul_zero,Nat.add_zero,List.getD_cons_zero] using indices 0 (by simp)
    obtain ⟨v,read,pv,idx,gv,mv⟩ :=
      build_load cl u pu start j al (by omega) ((gu _ (by decide)).trans scan) jIdx
    have gr : RegsPreserved [.x12] s v := gu.trans gv (by decide) (by decide)
    have mem (q : Word) : v.getMem q = s.getMem q := (mv q).trans (mu q)
    have rowv : RowAt v a m b := by
      refine ⟨row.align,row.bound,?_,?_,?_⟩ <;> rw [mem]
      · exact row.modulus
      · exact row.buckets
      · exact row.radix
    have entv : EntsAt v eb r.es := by
      intro k hk
      simpa only [EntAt,Val,lw,mem] using ents k hk
    have bv : BatchBuckets v b m eb r done := by
      intro k hk
      obtain ⟨h,q,l⟩ := buckets k hk
      exact ⟨by simpa only [MachineState.getHalfword,mem] using h,
        by simpa only [MachineState.getHalfword,mem] using q,
        Chain.congr (fun _ _ => by unfold fld lw; rw [mem]) l⟩
    rw [BitVec.add_assoc] at pv
    obtain ⟨w,put,pw,gw,frame,payload,_,bw⟩ := batch_prepend_runK cp dj tgt hbody v pv hm hu ba be ea r done j
      room h₀.1 (by omega) old fresh rowv ((gr _ (by decide)).trans base)
      ((gr _ (by decide)).trans slab) ((gr _ (by decide)).trans side) idx entv h₀.2 bv
    rw [BitVec.add_assoc] at pw
    obtain ⟨x,advance,px,x11,gx,mx⟩ := build_advanceK ca w pw start
      ((gw _ (by decide)).trans ((gr _ (by decide)).trans scan))
    have gp : RegsPreserved [.x1,.x4,.x6,.x7,.x12,.x13,.x14,.x15,.x16,.x28,.x29,.x30] s w :=
      gr.trans gw (by decide) (by decide)
    have g : RegsPreserved [.x1,.x4,.x6,.x7,.x11,.x12,.x13,.x14,.x15,.x16,.x28,.x29,.x30] s x :=
      gp.trans gx (by decide) (by decide)
    have fr : MemEqOutside [(eb,eb+24*r.es.length),(b,b+8*m)] s x := by
      intro q hq
      have lo := hq (eb,eb+24*r.es.length) (by simp)
      have hi := hq (b,b+8*m) (by simp)
      change q.toNat < eb ∨ eb+24*r.es.length ≤ q.toNat at lo
      change q.toNat < b ∨ b+8*m ≤ q.toNat at hi
      have hz := Nat.mod_lt (r.at' j).toNat hm
      rw [mx,frame,mem]
      intro rng hrng
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hrng
      rcases hrng with rfl | rfl
      · change q.toNat < eb+24*j+16 ∨ eb+24*(j+1) ≤ q.toNat
        omega
      · change q.toNat < b+8*((r.at' j).toNat % m) ∨ b+8*((r.at' j).toNat % m+1) ≤ q.toNat
        omega
    have entry : Payload s x eb r.es.length := (payload_of_mem (fun _ _ _ => mem _)).trans
      (payload.trans (payload_of_mem (fun _ _ _ => mx _)))
    have entx : EntsAt x eb r.es := by
      intro k hk
      obtain ⟨e0,e1,e2,_⟩ := entry k hk
      simpa only [EntAt,Val,e0,e1,e2] using ents k hk
    have bx : BatchBuckets x b m eb r (j::done) := by
      intro k hk
      obtain ⟨h,q,l⟩ := bw k hk
      exact ⟨by simpa only [MachineState.getHalfword,mx] using h,
        by simpa only [MachineState.getHalfword,mx] using q,
        Chain.congr (fun _ _ => by unfold fld lw; rw [mx]) l⟩
    have before (d : Nat) (hd : d < eb) : x.getMem (BitVec.ofNat 64 d) = s.getMem (BitVec.ofNat 64 d) := by
      apply fr
      intro rng hrng
      have ha := bv_ofNat_toNat_of_lt (show d < 2^64 by omega)
      rw [ha]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hrng
      rcases hrng with rfl | rfl
      · exact Or.inl hd
      · exact Or.inl (by omega : d < b)
    have rowx : RowAt x a m b := by
      refine ⟨row.align,row.bound,?_,?_,?_⟩ <;> rw [before _ (by omega)]
      · exact row.modulus
      · exact row.buckets
      · exact row.radix
    have nextIndices (k : Nat) (hk : k < todo.length) :
        (x.getHalfword (BitVec.ofNat 64 (start+2+2*k))).toNat = todo.getD k 0+1 := by
      have eq : start+2+2*k = start+2*(k+1) := by omega
      have at_ : (BitVec.ofNat 64 (start+2+2*k)).toNat = start+2+2*k :=
        bv_ofNat_toNat_of_lt (by omega)
      have hh := indices (k+1) (by simp; omega)
      rw [MachineState.getHalfword, fr]
      · rw [eq]
        exact hh
      · intro rng hrng
        rw [alignToDword_toNat,at_]
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hrng
        rcases hrng with rfl | rfl
        · change _ < eb ∨ eb+24*r.es.length ≤ _
          omega
        · change _ < b ∨ b+8*m ≤ _
          omega
    obtain ⟨out,rest,pout,keep,mout,data,lastOut,qs⟩ :=
      ih (j::done) distinct' (fun k hk => valid k (by simp [hk]))
        (fun k hk => by
          rcases List.mem_cons.mp hk with rfl | h
          · exact h₀.1
          · exact old k h)
        x px (start+2) (by omega) (by omega) (by omega) x11 ((g _ (by decide)).trans last)
        nextIndices rowx ((g _ (by decide)).trans base) ((g _ (by decide)).trans slab)
        ((g _ (by decide)).trans side) entx bx
    have run := ((((gate.trans read).trans put).trans advance).trans rest)
    rw [List.length_cons]
    refine ⟨out,?_,pout,g.trans keep (by decide) (by decide),fr.trans mout,entry.trans data,lastOut,?_⟩
    · convert run using 1 <;> omega
    · simpa using qs

theorem batch_buckets_clear {s : MachineState} {b m eb : Nat} {r : PSt}
    (ba : b%8 = 0) (be : b+8*m ≤ MEMORY_BYTES)
    (zero : ∀ k < m, s.getMem (BitVec.ofNat 64 (b+8*k)) = 0) :
    BatchBuckets s b m eb r [] := by
  have h := clear_queues (s := s) (a := b) (n := m) (b := b) (m := m) le_rfl le_rfl
    ba ba be zero 1 eb (by decide) r.es
  simpa only [BatchBuckets,Queues,List.range_zero] using h

private def buildRootArgsCode : List (BitVec 32) := [
  0x000a8513#32, 0x000c0613#32, 0x00000893#32]

def batchMatchCode := batchBuildCode ++ buildRootArgsCode ++ batchRootCode

shrincs_block buildRootArgsBlock := symRun {} buildRootArgsCode 0x1000#64 3

set_option maxHeartbeats 800000 in
theorem batch_match_run (hc : CodeAt image pc batchMatchCode) {a m b left right : Nat}
    (hm : 0 < m) (hu : m ≤ 2^20) (ba : b%8 = 0) (be : b+8*m ≤ MEMORY_BYTES)
    (la : left%8 = 0) (ra : right%8 = 0) (l r : PSt) (L R : List Nat)
    (leftRoom : left+24*l.es.length ≤ right) (rightRoom : right+24*r.es.length ≤ b)
    (small : r.es.length < 65536) (rowRoom : a+56 ≤ right) (distinct : R.Nodup)
    (vl : ∀ j ∈ L, j < l.es.length ∧ (InMerkle (l.at' j) ∨ m=1))
    (vr : ∀ j ∈ R, j < r.es.length ∧ (InMerkle (r.at' j) ∨ m=1))
    (s : MachineState) (hp : s.pc = pc) (start stop : Nat)
    (al : start%2 = 0) (sz : start+2*R.length = stop)
    (bound : stop ≤ MEMORY_BYTES) (sep : stop ≤ right ∨ b+8*m ≤ start)
    (scan : s.getReg .x11 = BitVec.ofNat 64 start) (last : s.getReg .x20 = BitVec.ofNat 64 stop)
    (indices : ∀ j < R.length, (s.getHalfword (BitVec.ofNat 64 (start+2*j))).toNat = R.reverse.getD j 0+1)
    (row : RowAt s a m b) (base : s.getReg .x9 = BitVec.ofNat 64 a)
    (leftBase : s.getReg .x21 = BitVec.ofNat 64 left)
    (leftHead : s.getReg .x24 = BitVec.ofNat 64 (hd1 L))
    (rightBase : s.getReg .x10 = BitVec.ofNat 64 right) (side : s.getReg .x17 = 1)
    (entsL : EntsAt s left l.es) (entsR : EntsAt s right r.es)
    (links : Chain 32 s left L) (upper : ∀ j ∈ L, fld 48 s left j = 0)
    (clear : ∀ k < m, s.getMem (BitVec.ofNat 64 (b+8*k)) = 0) :
    ∃ t n c, Steps image s n c t ∧ c ≤ 53*R.length+38*L.length+5 ∧
      RegsPreserved [.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x28,.x29,.x30] s t ∧
      MemEqOutside [(right,right+24*r.es.length),(b,b+8*m)] s t ∧ Payload s t right r.es.length ∧
      match (pairsP m l r L R).head? with
      | none => t.pc = pc+268
      | some pair => t.pc = pc+272 ∧ t.getReg .x12 = BitVec.ofNat 64 (pair.1+1) ∧
          (t.getReg .x7).toNat = pair.2+1 := by
  have cb : CodeAt image pc batchBuildCode := by
    have h := CodeAt.sub hc 0 38 (by decide)
    rwa [show pc + BitVec.ofNat 64 (4*0) = pc from BitVec.add_zero pc] at h
  have ca : CodeAt image (pc+152) buildRootArgsCode := CodeAt.sub hc 38 3 (by decide)
  have cr : CodeAt image (pc+164) batchRootCode := CodeAt.sub hc 41 26 (by decide)
  obtain ⟨u,build,pu,gu,mu,eu,_,bucket⟩ := batch_build_run cb hm hu ba be ra r rightRoom
    small rowRoom R.reverse [] (by simpa) (fun j hj => vr j (List.mem_reverse.mp hj))
    (by simp) s hp start stop al (by simpa) bound sep scan last
    (by simpa only [List.length_reverse] using indices) row base rightBase side entsR (batch_buckets_clear ba be clear)
  let v := buildRootArgsBlock.res.st.toState u (buildRootArgsBlock.res.pc.eval u + ((pc+152)-4096#64))
  have setup : Steps image u 3 3 v := symRun_reloc buildRootArgsBlock rfl ca u pu trivial
  have pv : v.pc = pc+164 := (bv_reloc_pc0 (pc+152) 12).trans (BitVec.add_assoc pc 152 12)
  have gv : RegsPreserved [.x10,.x12,.x17] u v := SymState.regsPreserved rfl u _
  have g : RegsPreserved [.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x28,.x29,.x30] s v :=
    gu.trans gv (by decide) (by decide)
  have mem (p : Word) : v.getMem p = u.getMem p := rfl
  have hb : MEMORY_BYTES = 2^24 := rfl
  have keep (d : Nat) (hd : d < right) : v.getMem (BitVec.ofNat 64 d) = s.getMem (BitVec.ofNat 64 d) := by
    rw [mem]
    apply mu
    intro rng hrng
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hrng
    rcases hrng with rfl | rfl
    · exact Or.inl hd
    · exact Or.inl (by omega : d < b)
  have rowv : RowAt v a m b := by
    refine ⟨row.align,row.bound,?_,?_,?_⟩ <;> rw [keep _ (by omega)]
    · exact row.modulus
    · exact row.buckets
    · exact row.radix
  have entv : EntsAt v left l.es := by
    intro k hk
    simpa only [EntAt,Val,lw,keep _ (by omega : left+24*k < right),
      keep _ (by omega : left+24*k+8 < right),keep _ (by omega : left+24*k+16 < right)] using entsL k hk
  have fldv (d j : Nat) (hj : j < l.es.length) : fld d v left j = fld d s left j := by
    unfold fld lw
    rw [keep _ (by omega)]
  have buckets : BatchBuckets v b m right r R := by
    intro k hk
    have h := bucket k hk
    simp only [List.reverse_reverse,List.append_nil] at h
    obtain ⟨p,q,c⟩ := h
    exact ⟨by simpa only [MachineState.getHalfword,mem] using p,
      by simpa only [MachineState.getHalfword,mem] using q,
      Chain.congr (fun _ _ => by unfold fld lw; rw [mem]) c⟩
  have leftv : v.getReg .x10 = BitVec.ofNat 64 left := (gu _ (by decide)).trans leftBase
  have headv : v.getReg .x12 = BitVec.ofNat 64 (hd1 L) := (gu _ (by decide)).trans leftHead
  have sidev : v.getReg .x17 = 0 := rfl
  obtain ⟨t,n,c,scanRun,bill,gt,mt,result⟩ := batch_root_run cr hm hu ba be la l r L R v pv rowv
    ((g _ (by decide)).trans base) leftv sidev headv (by omega) entv
    (Chain.congr (fun k hk => fldv _ k (vl k hk).1) links)
    (fun k hk => ⟨(vl k hk).1,(vl k hk).2,(fldv _ k (vl k hk).1).trans (upper k hk)⟩) buckets
  refine ⟨t,_,_,(build.trans setup).trans scanRun,by simp only [List.length_reverse]; omega,
    g.trans gt (by decide) (by decide),fun p hp => (mt p).trans ((mem p).trans (mu p hp)),
    eu.trans (payload_of_mem (fun p _ _ => (mt _).trans (mem _))),?_⟩
  cases h : (pairsP m l r L R).head? with
  | none => simpa [h,BitVec.add_assoc] using result
  | some p => simpa [h,BitVec.add_assoc] using result

end ShrincsGolfCandidate.S2769.Machine.Sr.Packed

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Packed

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv

private def usableGateCode : List (BitVec 32) := [0x037b0e63#32]
private def usableReadCode : List (BitVec 32) := [0xff8b0b13#32, 0x000b3603#32]
private def usableTwinCode : List (BitVec 32) :=
  [0x00161313#32, 0x00c30333#32, 0x00331313#32, 0x006a8333#32,
    0x01033383#32, 0x0303d393#32, 0xfc039ee3#32]
private def usableLinkCode : List (BitVec 32) := [0x01832a23#32, 0x00160c13#32]
private def usableEmitCode : List (BitVec 32) := [0x018a1023#32, 0x002a0a13#32, 0xfc9ff06f#32]

def batchUsableCode := usableGateCode ++ usableReadCode ++ usableTwinCode ++ usableLinkCode ++ usableEmitCode

shrincs_block usableGateBlock := symRun {} usableGateCode 0x1000#64 1
shrincs_block usableReadBlock := symRun {} usableReadCode 0x1000#64 2
shrincs_block usableTwinBlock := symRun {} usableTwinCode 0x1000#64 7
shrincs_block usableLinkBlock := symRun {} usableLinkCode 0x1000#64 2
shrincs_block usableAdvanceBlock := symRun {} (usableEmitCode.drop 1) 0x1000#64 2

variable {image : Image} {pc : Word}

private theorem usable_gate (hc : CodeAt image pc usableGateCode) (s : MachineState) (hp : s.pc = pc) :
    ∃ t, Steps image s 1 1 t ∧
      t.pc = (if s.getReg .x22 = s.getReg .x23 then pc+60 else pc+4) ∧
      RegsPreserved [] s t ∧ (∀ p, t.getMem p = s.getMem p) := by
  refine ⟨_,symRun_reloc usableGateBlock rfl hc s hp trivial,?_,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩
  rw [SymState.toState_pc]
  change (if s.getReg .x22 == s.getReg .x23 then 4156#64 else 4100#64) + (pc-4096#64) = _
  by_cases h : s.getReg .x22 = s.getReg .x23
  · simpa [h] using bv_reloc_pc0 pc 60
  · simpa [h] using bv_reloc_pc0 pc 4

private theorem usable_read (hc : CodeAt image pc usableReadCode) (s : MachineState) (hp : s.pc = pc)
    {a : Nat} (al : a%8 = 0) (ab : a+8 ≤ MEMORY_BYTES)
    (tail : s.getReg .x22 = BitVec.ofNat 64 (a+8)) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = pc+8 ∧
      t.getReg .x22 = BitVec.ofNat 64 a ∧ t.getReg .x12 = s.getMem (BitVec.ofNat 64 a) ∧
      RegsPreserved [.x12,.x22] s t ∧ (∀ p, t.getMem p = s.getMem p) := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have ptr : s.getReg .x22 + 18446744073709551608#64 = BitVec.ofNat 64 a := by
    rw [tail, ← bv_ofNat_add a 8, BitVec.add_assoc]
    exact BitVec.add_zero _
  refine ⟨_,symRun_reloc usableReadBlock rfl hc s hp ?_,bv_reloc_pc0 pc 8,ptr,?_,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩
  · simpa only [Result.obligs, usableReadBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      ptr, and_true] using accessValid_of_align8 al ab
  · change s.getMem (s.getReg .x22 + 18446744073709551608#64) = _
    rw [ptr]

private theorem usable_twin (hc : CodeAt image (pc+12) usableTwinCode) (s : MachineState)
    (hp : s.pc = pc+12) {eb j : Nat} (al : eb%8 = 0) (ab : eb+24*j+24 ≤ MEMORY_BYTES)
    (slab : s.getReg .x21 = BitVec.ofNat 64 eb) (idx : s.getReg .x12 = BitVec.ofNat 64 j) :
    ∃ t, Steps image s 7 7 t ∧ t.pc = (if fld 48 s eb j = 0 then pc+40 else pc) ∧
      t.getReg .x6 = BitVec.ofNat 64 (eb+24*j) ∧ RegsPreserved [.x6,.x7] s t ∧
      (∀ p, t.getMem p = s.getMem p) := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have ptr : s.getReg .x21 + ((s.getReg .x12 <<< 1) + s.getReg .x12) <<< 3 =
      BitVec.ofNat 64 (eb+24*j) := by
    rw [slab,idx, bv_shl_ofNat_eq _ 1 (by omega) (by omega),bv_ofNat_add,
      bv_shl_ofNat_eq _ 3 (by omega) (by omega),bv_ofNat_add]
    congr 1
    omega
  have cell : s.getReg .x21 + ((s.getReg .x12 <<< 1) + s.getReg .x12) <<< 3 + 16#64 =
      BitVec.ofNat 64 (eb+24*j+16) := by rw [ptr,bv_ofNat_add]
  have mark : s.getMem (BitVec.ofNat 64 (eb+24*j+16)) >>> 48 = 0#64 ↔ fld 48 s eb j = 0 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    unfold fld lw
    have := (s.getMem (BitVec.ofNat 64 (eb+24*j+16))).isLt
    change _ = 0 ↔ _
    omega
  refine ⟨_,symRun_reloc usableTwinBlock rfl hc s hp ?_,?_,?_,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩
  · simp only [Result.obligs,usableTwinBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval]
    change accessValid (s.getReg .x21 + ((s.getReg .x12 <<< 1) + s.getReg .x12) <<< 3 + 16#64) 8 = true
    rw [cell]
    exact accessValid_of_align8 (by omega) (by omega)
  · rw [SymState.toState_pc]
    simp only [usableTwinBlock.res,E.eval,BinOp.eval]
    change (if s.getMem (s.getReg .x21 + ((s.getReg .x12 <<< 1) + s.getReg .x12) <<< 3 + 16#64) >>> 48 != 0#64
      then 4084#64 else 4124#64) + (pc+12-4096#64) = _
    rw [cell]
    by_cases h : fld 48 s eb j = 0
    · simp only [if_pos h, mark.mpr h, bne_self_eq_false, Bool.false_eq_true, if_false]
      exact (bv_reloc_pc0 (pc+12) 28).trans (BitVec.add_assoc pc 12 28)
    · have h' := mt mark.mp h
      simpa [h,h'] using (bv_reloc_off pc 12 4084 0 rfl).trans (BitVec.add_zero pc)
  · exact ptr

private theorem usable_link (hc : CodeAt image pc usableLinkCode) (s : MachineState) (hp : s.pc = pc)
    {e j head : Nat} (al : e%8 = 0) (ab : e+24 ≤ MEMORY_BYTES)
    (ptr : s.getReg .x6 = BitVec.ofNat 64 e) (idx : s.getReg .x12 = BitVec.ofNat 64 j)
    (hd : s.getReg .x24 = BitVec.ofNat 64 head) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = pc+8 ∧ t.getReg .x24 = BitVec.ofNat 64 (j+1) ∧
      RegsPreserved [.x24] s t ∧
      ∀ p, t.getMem p = if p = BitVec.ofNat 64 (e+16)
        then replaceWord32 (s.getMem p) 1 (BitVec.ofNat 32 head) else s.getMem p := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have off : s.getReg .x6 + 20#64 = BitVec.ofNat 64 (e+20) := by rw [ptr,bv_ofNat_add]
  refine ⟨_,symRun_reloc usableLinkBlock rfl hc s hp ?_,bv_reloc_pc0 pc 8,?_,
    SymState.regsPreserved rfl s _,?_⟩
  · simp only [Result.obligs,usableLinkBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    rw [off,ptr,bv_ofNat_toNat_of_lt (by omega)]
    refine ⟨al,?_⟩
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  · change s.getReg .x12 + 1#64 = _
    rw [idx,bv_ofNat_add]
  · intro p
    simp only [SymState.toState_getMem,usableLinkBlock.res,memEval,Addr.eval,E.eval,ptr,
      bv_ofNat_add,hd]
    simp only [BinOp.eval,StoreKind.merge,bv_ofNat_add]
    split <;> rename_i eq
    · subst p
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp
    · rfl

private theorem usable_emit (hc : CodeAt image (pc+48) usableEmitCode) (s : MachineState)
    (hp : s.pc = pc+48) {a j : Nat} (al : a%2 = 0) (ab : a+2 ≤ MEMORY_BYTES)
    (ptr : s.getReg .x20 = BitVec.ofNat 64 a) (idx : s.getReg .x24 = BitVec.ofNat 64 (j+1)) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = pc ∧ t.getReg .x20 = BitVec.ofNat 64 (a+2) ∧
      RegsPreserved [.x20] s t ∧ ∀ p,
      t.getMem p = (s.setHalfword (BitVec.ofNat 64 a) (BitVec.ofNat 16 (j+1))).getMem p := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have ca : CodeAt image (pc+52) (usableEmitCode.drop 1) := by
    have h := CodeAt.sub hc 1 2 (by decide)
    rw [BitVec.add_assoc] at h
    exact h
  have fetch' : fetch image s = some (.base (.SH .x20 .x24 0)) :=
    (CodeAt.fetch_at hc 0 0x018a1023#32 rfl s (by simpa using hp)).trans rfl
  have hv : accessValid (BitVec.ofNat 64 a) 2 = true := by
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  let u := (s.setHalfword (BitVec.ofNat 64 a) (BitVec.ofNat 16 (j+1))).setPC (pc+52)
  have st : ordinaryStep s (.base (.SH .x20 .x24 0)) = some u := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,ptr,hv,u,hp,idx,BitVec.add_assoc,
      show signExtend12 0#12 = 0#64 by rfl]
  have run : Steps image s 1 1 u := Steps.step fetch' st (Steps.refl _)
  let t := usableAdvanceBlock.res.st.toState u (usableAdvanceBlock.res.pc.eval u + (pc+52-4096#64))
  have step : Steps image u 2 2 t := symRun_reloc usableAdvanceBlock rfl ca u rfl trivial
  have pt : t.pc = pc := (bv_reloc_off pc 52 4044 0 rfl).trans (BitVec.add_zero pc)
  have regs : RegsPreserved [.x20] u t := SymState.regsPreserved rfl u _
  refine ⟨t,run.trans step,pt,?_,fun r hr => (regs r hr).trans rfl,fun _ => rfl⟩
  change s.getReg .x20 + 2#64 = _
  rw [ptr,bv_ofNat_add]

private theorem halfword_replace (w : Word) (v : BitVec 16) {p q : Nat}
    (hp : p < 4) (hq : q < 4) :
    extractHalfword (replaceHalfword w p v) q = if p = q then v else extractHalfword w q := by
  ext k (hk : k < 16)
  have lim : q * 16 + k < 64 := by omega
  have mask (i : Nat) : (0xffff#64 : Word).getLsbD i = decide (i < 16) := by
    change ((BitVec.allOnes 16).setWidth 64).getLsbD i = decide (i < 16)
    rw [BitVec.getLsbD_setWidth,BitVec.getLsbD_allOnes]
    by_cases h : i < 16
    · simp [h,show i < 64 by omega]
    · simp [h]
  by_cases h : p = q
  · subst p
    have eq : q * 16 + k - q * 16 = k := by omega
    simp [replaceHalfword,extractHalfword,BitVec.truncate,BitVec.zeroExtend,
      hk,lim,eq,mask,show k < 64 by omega]
  · have far : q*16+k < p*16 ∨ 16 ≤ q*16+k-p*16 := by omega
    rcases far with below | above
    · simp [replaceHalfword,extractHalfword,BitVec.truncate,BitVec.zeroExtend,h,lim,below]
    · have h' : ¬ q*16+k-p*16 < 16 := by omega
      have maskFalse : (0xffff#64 : Word).getLsbD (q*16+k-p*16) = false := by simp [mask,h']
      simp [replaceHalfword,extractHalfword,BitVec.truncate,BitVec.zeroExtend,h,lim,
        BitVec.getLsbD_of_ge v _ above,← BitVec.getLsbD_eq_getElem,maskFalse]

private theorem usable_halfword (s : MachineState) (a i j : Nat) (al : a%8 = 0)
    (bound : a+2*i+2 ≤ MEMORY_BYTES) (bound' : a+2*j+2 ≤ MEMORY_BYTES) (v : BitVec 16) :
    ((s.setHalfword (BitVec.ofNat 64 (a+2*i)) v).getHalfword (BitVec.ofNat 64 (a+2*j))) =
      if i = j then v else s.getHalfword (BitVec.ofNat 64 (a+2*j)) := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have pos (k : Nat) (hb : a+2*k+2 ≤ MEMORY_BYTES) :
      alignToDword (BitVec.ofNat 64 (a+2*k)) = BitVec.ofNat 64 (a+8*(k/4)) ∧
        byteOffset (BitVec.ofNat 64 (a+2*k)) / 2 = k%4 := by
    have eq : a+2*k = a+8*(k/4)+2*(k%4) := by omega
    obtain ⟨h₁,h₂⟩ := batch_aligned (a+8*(k/4)) (2*(k%4)) (by omega) (by omega) (by omega)
    rw [eq]
    exact ⟨h₁,by rw [h₂]; omega⟩
  obtain ⟨ai,oi⟩ := pos i bound
  obtain ⟨aj,oj⟩ := pos j bound'
  have eq (h : i/4 = j/4) : i%4 = j%4 ↔ i = j := by omega
  by_cases h : i/4 = j/4
  · rw [MachineState.setHalfword,MachineState.getHalfword,ai,aj,oi,oj,h,
      MachineState.getMem_setMem_eq,halfword_replace _ _ (Nat.mod_lt _ (by decide))
        (Nat.mod_lt _ (by decide))]
    by_cases ij : i = j
    · rw [if_pos ij,if_pos ((eq h).mpr ij)]
    · rw [if_neg ij,if_neg ((eq h).not.mpr ij),MachineState.getHalfword,aj,oj]
  · have ne : BitVec.ofNat 64 (a+8*(j/4)) ≠ BitVec.ofNat 64 (a+8*(i/4)) := by
      intro e
      rw [← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)] at e
      omega
    rw [if_neg (show i ≠ j by omega),MachineState.setHalfword,MachineState.getHalfword,ai,aj,
      MachineState.getMem_setMem_ne ne]
    simp only [MachineState.getHalfword,aj]


structure UsableLayout (src out eb n entries : Nat) : Prop where
  srcAlign : src%8 = 0
  outAlign : out%8 = 0
  entryAlign : eb%8 = 0
  srcBound : src+8*n ≤ MEMORY_BYTES
  outBound : out+2*n+8 ≤ MEMORY_BYTES
  entryBound : eb+24*entries ≤ MEMORY_BYTES
  srcEntry : src+8*n ≤ eb ∨ eb+24*entries ≤ src
  srcOut : src+8*n ≤ out ∨ out+2*n+8 ≤ src
  outEntry : out+2*n+8 ≤ eb ∨ eb+24*entries ≤ out

private def usableFrame (out eb n entries : Nat) : List (Nat × Nat) :=
  [(out,out+2*n+8),(eb,eb+24*entries)]

private def usableClob : List Reg := [.x6,.x7,.x12,.x20,.x22,.x24]

private theorem usable_outside {s t : MachineState} {out eb n entries a : Nat}
    (mem : MemEqOutside (usableFrame out eb n entries) s t)
    (bound : a ≤ MEMORY_BYTES)
    (aOut : a < out ∨ out+2*n+8 ≤ a) (aEntry : a < eb ∨ eb+24*entries ≤ a) :
    t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  apply mem
  rw [bv_ofNat_toNat_of_lt (by omega)]
  simpa only [usableFrame,List.forall_mem_cons,List.not_mem_nil,false_implies,and_true,Prod.fst,Prod.snd] using And.intro aOut (And.intro aEntry (show ∀ x : Nat × Nat, True from fun _ => trivial))

private theorem usable_mark (es : List PEnt) {j : Nat} (hj : j < es.length) :
    ((es.map PEnt.v).count (es.getD j default).v == 1) = true ↔ ¬ Twin es j := by
  have pos : 0 < (es.map PEnt.v).count (es.getD j default).v := List.count_pos_iff.mpr
    (List.mem_map.mpr ⟨es.getD j default,getD_mem hj,rfl⟩)
  rw [beq_iff_eq]
  unfold Twin
  omega

private theorem usable_cons (es : List PEnt) {j : Nat} (hj : j < es.length)
    (L : List Nat) [Decidable (Twin es j)] :
    loneP es (j :: L) = if Twin es j then loneP es L else j :: loneP es L := by
  by_cases h : Twin es j
  · have hc : ((es.map PEnt.v).count (es.getD j default).v == 1) = false :=
      Bool.eq_false_iff.mpr fun hc => (usable_mark es hj).mp hc h
    rw [if_pos h,loneP,List.filter_cons]
    change (if ((es.map PEnt.v).count (es.getD j default).v == 1) then _ else _) = _
    rw [hc]
    rfl
  · rw [if_neg h,loneP,List.filter_cons]
    rw [(usable_mark es hj).mpr h]
    rfl

private theorem usable_store {src out eb n : Nat} {es : List PEnt}
    (g : UsableLayout src out eb n es.length) {s u t : MachineState} {j : Nat} (hj : j < es.length)
    (done : List Nat) (room : done.length < n)
    (small : j+1 < 65536) (head : hd1 done < 65536) (fresh : j ∉ done)
    (valid : ∀ k ∈ done, k < es.length) (mark : fld 48 s eb j = 0)
    (links : Chain 32 s eb done)
    (packed : ∀ i < done.length,
      (s.getHalfword (BitVec.ofNat 64 (out+2*i))).toNat = done.reverse.getD i 0+1)
    (linkMem : ∀ p, u.getMem p = if p = BitVec.ofNat 64 (eb+24*j+16)
      then replaceWord32 (s.getMem p) 1 (BitVec.ofNat 32 (hd1 done)) else s.getMem p)
    (emitMem : ∀ p, t.getMem p =
      (u.setHalfword (BitVec.ofNat 64 (out+2*done.length)) (BitVec.ofNat 16 (j+1))).getMem p) :
    MemEqOutside (usableFrame out eb n es.length) s t ∧ Payload s t eb es.length ∧
      (∀ k < es.length, fld 48 t eb k = fld 48 s eb k) ∧ Chain 32 t eb (j :: done) ∧
      ∀ i < (j :: done).length,
        (t.getHalfword (BitVec.ofNat 64 (out+2*i))).toNat = (j :: done).reverse.getD i 0+1 := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have ob := g.outBound
  have ebnd := g.entryBound
  have loc : out+2*done.length = out+8*(done.length/4)+2*(done.length%4) := by omega
  have al : alignToDword (BitVec.ofNat 64 (out+2*done.length)) =
      BitVec.ofNat 64 (out+8*(done.length/4)) := by
    conv_lhs => rw [loc]
    exact (batch_aligned _ _ (by have := g.outAlign; omega) (by omega) (by omega)).1
  have outsideOut (d : Nat) (lo : eb ≤ d) (hi : d < eb+24*es.length) :
      t.getMem (BitVec.ofNat 64 d) = u.getMem (BitVec.ofNat 64 d) := by
    rw [emitMem,MachineState.setHalfword,al,MachineState.getMem_setMem_ne]
    intro eq
    rw [← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)] at eq
    rcases g.outEntry with h | h <;> omega
  have unchanged (d : Nat) (lo : eb ≤ d) (hi : d < eb+24*es.length) (ne : d ≠ eb+24*j+16) :
      t.getMem (BitVec.ofNat 64 d) = s.getMem (BitVec.ofNat 64 d) := by
    rw [outsideOut d lo hi,linkMem,if_neg]
    intro eq
    rw [← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)] at eq
    exact ne eq
  have atEntry : lw t eb j = lw s eb j % 2^32 + 2^32 * hd1 done := by
    unfold lw
    rw [outsideOut _ (by omega) (by omega),linkMem,if_pos rfl,batch_upper,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show hd1 done < 2^32 by omega)]
  have other {k : Nat} (hk : k < es.length) (ne : k ≠ j) : lw t eb k = lw s eb k := by
    unfold lw
    rw [unchanged _ (by omega) (by omega) (by omega)]
  have sameMark (k : Nat) (hk : k < es.length) : fld 48 t eb k = fld 48 s eb k := by
    by_cases h : k = j
    · subst k
      rw [mark]
      unfold fld
      rw [atEntry]
      omega
    · unfold fld; rw [other hk h]
  have frame : MemEqOutside (usableFrame out eb n es.length) s t := by
    intro p hp
    have ho := hp (out,out+2*n+8) (by simp [usableFrame])
    have he := hp (eb,eb+24*es.length) (by simp [usableFrame])
    dsimp only at ho he
    rw [emitMem,MachineState.setHalfword,al,MachineState.getMem_setMem_ne,linkMem,if_neg]
    · intro eq
      rw [eq,bv_ofNat_toNat_of_lt (by omega)] at he
      omega
    · intro eq
      rw [eq,bv_ofNat_toNat_of_lt (by omega)] at ho
      omega
  have keep : Payload s t eb es.length := by
    intro k hk
    refine ⟨unchanged _ (by omega) (by omega) (by omega),
      unchanged _ (by omega) (by omega) (by omega),?_,?_⟩
    · by_cases eq : k = j
      · subst k; rw [atEntry]; omega
      · rw [other hk eq]
    · rw [sameMark k hk]
      exact id
  have arr (i : Nat) (hi : i ≤ done.length) :
      t.getHalfword (BitVec.ofNat 64 (out+2*i)) =
        if done.length = i then BitVec.ofNat 16 (j+1) else s.getHalfword (BitVec.ofNat 64 (out+2*i)) := by
    simp only [MachineState.getHalfword,emitMem]
    change (u.setHalfword (BitVec.ofNat 64 (out+2*done.length)) (BitVec.ofNat 16 (j+1))).getHalfword _ = _
    rw [usable_halfword _ _ _ _ g.outAlign (by omega) (by omega)]
    split
    · rfl
    · unfold MachineState.getHalfword
      have eq : out+2*i = out+8*(i/4)+2*(i%4) := by omega
      have al' : alignToDword (BitVec.ofNat 64 (out+2*i)) = BitVec.ofNat 64 (out+8*(i/4)) := by
        conv_lhs => rw [eq]
        exact (batch_aligned _ _ (by have := g.outAlign; omega) (by omega) (by omega)).1
      rw [al',linkMem,if_neg]
      intro e'
      rw [← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)] at e'
      rcases g.outEntry with h | h <;> omega
  refine ⟨frame,keep,sameMark,?_,?_⟩
  · refine ⟨?_,Chain.congr (fun k hk => ?_) links⟩
    · unfold fld; rw [atEntry]; omega
    · unfold fld
      rw [other (valid k hk) (fun eq => fresh (eq ▸ hk))]
  · intro i hi
    have hi' : i ≤ done.length := by simpa using hi
    rw [arr i hi',List.reverse_cons]
    by_cases eq : done.length = i
    · subst i
      have q := List.getD_append_right done.reverse [j] 0 done.length (by simp)
      rw [if_pos rfl,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,q,List.length_reverse,Nat.sub_self]
      rfl
    · have q := List.getD_append done.reverse [j] 0 i (by simpa using (show i < done.length by omega))
      rw [if_neg eq,packed i (by omega),q]


private theorem usable_prefix (hc : CodeAt image pc batchUsableCode)
    {src out eb n : Nat} {es : List PEnt} (g : UsableLayout src out eb n es.length)
    (small : es.length < 65536) (L : List Nat) (distinct : L.Nodup)
    (valid : ∀ j ∈ L, j < es.length) (s : MachineState) (hp : s.pc = pc)
    (off : Nat) (size : off+L.length ≤ n)
    (last : s.getReg .x22 = BitVec.ofNat 64 (src+8*(off+L.length)))
    (base : s.getReg .x23 = BitVec.ofNat 64 src) (slab : s.getReg .x21 = BitVec.ofNat 64 eb)
    (dst : s.getReg .x20 = BitVec.ofNat 64 out) (empty : s.getReg .x24 = 0)
    (indices : ∀ k (hk : k < L.length),
      s.getMem (BitVec.ofNat 64 (src+8*(off+k))) = BitVec.ofNat 64 L[k])
    (marks : ∀ j < es.length, fld 48 s eb j = 0 ↔ ¬ Twin es j) :
    let U := loneP es L
    ∃ t c, Steps image s c c t ∧ c = 10*L.length+5*U.length ∧ t.pc = pc ∧
      t.getReg .x22 = BitVec.ofNat 64 (src+8*off) ∧ t.getReg .x24 = BitVec.ofNat 64 (hd1 U) ∧
      t.getReg .x20 = BitVec.ofNat 64 (out+2*U.length) ∧ RegsPreserved usableClob s t ∧
      MemEqOutside (usableFrame out eb n es.length) s t ∧ Payload s t eb es.length ∧
      (∀ j < es.length, fld 48 t eb j = fld 48 s eb j) ∧ Chain 32 t eb U ∧
      ∀ i < U.length, (t.getHalfword (BitVec.ofNat 64 (out+2*i))).toNat = U.reverse.getD i 0+1 := by
  classical
  have hm : MEMORY_BYTES = 2^24 := rfl
  have srcB := g.srcBound
  have outB := g.outBound
  have entryB := g.entryBound
  have cg : CodeAt image pc usableGateCode := by
    have h := CodeAt.sub hc 0 1 (by decide)
    rwa [show pc + BitVec.ofNat 64 (4 * 0) = pc from BitVec.add_zero pc] at h
  have cr : CodeAt image (pc+4) usableReadCode := CodeAt.sub hc 1 2 (by decide)
  have ct : CodeAt image (pc+12) usableTwinCode := CodeAt.sub hc 3 7 (by decide)
  have cl : CodeAt image (pc+40) usableLinkCode := CodeAt.sub hc 10 2 (by decide)
  have ce : CodeAt image (pc+48) usableEmitCode := CodeAt.sub hc 12 3 (by decide)
  induction L generalizing off with
  | nil =>
    simp only [loneP,List.filter_nil,List.length_nil,Nat.add_zero,Nat.mul_zero,hd1] at last ⊢
    exact ⟨s,0,Steps.refl _,rfl,hp,last,empty,dst,RegsPreserved.refl _ _,
      MemEqOutside.refl _ _,payload_of_mem (fun _ _ _ => rfl),fun _ _ => rfl,trivial,
      fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | cons j L ih =>
    have hj := valid j (by simp)
    have validL (k : Nat) (hk : k ∈ L) := valid k (List.mem_cons_of_mem _ hk)
    have d := List.nodup_cons.mp distinct
    have eq (k : Nat) : src+8*(off+1+k) = src+8*(off+(k+1)) := by omega
    obtain ⟨u,c,run,bill,pu,u22,u24,u20,gu,mu,eu,marksU,chain,arr⟩ := ih d.2 validL (off+1)
      (by simp only [List.length_cons] at size; omega)
      (by rw [last]; congr 1; simp only [List.length_cons]; omega)
      (fun k hk => by
        rw [eq]
        exact indices (k+1) (by simpa using hk))
    let U := loneP es L
    have ulen : U.length ≤ L.length := List.length_filter_le _ _
    have memU (k : Nat) (hk : k ∈ U) : k ∈ L := List.mem_of_mem_filter hk
    have srcMem : u.getMem (BitVec.ofNat 64 (src+8*off)) = BitVec.ofNat 64 j := by
      have offlt : off < n := by simp only [List.length_cons] at size; omega
      rw [usable_outside mu (by omega)
        (by rcases g.srcOut with h | h <;> omega)
        (by rcases g.srcEntry with h | h <;> omega)]
      have h := indices 0 (by simp)
      rw [Nat.add_zero] at h
      exact h
    have neq : u.getReg .x22 ≠ u.getReg .x23 := by
      intro e
      rw [u22,gu _ (by decide),base,← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega),
        bv_ofNat_toNat_of_lt (by omega)] at e
      omega
    obtain ⟨v,gate,pv,gv,mv⟩ := usable_gate cg u pu
    rw [if_neg neq] at pv
    obtain ⟨w,read,pw,w22,w12,gw,mw⟩ := usable_read cr v pv
      (a := src+8*off) (by have := g.srcAlign; omega) (by simp only [List.length_cons] at size; omega)
      (by rw [gv _ (by decide),u22]; congr 1)
    rw [mv,srcMem] at w12
    rw [BitVec.add_assoc] at pw
    obtain ⟨z,twin,pz,z6,gz,mz⟩ := usable_twin ct w pw g.entryAlign (by omega)
      (by rw [gw _ (by decide),gv _ (by decide),gu _ (by decide),slab]) w12
    have r : RegsPreserved usableClob u z :=
      (gv.trans gw (c := usableClob) (by decide) (by decide)).trans gz (by decide) (by decide)
    have mz' (p : Word) : z.getMem p = u.getMem p := (mz p).trans ((mw p).trans (mv p))
    have z22 := (gz .x22 (by decide)).trans w22
    have z20 : z.getReg .x20 = BitVec.ofNat 64 (out+2*U.length) := by
      rw [gz _ (by decide),gw _ (by decide),gv _ (by decide),u20]
    have z24 : z.getReg .x24 = BitVec.ofNat 64 (hd1 U) := by
      rw [gz _ (by decide),gw _ (by decide),gv _ (by decide),u24]
    have cost := ((run.trans gate).trans read).trans twin
    have mw' (k : Nat) (hk : k < es.length) : fld 48 w eb k = fld 48 s eb k := by
      unfold fld lw
      rw [mw,mv]
      exact marksU k hk
    have markZ (k : Nat) (hk : k < es.length) : fld 48 z eb k = fld 48 s eb k := by
      unfold fld lw
      rw [mz]
      exact mw' k hk
    have payloadZ : Payload s z eb es.length := eu.trans (payload_of_mem (fun p _ _ => mz' _))
    have chainZ : Chain 32 z eb U := Chain.congr (fun _ _ => by unfold fld lw; rw [mz']) chain
    have arrZ (i : Nat) (hi : i < U.length) :
        (z.getHalfword (BitVec.ofNat 64 (out+2*i))).toNat = U.reverse.getD i 0+1 := by
      simpa only [MachineState.getHalfword,mz'] using arr i hi
    have frameZ : MemEqOutside (usableFrame out eb n es.length) s z :=
      mu.trans (fun p _ => mz' p)
    rw [usable_cons es hj L]
    by_cases h : Twin es j
    · rw [if_pos h]
      rw [if_neg (fun zero => (marks j hj).mp ((mw' j hj).symm.trans zero) h)] at pz
      refine ⟨z,_,cost,?_,pz,z22,z24,z20,gu.trans r (by decide) (by decide),
        frameZ,payloadZ,markZ,chainZ,arrZ⟩
      simp only [List.length_cons]
      omega
    · have zero := (marks j hj).mpr h
      rw [if_neg h]
      rw [if_pos ((mw' j hj).trans zero)] at pz
      have z12 : z.getReg .x12 = BitVec.ofNat 64 j := (gz _ (by decide)).trans w12
      obtain ⟨v',link,pv',v24,gv',mv'⟩ := usable_link cl z pz
        (by have := g.entryAlign; omega) (by omega) z6 z12 z24
      rw [BitVec.add_assoc] at pv'
      obtain ⟨t,emit,pt,t20,gt,mt⟩ := usable_emit ce v' pv'
        (by have := g.outAlign; omega) (by simp only [List.length_cons] at size; omega)
        ((gv' _ (by decide)).trans z20) v24
      have hroom : U.length < n := by simp only [List.length_cons] at size; omega
      have hhead : hd1 U < 65536 := by
        cases e : U with
        | nil => decide
        | cons a as =>
          have ha := validL a (memU a (by simp [e]))
          simp only [hd1]
          omega
      obtain ⟨frame,pay,marksT,links,array⟩ := usable_store g hj U hroom (by omega) hhead
        (fun m => d.1 (memU j m)) (fun k hk => validL k (memU k hk))
        ((markZ j hj).trans zero) chainZ arrZ mv' mt
      have rg : RegsPreserved usableClob s t :=
        (gu.trans r (c := usableClob) (by decide) (by decide)).trans (gv'.trans gt (c := usableClob) (by decide) (by decide))
          (by decide) (by decide)
      refine ⟨t,_,(cost.trans link).trans emit,?_,pt,?_,?_,?_,rg,frameZ.trans frame,
        payloadZ.trans pay,fun k hk => (marksT k hk).trans (markZ k hk),links,array⟩
      · simp only [List.length_cons]
        omega
      · rw [gt _ (by decide),gv' _ (by decide),z22]
      · rw [gt _ (by decide),v24]; rfl
      · rw [t20,List.length_cons]; congr 1

theorem batch_usable_run (hc : CodeAt image pc batchUsableCode)
    {src out eb : Nat} {es : List PEnt} (L : List Nat) (g : UsableLayout src out eb L.length es.length)
    (small : es.length < 65536) (distinct : L.Nodup) (valid : ∀ j ∈ L, j < es.length)
    (s : MachineState) (hp : s.pc = pc) (last : s.getReg .x22 = BitVec.ofNat 64 (src+8*L.length))
    (base : s.getReg .x23 = BitVec.ofNat 64 src) (slab : s.getReg .x21 = BitVec.ofNat 64 eb)
    (dst : s.getReg .x20 = BitVec.ofNat 64 out) (empty : s.getReg .x24 = 0)
    (indices : ∀ k (hk : k < L.length),
      s.getMem (BitVec.ofNat 64 (src+8*k)) = BitVec.ofNat 64 L[k])
    (marks : ∀ j < es.length, fld 48 s eb j = 0 ↔ ¬ Twin es j) :
    let U := loneP es L
    ∃ t, Steps image s (10*L.length+5*U.length+1) (10*L.length+5*U.length+1) t ∧
      t.pc = pc+60 ∧ t.getReg .x22 = BitVec.ofNat 64 src ∧ t.getReg .x24 = BitVec.ofNat 64 (hd1 U) ∧
      t.getReg .x20 = BitVec.ofNat 64 (out+2*U.length) ∧
      RegsPreserved [.x6,.x7,.x12,.x20,.x22,.x24] s t ∧
      MemEqOutside [(out,out+2*L.length+8),(eb,eb+24*es.length)] s t ∧ Payload s t eb es.length ∧
      (∀ j ∈ U, fld 48 t eb j = 0) ∧ Chain 32 t eb U ∧
      ∀ i < U.length, (t.getHalfword (BitVec.ofNat 64 (out+2*i))).toNat = U.reverse.getD i 0+1 := by
  obtain ⟨u,c,run,bill,pu,u22,u24,u20,gu,mu,eu,marksU,chain,arr⟩ :=
    usable_prefix hc g small L distinct valid s hp 0 (by simp) (by simpa) base slab dst empty
      (by simpa) marks
  have cg : CodeAt image pc usableGateCode := by
    have h := CodeAt.sub hc 0 1 (by decide)
    rwa [show pc + BitVec.ofNat 64 (4 * 0) = pc from BitVec.add_zero pc] at h
  obtain ⟨t,gate,pt,gt,mt⟩ := usable_gate cg u pu
  have eq : u.getReg .x22 = u.getReg .x23 := by
    rw [u22,gu _ (by decide),base]
    rfl
  rw [if_pos eq] at pt
  refine ⟨t,by simpa only [bill] using run.trans gate,pt,?_,(gt _ (by decide)).trans u24,
    (gt _ (by decide)).trans u20,gu.trans gt (by decide) (by decide),
    mu.trans (fun p _ => mt p),eu.trans (payload_of_mem (fun p _ _ => mt _)),?_,
    Chain.congr (fun _ _ => by unfold fld lw; rw [mt]) chain,
    fun i hi => by simpa only [MachineState.getHalfword,mt] using arr i hi⟩
  · rw [gt _ (by decide),u22]; rfl
  · intro j hj
    have mem := List.mem_filter.mp hj
    unfold fld lw
    rw [mt]
    exact (marksU j (valid j mem.1)).trans
      ((marks _ (valid j mem.1)).mpr ((usable_mark es (valid j mem.1)).mp mem.2))


private theorem batch_key_eq {s : MachineState} {eb : Nat} {es : List PEnt}
    (ents : EntsAt s eb es) {i j : Nat} (hi : i < es.length) (hj : j < es.length) :
    keyAt s eb i = keyAt s eb j ↔ (es.getD i default).v = (es.getD j default).v := by
  obtain ⟨⟨a,b,c⟩,_⟩ := ents i hi
  obtain ⟨⟨a',b',c'⟩,_⟩ := ents j hj
  unfold keyAt
  rw [a,b,a',b']
  constructor
  · intro eq
    have := (nodeLo1 (es.getD i default).v).isLt
    have := (nodeLo1 (es.getD j default).v).isLt
    exact ShrincsGolfCandidate.S2795.node_eq_of_parts (BitVec.eq_of_toNat_eq (by omega)) (BitVec.eq_of_toNat_eq (by omega)) (c.trans c'.symm)
  · intro eq
    rw [eq]

private theorem batch_dup {s : MachineState} {eb : Nat} {es : List PEnt} (ents : EntsAt s eb es)
    {j : Nat} (hj : j < es.length) :
    Dup (keyAt s eb) es.length j ↔ Twin es j := by
  have eq (i : Nat) (hi : i < (es.map PEnt.v).length) (k : Nat) (hk : k < (es.map PEnt.v).length) :
      keyAt s eb i = keyAt s eb k ↔ (es.map PEnt.v)[i] = (es.map PEnt.v)[k] := by
    simp only [List.getElem_map]
    rw [← List.getD_eq_getElem es default (by simpa using hi),
      ← List.getD_eq_getElem es default (by simpa using hk)]
    exact batch_key_eq ents (by simpa using hi) (by simpa using hk)
  have hj' : j < (es.map PEnt.v).length := by simpa using hj
  have he : (es.map PEnt.v)[j] = (es.getD j default).v := by
    rw [List.getElem_map,List.getD_eq_getElem es default hj]
  have h : Dup (keyAt s eb) es.length j ↔ (es.map PEnt.v).count (es.getD j default).v ≠ 1 := by
    simpa only [List.length_map,he] using (dup_iff_count (key := keyAt s eb) eq hj')
  have pos : 0 < (es.map PEnt.v).count (es.getD j default).v := List.count_pos_iff.mpr
    (List.mem_map.mpr ⟨es.getD j default,getD_mem hj,rfl⟩)
  rw [h]
  unfold Twin
  omega

open Classical ShrincsGolfCandidate.S2795.Machine.Specs in
theorem batch_sort_run (hc : CodeAt image pc CODE_sort) {s : MachineState}
    {a c eb : Nat} {es : List PEnt} (g : Geo a c eb es.length) (hp : s.pc = pc)
    (n : s.getReg .x25 = BitVec.ofNat 64 es.length)
    (tmpA : s.getReg .x10 = BitVec.ofNat 64 a) (tmpC : s.getReg .x11 = BitVec.ofNat 64 c)
    (slab : s.getReg .x13 = BitVec.ofNat 64 eb) (flag : s.getReg .x17 = 0)
    (ents : EntsAt s eb es) (marks : ∀ j < es.length, ¬ Twin es j → fld 48 s eb j = 0) :
    ∃ t k, k ≤ Nat.clog 2 es.length * (16 * es.length + 21) + 36 * es.length + 3 ∧
      Steps image s k k t ∧
      t.getReg .x17 = (if ∃ j < es.length, Twin es j then 1#64 else 0#64) ∧
      EntsAt t eb es ∧ (∀ j < es.length, fld 48 t eb j = 0 ↔ ¬ Twin es j) ∧
      Ret s t leafClob [(a,a+8*es.length),(c,c+8*es.length),(eb,eb+24*es.length)] := by
  classical
  obtain ⟨t,k,cycles,run,tw,changed,ret⟩ := sort_spec hc g hp n tmpA tmpC slab flag
  have et : (∃ j < es.length, Dup (keyAt s eb) es.length j) ↔ ∃ j < es.length, Twin es j :=
    ⟨fun ⟨j,hj,h⟩ => ⟨j,hj,(batch_dup ents hj).mp h⟩,fun ⟨j,hj,h⟩ => ⟨j,hj,(batch_dup ents hj).mpr h⟩⟩
  have flag' : t.getReg .x17 = (if ∃ j < es.length, Twin es j then 1#64 else 0#64) := by
    by_cases h : ∃ j < es.length, Twin es j
    · simpa only [if_pos h,if_pos (et.mpr h)] using tw
    · simpa only [if_neg h,if_neg (et.not.mpr h)] using tw
  have fields (j : Nat) (hj : j < es.length) :
      lw t eb j % 2^32 = lw s eb j % 2^32 ∧ (fld 48 t eb j = 0 ↔ ¬ Twin es j) := by
    have h := (changed j hj).2.2
    by_cases twin : Twin es j
    · have h' : lw t eb j = (lw s eb j ||| 2^48) := by
        unfold lw
        rw [h,if_pos ((batch_dup ents hj).mpr twin),BitVec.toNat_or]
        rfl
      refine ⟨?_,⟨?_,fun no => absurd twin no⟩⟩
      · rw [h',Nat.or_mod_two_pow]
        simp
      · intro mark
        unfold fld at mark
        have lo : 2^48 ≤ lw t eb j := by rw [h']; exact Nat.right_le_or
        have hi : lw t eb j < 2^64 := (t.getMem (BitVec.ofNat 64 (eb+24*j+16))).isLt
        omega
    · have h' : lw t eb j = lw s eb j := by
        unfold lw
        rw [h,if_neg (mt (batch_dup ents hj).mp twin),BitVec.or_zero]
      exact ⟨by rw [h'],⟨fun _ => twin,fun _ => by unfold fld; rw [h']; exact marks j hj twin⟩⟩
  refine ⟨t,k,cycles,run,flag',?_,fun j hj => (fields j hj).2,ret⟩
  intro j hj
  obtain ⟨lo,hi,rest⟩ := changed j hj
  simpa only [EntAt,Val,lo,hi,(fields j hj).1] using ents j hj


open Classical ShrincsGolfCandidate.S2795.Machine.Specs in
theorem batch_sort_usable_run {scan : Word} (sortCode : CodeAt image pc CODE_sort)
    (scanCode : CodeAt image scan batchUsableCode) {s : MachineState}
    {a c src out eb : Nat} {es : List PEnt} (L : List Nat)
    (sortLayout : Geo a c eb es.length) (scanLayout : UsableLayout src out eb L.length es.length)
    (srcA : src+8*L.length ≤ a ∨ a+8*es.length ≤ src)
    (srcC : src+8*L.length ≤ c ∨ c+8*es.length ≤ src)
    (small : es.length < 65536) (distinct : L.Nodup) (valid : ∀ j ∈ L, j < es.length)
    (hp : s.pc = pc) (returnPC : s.getReg .x1 &&& ~~~1#64 = scan)
    (n : s.getReg .x25 = BitVec.ofNat 64 es.length)
    (tmpA : s.getReg .x10 = BitVec.ofNat 64 a) (tmpC : s.getReg .x11 = BitVec.ofNat 64 c)
    (sortSlab : s.getReg .x13 = BitVec.ofNat 64 eb) (flag : s.getReg .x17 = 0)
    (ents : EntsAt s eb es) (marks : ∀ j < es.length, ¬ Twin es j → fld 48 s eb j = 0)
    (last : s.getReg .x22 = BitVec.ofNat 64 (src+8*L.length))
    (base : s.getReg .x23 = BitVec.ofNat 64 src) (slab : s.getReg .x21 = BitVec.ofNat 64 eb)
    (dst : s.getReg .x20 = BitVec.ofNat 64 out) (empty : s.getReg .x24 = 0)
    (indices : ∀ k (hk : k < L.length),
      s.getMem (BitVec.ofNat 64 (src+8*k)) = BitVec.ofNat 64 L[k]) :
    let U := loneP es L
    ∃ t k, Steps image s k k t ∧
      k ≤ Nat.clog 2 es.length * (16 * es.length + 21) + 36 * es.length + 4 +
        10 * L.length + 5 * U.length ∧ t.pc = scan+60 ∧
      t.getReg .x17 = (if ∃ j < es.length, Twin es j then 1#64 else 0#64) ∧
      t.getReg .x24 = BitVec.ofNat 64 (hd1 U) ∧
      t.getReg .x20 = BitVec.ofNat 64 (out+2*U.length) ∧
      EntsAt t eb es ∧ (∀ j ∈ U, fld 48 t eb j = 0) ∧ Chain 32 t eb U ∧
      RegsPreserved (leafClob ++ [.x20,.x22,.x24]) s t ∧
      MemEqOutside [(a,a+8*es.length),(c,c+8*es.length),(out,out+2*L.length+8),(eb,eb+24*es.length)] s t ∧
      ∀ i < U.length, (t.getHalfword (BitVec.ofNat 64 (out+2*i))).toNat = U.reverse.getD i 0+1 := by
  obtain ⟨u,k,cost,run,tw,ent,mark,pu,gu,mu⟩ :=
    batch_sort_run sortCode sortLayout hp n tmpA tmpC sortSlab flag ents marks
  have source (i : Nat) (hi : i < L.length) :
      u.getMem (BitVec.ofNat 64 (src+8*i)) = BitVec.ofNat 64 L[i] := by
    have hm : MEMORY_BYTES = 2^24 := rfl
    have bound := scanLayout.srcBound
    rw [mu,indices i hi]
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies]
    exact ⟨by rcases srcA with h | h <;> omega,by rcases srcC with h | h <;> omega,
      by rcases scanLayout.srcEntry with h | h <;> omega,fun _ => trivial⟩
  obtain ⟨t,run',pt,_,th,te,gt,mt,pay,upper,chain,array⟩ :=
    batch_usable_run scanCode L scanLayout small distinct valid u (pu.trans returnPC)
      ((gu _ (by decide)).trans last) ((gu _ (by decide)).trans base)
      ((gu _ (by decide)).trans slab) ((gu _ (by decide)).trans dst)
      ((gu _ (by decide)).trans empty) source mark
  have ent' : EntsAt t eb es := by
    intro j hj
    obtain ⟨lo,hi,refs,_⟩ := pay j hj
    simpa only [EntAt,Val,lo,hi,refs] using ent j hj
  refine ⟨t,_,run.trans run',by omega,pt,(gt _ (by decide)).trans tw,th,te,ent',upper,chain,
    gu.trans gt (by decide) (by decide),?_,array⟩
  apply MemEqOutside.trans (t := u)
  · apply mu.mono
    intro p hp r hr
    apply hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr ⊢
    tauto
  · apply mt.mono
    intro p hp r hr
    apply hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr ⊢
    tauto

end ShrincsGolfCandidate.S2769.Machine.Sr.Packed


namespace ShrincsGolfCandidate.S2769.Machine.Sr.Packed

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv

private def useCapCode : List (BitVec 32) := [0x020d0a63#32]
private def useEndCode : List (BitVec 32) := [0x02038863#32]
private def useCallCode : List (BitVec 32) := [0x000f80e7#32]
private def useEmitCode : List (BitVec 32) := [0x006b3023#32, 0x008b0b13#32, 0xfffd0d13#32]
private def useNextCode : List (BitVec 32) :=
  [0xfff38393#32, 0x00139793#32, 0x007787b3#32, 0x00379793#32,
    0x00f987b3#32, 0x0147d383#32, 0xfd1ff06f#32]

def batchUseCode := useCapCode ++ useEndCode ++ useCallCode ++ useEmitCode ++ useNextCode

shrincs_block useCapBlock := symRun {} useCapCode 0x1000#64 1
shrincs_block useEndBlock := symRun {} useEndCode 0x1000#64 1
shrincs_block useEmitBlock := symRun {} useEmitCode 0x1000#64 3
shrincs_block useNextBlock := symRun {} useNextCode 0x1000#64 7

variable {image : Image} {pc : Word}

private theorem use_cap (hc : CodeAt image pc useCapCode) (s : MachineState) (hp : s.pc = pc) :
    ∃ t, Steps image s 1 1 t ∧
      t.pc = (if s.getReg .x26 = 0 then pc+52 else pc+4) ∧
      RegsPreserved [] s t ∧ (∀ p, t.getMem p = s.getMem p) := by
  refine ⟨_,symRun_reloc useCapBlock rfl hc s hp trivial,?_,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩
  rw [SymState.toState_pc]
  change (if s.getReg .x26 == 0#64 then 4148#64 else 4100#64) + (pc-4096#64) = _
  by_cases h : s.getReg .x26 = 0#64
  · simpa [h] using bv_reloc_pc0 pc 52
  · simpa [h] using bv_reloc_pc0 pc 4

private theorem use_end (hc : CodeAt image (pc+4) useEndCode) (s : MachineState) (hp : s.pc = pc+4) :
    ∃ t, Steps image s 1 1 t ∧
      t.pc = (if s.getReg .x7 = 0 then pc+52 else pc+8) ∧
      RegsPreserved [] s t ∧ (∀ p, t.getMem p = s.getMem p) := by
  refine ⟨_,symRun_reloc useEndBlock rfl hc s hp trivial,?_,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩
  rw [SymState.toState_pc]
  change (if s.getReg .x7 == 0#64 then 4144#64 else 4100#64) + ((pc+4)-4096#64) = _
  by_cases h : s.getReg .x7 = 0#64
  · simp only [beq_iff_eq, h, if_true]
    exact (bv_reloc_pc0 (pc+4) 48).trans (BitVec.add_assoc ..)
  · simp only [beq_iff_eq, if_neg h, if_neg (show s.getReg .x7 ≠ 0 from h)]
    exact (bv_reloc_pc0 (pc+4) 4).trans (BitVec.add_assoc ..)

private theorem use_call (hc : CodeAt image (pc+8) useCallCode)
    (s : MachineState) (hp : s.pc = pc+8) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = s.getReg .x31 &&& ~~~1#64 ∧
      t.getReg .x1 = pc+12 ∧ RegsPreserved [.x1] s t ∧
      (∀ p, t.getMem p = s.getMem p) := by
  have hf : fetch image s = some (.base (.JALR .x1 .x31 0#12)) :=
    (CodeAt.fetch_at hc 0 0x000f80e7#32 rfl s (by simpa using hp)).trans rfl
  have hs : ordinaryStep s (.base (.JALR .x1 .x31 0#12)) =
      some ((s.setReg .x1 (s.pc+4)).setPC (s.getReg .x31 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, signExtend12]
  refine ⟨_,Steps.step hf hs (Steps.refl _),rfl,?_,?_,fun _ => rfl⟩
  · change s.pc + 4#64 = _
    rw [hp,BitVec.add_assoc]
    rfl
  · intro r hr
    exact MachineState.getReg_setReg_ne s .x1 r _ (fun h => hr (by simp [h]))

private theorem use_emit (hc : CodeAt image (pc+12) useEmitCode) (s : MachineState) (hp : s.pc = pc+12)
    {a q j : Nat} (ha : a%8 = 0) (ab : a+8 ≤ MEMORY_BYTES) (hq : 0 < q)
    (dst : s.getReg .x22 = BitVec.ofNat 64 a) (count : s.getReg .x26 = BitVec.ofNat 64 q)
    (value : s.getReg .x6 = BitVec.ofNat 64 j) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = pc+24 ∧
      t.getReg .x22 = BitVec.ofNat 64 (a+8) ∧ t.getReg .x26 = BitVec.ofNat 64 (q-1) ∧
      RegsPreserved [.x22,.x26] s t ∧ ∀ p,
      t.getMem p = if p = BitVec.ofNat 64 a then BitVec.ofNat 64 j else s.getMem p := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  refine ⟨_,symRun_reloc useEmitBlock rfl hc s hp ?_,
    (bv_reloc_pc0 (pc+12) 12).trans (BitVec.add_assoc ..),?_,?_,
    SymState.regsPreserved rfl s _,?_⟩
  · simp only [Result.obligs,useEmitBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,dst,BitVec.add_zero]
    exact accessValid_of_nat _ _ (by rwa [bv_ofNat_toNat_of_lt (by omega)]) (by rwa [bv_ofNat_toNat_of_lt (by omega)])
  · change s.getReg .x22 + 8#64 = _
    rw [dst,bv_ofNat_add]
  · change s.getReg .x26 + (-1 : Word) = _
    obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    rw [count,Nat.succ_eq_add_one,← bv_ofNat_add q 1,BitVec.add_assoc, Nat.add_sub_cancel]
    exact BitVec.add_zero _
  · intro p
    simp only [SymState.toState_getMem,useEmitBlock.res,memEval,Addr.eval,E.eval,dst,value,BitVec.add_zero]

private theorem use_next (hc : CodeAt image (pc+24) useNextCode) (s : MachineState) (hp : s.pc = pc+24)
    {eb y : Nat} (ha : eb%8 = 0) (hb : eb+24*(y+1) ≤ MEMORY_BYTES)
    (base : s.getReg .x19 = BitVec.ofNat 64 eb) (idx : s.getReg .x7 = BitVec.ofNat 64 (y+1)) :
    ∃ t, Steps image s 7 7 t ∧ t.pc = pc ∧ t.getReg .x7 = BitVec.ofNat 64 (fld 32 s eb y) ∧
      RegsPreserved [.x7,.x15] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have addr : s.getReg .x19 + ((((s.getReg .x7 + (-1 : Word)) <<< 1) +
      (s.getReg .x7 + (-1 : Word))) <<< 3) = BitVec.ofNat 64 (eb+24*y) := by
    rw [base, idx, ← bv_ofNat_add y 1]
    simp only [BitVec.add_assoc, show BitVec.ofNat 64 1 + (-1 : Word) = 0#64 from rfl, BitVec.add_zero]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  have addr' : s.getReg .x19 + (((s.getReg .x7 + 18446744073709551615#64) <<< ((1#64).toNat % 64) +
      s.getReg .x7 + 18446744073709551615#64) <<< ((3#64).toNat % 64)) = BitVec.ofNat 64 (eb+24*y) := by
    rw [BitVec.add_assoc ((s.getReg .x7 + 18446744073709551615#64) <<< ((1#64).toNat % 64))]
    exact addr
  refine ⟨_,symRun_reloc useNextBlock rfl hc s hp ?_,?_,?_,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩
  · simp only [Result.obligs,useNextBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval]
    rw [addr']
    simp only [accessValid,rangeValid,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · rw [SymState.toState_pc]
    dsimp only [useNextBlock.res,E.eval]
    exact bv_reloc_off pc 24 4072 0 rfl |>.trans (BitVec.add_zero pc)
  · simp only [SymState.toState_getReg,useNextBlock.res,RegFile.get,E.eval,BinOp.eval,addr']
    rw [bv_ofNat_add (eb+24*y) 16]
    apply BitVec.eq_of_toNat_eq
    simp [UnOp.eval,LoadKind.fromWord,extractHalfword,fld,lw,Nat.shiftRight_eq_div_pow]


theorem batch_use_dispatch (hc : CodeAt image pc batchUseCode) (s : MachineState) (hp : s.pc = pc) :
    ∃ t n, Steps image s n n t ∧ RegsPreserved [.x1] s t ∧ (∀ p, t.getMem p = s.getMem p) ∧
      if s.getReg .x26 = 0 then n = 1 ∧ t.pc = pc+52
      else if s.getReg .x7 = 0 then n = 2 ∧ t.pc = pc+52
      else n = 3 ∧ t.pc = s.getReg .x31 &&& ~~~1#64 ∧ t.getReg .x1 = pc+12 := by
  have first : CodeAt image pc useCapCode := by
    have h := CodeAt.sub hc 0 1 (by decide)
    rwa [show pc+BitVec.ofNat 64 (4*0) = pc from BitVec.add_zero pc] at h
  obtain ⟨u,run,pu,gu,mu⟩ := use_cap first s hp
  by_cases zero : s.getReg .x26 = 0
  · rw [if_pos zero] at pu
    exact ⟨u,1,run,gu.mono (by decide),mu,by rw [if_pos zero]; exact ⟨rfl,pu⟩⟩
  rw [if_neg zero] at pu
  obtain ⟨v,run',pv,gv,mv⟩ := use_end (CodeAt.sub hc 1 1 (by decide)) u pu
  rw [gu _ (by decide)] at pv
  have memory (p : Word) : v.getMem p = s.getMem p := (mv p).trans (mu p)
  by_cases empty : s.getReg .x7 = 0
  · rw [if_pos empty] at pv
    exact ⟨v,2,run.trans run',gu.trans gv (by decide) (by decide),memory,
      by rw [if_neg zero,if_pos empty]; exact ⟨rfl,pv⟩⟩
  · rw [if_neg empty] at pv
    obtain ⟨t,run'',pt,ret,gt,mt⟩ := use_call (CodeAt.sub hc 2 1 (by decide)) v pv
    have stable : RegsPreserved [] s v := gu.trans gv (by decide) (by decide)
    refine ⟨t,3,(run.trans run').trans run'',stable.trans gt (by decide) (by decide),
      fun p => (mt p).trans (memory p),?_⟩
    · rw [if_neg zero,if_neg empty]
      exact ⟨rfl,pt.trans (congrArg (· &&& ~~~1#64) (stable _ (by decide))),ret⟩

theorem batch_use_store_run (hc : CodeAt image pc batchUseCode) (s : MachineState)
    (hp : s.pc = pc+12) {dst eb q y j : Nat} {out Y : List Nat}
    (da : dst%8 = 0) (db : dst+8*(out.length+1) ≤ MEMORY_BYTES)
    (ea : eb%8 = 0) (ebound : eb+24*(y+1) ≤ MEMORY_BYTES)
    (sep : dst+8*out.length+8 ≤ eb+24*y+16 ∨ eb+24*(y+1) ≤ dst+8*out.length)
    (positive : 0 < q) (count : s.getReg .x26 = BitVec.ofNat 64 q)
    (cursor : s.getReg .x22 = BitVec.ofNat 64 (dst+8*out.length))
    (index : s.getReg .x6 = BitVec.ofNat 64 j)
    (base : s.getReg .x19 = BitVec.ofNat 64 eb) (head : s.getReg .x7 = BitVec.ofNat 64 (y+1))
    (links : Chain 32 s eb (y::Y)) (arr : Arr s dst out) :
    ∃ t, Steps image s 10 10 t ∧ t.pc = pc ∧
      t.getReg .x26 = BitVec.ofNat 64 (q-1) ∧
      t.getReg .x22 = BitVec.ofNat 64 (dst+8*(out.length+1)) ∧
      t.getReg .x7 = BitVec.ofNat 64 (hd1 Y) ∧ Arr t dst (out++[j]) ∧
      RegsPreserved [.x7,.x15,.x22,.x26] s t ∧
      MemEqOutside [(dst+8*out.length,dst+8*(out.length+1))] s t := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  obtain ⟨u,run,pu,u22,u26,gu,mu⟩ := use_emit (CodeAt.sub hc 3 3 (by decide)) s hp
    (by omega) (by omega) positive cursor count index
  obtain ⟨t,run',pt,t7,gt,mt⟩ := use_next (CodeAt.sub hc 6 7 (by decide)) u pu ea ebound
    ((gu _ (by decide)).trans base) ((gu _ (by decide)).trans head)
  have different {p z : Nat} (hp : p < 2^64) (hz : z < 2^64) (hne : p ≠ z) :
      BitVec.ofNat 64 p ≠ BitVec.ofNat 64 z := by
    intro eq
    apply hne
    simpa only [bv_ofNat_toNat_of_lt hp,bv_ofNat_toNat_of_lt hz] using congrArg BitVec.toNat eq
  have hlink : fld 32 u eb y = hd1 Y := by
    unfold fld lw
    rw [mu,if_neg (different (by omega) (by omega) (by rcases sep with h | h <;> omega))]
    exact links.1
  refine ⟨t,run.trans run',pt,(gt _ (by decide)).trans u26,?_,by rw [t7,hlink],?_,
    gu.trans gt (by decide) (by decide),?_⟩
  · rw [gt _ (by decide),u22]
    congr 1
  · apply arr_append.mpr
    constructor
    · intro i hi
      rw [mt,mu,if_neg (different (by omega) (by omega) (by omega))]
      exact arr i hi
    · apply arr_cons.mpr
      exact ⟨by rw [mt,mu,if_pos rfl], fun i hi => by simp at hi⟩
  · intro p outside
    rw [mt,mu,if_neg]
    intro eq
    subst p
    have h := outside (dst+8*out.length,dst+8*(out.length+1)) (by simp)
    rw [bv_ofNat_toNat_of_lt (by omega)] at h
    omega

theorem batch_use_split (c : Ctx) (k i m cap : Nat) (l r : PSt)
    (x : Nat) (L R : List Nat) (F es : List PEnt) (out : List Nat) :
    let Y := inResidue m r.es R ((l.at' x).toNat % m)
    useP c k i l r F ((pairsP m l r (x::L) R).take cap) es out =
      useP c k i l r F ((Y.take cap).map fun y => (x,y)) es out >>= fun z =>
        useP c k i l r F ((pairsP m l r L R).take (cap-Y.length)) z.1 z.2 := by
  dsimp only
  rw [pairsP_cons_mod, take_pairs, useP_append]


structure BatchUseAt (entry : Word) (dst eb x q : Nat) (out Y : List Nat) (s : MachineState) : Prop where
  target : s.getReg .x31 &&& ~~~1#64 = entry
  left : s.getReg .x12 = BitVec.ofNat 64 (x+1)
  right : s.getReg .x7 = BitVec.ofNat 64 (hd1 Y)
  slab : s.getReg .x19 = BitVec.ofNat 64 eb
  count : s.getReg .x26 = BitVec.ofNat 64 q
  cursor : s.getReg .x22 = BitVec.ofNat 64 (dst+8*out.length)
  chain : Chain 32 s eb Y
  array : Arr s dst out

private theorem BatchUseAt.dispatch {entry : Word} {dst eb x q : Nat} {out Y : List Nat}
    {s t : MachineState} (h : BatchUseAt entry dst eb x q out Y s) (g : RegsPreserved [.x1] s t)
    (mem : ∀ p, t.getMem p = s.getMem p) : BatchUseAt entry dst eb x q out Y t := by
  refine ⟨?_,(g _ (by decide)).trans h.left,(g _ (by decide)).trans h.right,
    (g _ (by decide)).trans h.slab,(g _ (by decide)).trans h.count,
    (g _ (by decide)).trans h.cursor,?_,fun i hi => (mem _).trans (h.array i hi)⟩
  · rw [g _ (by decide),h.target]
  · exact Chain.congr (fun _ _ => by unfold fld lw; rw [mem]) h.chain

def BatchUsePair (image : Image) (entry ret : Word) (dst eb x K : Nat)
    (c : Ctx) (k i : Nat) (l r : PSt) (F : List PEnt)
    (Parent : MachineState → List PEnt → Prop) : Prop :=
  ∀ (s : MachineState) (y q : Nat) (Y out : List Nat) (es : List PEnt),
    y < r.es.length → 0 < q → s.pc = entry → s.getReg .x1 = ret →
    BatchUseAt entry dst eb x q out (y::Y) s → Parent s es →
    Amt image s (useP c k i l r F [(x,y)] es out) K fun t z _ _ =>
      t.pc = ret ∧ Parent t z.1 ∧ BatchUseAt entry dst eb x q out (y::Y) t ∧
        ∃ j, z.2 = out++[j] ∧ t.getReg .x6 = BitVec.ofNat 64 j

def Meter (track : Bool) (calls limit : Nat) (P : Prop) : Prop :=
  if track then calls ≤ limit ∧ P else P

theorem Meter.pack {track : Bool} {calls limit : Nat} {P : Prop}
    (le : track = true → calls ≤ limit) (h : P) : Meter track calls limit P := by
  unfold Meter
  split
  · exact ⟨le ‹_›,h⟩
  · exact h

theorem Meter.unpack {track : Bool} {calls limit : Nat} {P : Prop}
    (h : Meter track calls limit P) : (track = true → calls ≤ limit) ∧ P := by
  cases track <;> simp_all [Meter]

def BatchUsePairWithin (track : Bool) (image : Image) (entry ret : Word) (dst eb x limit initial K : Nat)
    (c : Ctx) (k i : Nat) (l r : PSt) (F : List PEnt)
    (Parent : MachineState → List PEnt → Prop) : Prop :=
  ∀ (s : MachineState) (y q : Nat) (Y out : List Nat) (es : List PEnt),
    (∀ z ∈ Y, z < r.es.length) → out.length+q ≤ limit → es.length ≤ initial+out.length →
    y < r.es.length → 0 < q → s.pc = entry → s.getReg .x1 = ret →
    BatchUseAt entry dst eb x q out (y::Y) s → Parent s es →
    Amt image s (useP c k i l r F [(x,y)] es out) K fun t z _ calls =>
      Meter track calls 1 <| t.pc = ret ∧ Parent t z.1 ∧ BatchUseAt entry dst eb x q out (y::Y) t ∧
        ∃ j, z.2 = out++[j] ∧ t.getReg .x6 = BitVec.ofNat 64 j

abbrev BatchUsePairBounded (image : Image) (entry ret : Word) (dst eb x limit K : Nat)
    (c : Ctx) (k i : Nat) (l r : PSt) (F : List PEnt)
    (Parent : MachineState → List PEnt → Prop) : Prop :=
  BatchUsePairWithin false image entry ret dst eb x limit F.length K c k i l r F Parent

private theorem useSingleton_size (c : Ctx) (k i : Nat) (l r : PSt)
    (F es : List PEnt) (out : List Nat) (x y : Nat) :
    PathInv (fun z : List PEnt × List Nat => z.1.length ≤ es.length+1)
      (useP c k i l r F [(x,y)] es out) := by
  rw [useP_cons]
  split
  · apply PathInv.bind (Top.path_triv _)
    intro e _
    simp [useP,PathInv]
  · exact Nat.le_succ _

private theorem pairWithin_of_pair {entry ret : Word} {dst eb x limit initial K : Nat}
    {c : Ctx} {k i : Nat} {l r : PSt} {F : List PEnt} {Parent : MachineState → List PEnt → Prop}
    (handle : BatchUsePair image entry ret dst eb x K c k i l r F Parent) :
    BatchUsePairWithin false image entry ret dst eb x limit initial K c k i l r F Parent :=
  fun s y q Y out es _ _ _ => handle s y q Y out es

private theorem batchUseWithin (track : Bool) (hc : CodeAt image pc batchUseCode) {dst eb x K limit initial : Nat} {entry : Word}
    (c : Ctx) (k i : Nat) (l r : PSt) (F : List PEnt) (Parent : MachineState → List PEnt → Prop)
    (handle : BatchUsePairWithin track image entry (pc+12) dst eb x limit initial K c k i l r F Parent)
    (frame : ∀ (s t : MachineState) (es : List PEnt),
      RegsPreserved [.x1,.x7,.x15,.x22,.x26] s t →
      MemEqOutside [(dst,dst+8*limit)] s t → Parent s es → Parent t es)
    (da : dst%8 = 0) (ea : eb%8 = 0) (ebound : eb+24*r.es.length ≤ MEMORY_BYTES)
    (Y : List Nat) (valid : ∀ y ∈ Y, y < r.es.length)
    (q : Nat) (out : List Nat) (es : List PEnt) (s : MachineState) (hp : s.pc = pc)
    (db : dst+8*(out.length+q) ≤ MEMORY_BYTES) (within : out.length+q ≤ limit) (size : es.length ≤ initial+out.length)
    (sep : dst+8*(out.length+q) ≤ eb ∨ eb+24*r.es.length ≤ dst)
    (h : BatchUseAt entry dst eb x q out Y s) (parent : Parent s es) :
    Amt image s (useP c k i l r F ((Y.take q).map fun y => (x,y)) es out)
      ((K+13)*min q Y.length+2) fun t z _ calls =>
        Meter track calls (min q Y.length) <| t.pc = pc+52 ∧ Parent t z.1 ∧ z.2.length = out.length+min q Y.length ∧
          BatchUseAt entry dst eb x (q-min q Y.length) z.2 (Y.drop q) t := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  induction Y generalizing s es out q with
  | nil =>
    obtain ⟨t,n,run,g,mem,result⟩ := batch_use_dispatch hc s hp
    have low : n ≤ 2 ∧ t.pc = pc+52 := by
      by_cases zero : s.getReg .x26 = 0
      · simp [zero] at result
        exact ⟨by omega,result.2⟩
      · have empty : s.getReg .x7 = 0 := h.right
        rw [if_neg zero,if_pos empty] at result
        exact ⟨by omega,result.2⟩
    have post := frame s t es (g.mono (by decide)) (fun p _ => mem p) parent
    simp only [List.take_nil,List.map_nil,useP,List.length_nil,Nat.min_zero,Nat.mul_zero,
      Nat.zero_add,Nat.add_zero,Nat.sub_zero,List.drop_nil]
    have sim := Amt.steps (k1 := n) (K := 0) (Q := fun t (z : List PEnt × List Nat) _ calls =>
      Meter track calls 0 <| t.pc = pc+52 ∧ Parent t z.1 ∧ z.2.length = out.length ∧ BatchUseAt entry dst eb x q z.2 [] t)
      run le_rfl le_rfl (Amt.pure (a := (es,out)) (Meter.pack (fun _ => le_rfl) ⟨low.2,post,rfl,h.dispatch g mem⟩))
    exact sim.mono (by omega) fun _ _ _ _ _ result => result
  | cons y Y ih =>
    cases q with
    | zero =>
      obtain ⟨t,n,run,g,mem,result⟩ := batch_use_dispatch hc s hp
      simp only [h.count,show BitVec.ofNat 64 0 = 0 from rfl,if_true] at result
      have post := frame s t es (g.mono (by decide)) (fun p _ => mem p) parent
      simp only [List.take_zero,List.map_nil,useP,Nat.zero_min,Nat.mul_zero,
        Nat.zero_add,Nat.add_zero,Nat.sub_zero,List.drop_zero]
      have sim := Amt.steps (k1 := n) (K := 0) (Q := fun t (z : List PEnt × List Nat) _ calls =>
        Meter track calls 0 <| t.pc = pc+52 ∧ Parent t z.1 ∧ z.2.length = out.length ∧ BatchUseAt entry dst eb x 0 z.2 (y::Y) t)
        run le_rfl le_rfl (Amt.pure (a := (es,out)) (Meter.pack (fun _ => le_rfl) ⟨result.2,post,rfl,h.dispatch g mem⟩))
      exact sim.mono (by omega) fun _ _ _ _ _ result => result
    | succ q =>
      have hy := valid y List.mem_cons_self
      have hq : q+1 < 2^64 := by omega
      have hymax : y+1 < 2^64 := by omega
      have nz : s.getReg .x26 ≠ 0 := by
        intro eq
        have e := congrArg BitVec.toNat (h.count.symm.trans eq)
        rw [bv_ofNat_toNat_of_lt hq] at e
        exact Nat.succ_ne_zero q e
      have nonempty : s.getReg .x7 ≠ 0 := by
        intro eq
        have e := congrArg BitVec.toNat (h.right.symm.trans eq)
        rw [hd1,bv_ofNat_toNat_of_lt hymax] at e
        exact Nat.succ_ne_zero y e
      obtain ⟨u,n,run,g,mem,result⟩ := batch_use_dispatch hc s hp
      rw [if_neg nz,if_neg nonempty,h.target] at result
      obtain ⟨rfl,pu,ret⟩ := result
      have post := frame s u es (g.mono (by decide)) (fun p _ => mem p) parent
      have asked := handle u y (q+1) Y out es
        (fun j hj => valid j (List.mem_cons_of_mem _ hj)) within size hy (by omega) pu ret
        (h.dispatch g mem) post
      have bounded : Amt image u (useP c k i l r F [(x,y)] es out) K fun t z _ calls =>
          (Meter track calls 1 <| t.pc = pc+12 ∧ Parent t z.1 ∧ BatchUseAt entry dst eb x (q+1) out (y::Y) t ∧
            ∃ j, z.2 = out++[j] ∧ t.getReg .x6 = BitVec.ofNat 64 j) ∧ z.1.length ≤ es.length+1 :=
        (SimRun.inv asked (useSingleton_size c k i l r F es out x y)).conseq le_rfl
          fun _ _ _ ⟨⟨k, hk, hs, hc, hp⟩, hsize⟩ _ => ⟨k,hk,hs,hc,hp,hsize⟩
      simp only [List.take_succ_cons,List.map_cons,List.length_cons,Nat.succ_min_succ,List.drop_succ_cons]
      rw [show (x,y)::(Y.take q).map (fun y => (x,y)) =
        [(x,y)] ++ (Y.take q).map (fun y => (x,y)) from rfl, useP_append]
      have loopBudget : (K+13)*(min q Y.length+1)+2 =
          3 + (K + (10 + ((K+13)*min q Y.length+2))) := by rw [Nat.mul_succ]; omega
      rw [loopBudget]
      apply Amt.steps (k1 := 3) run le_rfl le_rfl
      refine Amt.bind bounded (by omega) ?_
      intro v z cost blocks hcst hv
      obtain ⟨spent,pv,ppar,cur,j,ordered,ans⟩ := hv.1.unpack
      have zsize := hv.2
      have single := batch_use_store_run hc v pv da (by omega) ea (by omega)
        (by rcases sep with bound | bound <;> first | left; omega | right; omega)
        (by omega) cur.count cur.cursor ans cur.slab cur.right cur.chain cur.array
      obtain ⟨t,write,pt,t26,t22,t7,arr,gt,memt⟩ := single
      have tail : Chain 32 t eb Y := by
        refine Chain.congr (s := v) (fun u hu => ?_) cur.chain.2
        have hut := valid u (List.mem_cons_of_mem _ hu)
        unfold fld lw
        rw [memt]
        intro region mr
        rw [List.mem_singleton.mp mr,bv_ofNat_toNat_of_lt (by omega)]
        rcases sep with bound | bound
        · right; omega
        · left; omega
      have nout : z.2.length = out.length+1 := by rw [ordered,List.length_append]; rfl
      have state : BatchUseAt entry dst eb x q z.2 Y t := by
        refine ⟨?_,(gt _ (by decide)).trans cur.left,t7,(gt _ (by decide)).trans cur.slab,
          t26,by rw [nout]; exact t22,tail,ordered.symm ▸ arr⟩
        rw [gt _ (by decide),cur.target]
      have candidateFrame : MemEqOutside [(dst,dst+8*limit)] v t := by
        apply memt.mono
        intro p outside region hr
        have h := outside (dst,dst+8*limit) (by simp)
        rw [List.mem_singleton.mp hr]
        rcases h with low | high
        · left; omega
        · right; omega
      have parent_t := frame v t z.1 (gt.mono (by decide)) candidateFrame ppar
      have rest := ih (fun u hu => valid u (List.mem_cons_of_mem _ hu)) q z.2 z.1 t pt
        (by rw [nout]; omega) (by rw [nout]; omega) (by rw [nout]; omega)
        (by rwa [nout, Nat.add_assoc, Nat.add_comm 1 q]) state parent_t
      have resumed := Amt.steps (k1 := 10)
        (Q := fun t (result : List PEnt × List Nat) _ calls =>
          Meter track calls (min q Y.length) <| t.pc = pc+52 ∧ Parent t result.1 ∧ result.2.length = z.2.length+min q Y.length ∧
            BatchUseAt entry dst eb x (q-min q Y.length) result.2 (Y.drop q) t)
        write le_rfl le_rfl rest
      refine resumed.mono (by omega) ?_
      intro u result kc mc _ hu
      obtain ⟨paid,pu,par,len,cur'⟩ := hu.unpack
      have qeq : q+1-(min q Y.length+1) = q-min q Y.length := by omega
      exact Meter.pack (fun on => by have := spent on; have := paid on; omega)
        ⟨pu,par,by omega,qeq.symm ▸ cur'⟩


theorem batch_use_run_bounded (hc : CodeAt image pc batchUseCode) {dst eb x K limit : Nat} {entry : Word}
    (c : Ctx) (k i : Nat) (l r : PSt) (F : List PEnt) (Parent : MachineState → List PEnt → Prop)
    (handle : BatchUsePairBounded image entry (pc+12) dst eb x limit K c k i l r F Parent)
    (frame : ∀ (s t : MachineState) (es : List PEnt),
      RegsPreserved [.x1,.x7,.x15,.x22,.x26] s t →
      MemEqOutside [(dst,dst+8*limit)] s t → Parent s es → Parent t es)
    (da : dst%8 = 0) (ea : eb%8 = 0) (ebound : eb+24*r.es.length ≤ MEMORY_BYTES)
    (Y : List Nat) (valid : ∀ y ∈ Y, y < r.es.length)
    (q : Nat) (out : List Nat) (es : List PEnt) (s : MachineState) (hp : s.pc = pc)
    (db : dst+8*(out.length+q) ≤ MEMORY_BYTES) (within : out.length+q ≤ limit) (size : es.length ≤ F.length+out.length)
    (sep : dst+8*(out.length+q) ≤ eb ∨ eb+24*r.es.length ≤ dst)
    (h : BatchUseAt entry dst eb x q out Y s) (parent : Parent s es) :
    Amt image s (useP c k i l r F ((Y.take q).map fun y => (x,y)) es out)
      ((K+13)*min q Y.length+2) fun t z _ _ =>
        t.pc = pc+52 ∧ Parent t z.1 ∧ z.2.length = out.length+min q Y.length ∧
          BatchUseAt entry dst eb x (q-min q Y.length) z.2 (Y.drop q) t :=
  batchUseWithin false hc c k i l r F Parent handle frame da ea ebound Y valid q out es s hp
    db within size sep h parent

theorem batch_use_run (hc : CodeAt image pc batchUseCode) {dst eb x K limit : Nat} {entry : Word}
    (c : Ctx) (k i : Nat) (l r : PSt) (F : List PEnt) (Parent : MachineState → List PEnt → Prop)
    (handle : BatchUsePair image entry (pc+12) dst eb x K c k i l r F Parent)
    (frame : ∀ (s t : MachineState) (es : List PEnt),
      RegsPreserved [.x1,.x7,.x15,.x22,.x26] s t →
      MemEqOutside [(dst,dst+8*limit)] s t → Parent s es → Parent t es)
    (da : dst%8 = 0) (ea : eb%8 = 0) (ebound : eb+24*r.es.length ≤ MEMORY_BYTES)
    (Y : List Nat) (valid : ∀ y ∈ Y, y < r.es.length)
    (q : Nat) (out : List Nat) (es : List PEnt) (s : MachineState) (hp : s.pc = pc)
    (db : dst+8*(out.length+q) ≤ MEMORY_BYTES) (within : out.length+q ≤ limit)
    (sep : dst+8*(out.length+q) ≤ eb ∨ eb+24*r.es.length ≤ dst)
    (h : BatchUseAt entry dst eb x q out Y s) (parent : Parent s es) :
    Amt image s (useP c k i l r F ((Y.take q).map fun y => (x,y)) es out)
      ((K+13)*min q Y.length+2) fun t z _ _ =>
        t.pc = pc+52 ∧ Parent t z.1 ∧ z.2.length = out.length+min q Y.length ∧
          BatchUseAt entry dst eb x (q-min q Y.length) z.2 (Y.drop q) t :=
  batchUseWithin false (initial := es.length) hc c k i l r F Parent (pairWithin_of_pair handle)
    frame da ea ebound Y valid q out es s hp db within (Nat.le_add_right ..) sep h parent

def batchLookupUseCode := batchLookupCode ++ batchUseCode

theorem batchLookupUseWithin (track : Bool) (hc : CodeAt image pc batchLookupUseCode)
    {a m b dst eb x K limit initial : Nat} {entry : Word}
    (c : Ctx) (k i : Nat) (l r : PSt) (F : List PEnt)
    (Parent : MachineState → List PEnt → Prop)
    (handle : BatchUsePairWithin track image entry (pc+72) dst eb x limit initial K c k i l r F Parent)
    (frame : ∀ (s t : MachineState) (es : List PEnt),
      RegsPreserved [.x1,.x7,.x15,.x22,.x26] s t →
      MemEqOutside [(dst,dst+8*limit)] s t → Parent s es → Parent t es)
    (lookupFrame : ∀ (s t : MachineState) (es : List PEnt),
      RegsPreserved [.x6,.x7,.x13,.x14,.x28] s t →
      (∀ p, t.getMem p = s.getMem p) → Parent s es → Parent t es)
    (hm : 0 < m) (hu : m ≤ 2^20) (ba : b%8 = 0) (be : b+8*m ≤ MEMORY_BYTES)
    (da : dst%8 = 0) (ea : eb%8 = 0) (ebound : eb+24*r.es.length ≤ MEMORY_BYTES)
    (R : List Nat) (valid : ∀ y ∈ R, y < r.es.length)
    (q : Nat) (out : List Nat) (es : List PEnt) (s : MachineState) (hp : s.pc = pc)
    (db : dst+8*(out.length+q) ≤ MEMORY_BYTES) (within : out.length+q ≤ limit) (size : es.length ≤ initial+out.length)
    (sep : dst+8*(out.length+q) ≤ eb ∨ eb+24*r.es.length ≤ dst)
    (row : RowAt s a m b) (base : s.getReg .x9 = BitVec.ofNat 64 a)
    (side : s.getReg .x17 = 0) (buckets : BatchBuckets s b m eb r R)
    (hv : InMerkle (l.at' x) ∨ m = 1) (lo : s.getReg .x13 = nodeLo0 (l.at' x))
    (hi : s.getReg .x14 = nodeLo1 (l.at' x))
    (dstReg : s.getReg .x22 = BitVec.ofNat 64 (dst+8*out.length))
    (slab : s.getReg .x19 = BitVec.ofNat 64 eb) (left : s.getReg .x12 = BitVec.ofNat 64 (x+1))
    (quota : s.getReg .x26 = BitVec.ofNat 64 q) (target : s.getReg .x31 &&& ~~~1#64 = entry)
    (array : Arr s dst out) (parent : Parent s es) :
    let Y := inResidue m r.es R ((l.at' x).toNat % m)
    Amt image s (useP c k i l r F ((Y.take q).map fun y => (x,y)) es out)
      (27+((K+13)*min q Y.length+2)) fun t z _ calls =>
        Meter track calls (min q Y.length) <| t.pc = pc+112 ∧ Parent t z.1 ∧ z.2.length = out.length+min q Y.length ∧
          BatchUseAt entry dst eb x (q-min q Y.length) z.2 (Y.drop q) t := by
  let Y := inResidue m r.es R ((l.at' x).toNat % m)
  have first : CodeAt image pc batchLookupCode := by
    have h := CodeAt.sub hc 0 15 (by decide)
    rwa [show pc+BitVec.ofNat 64 (4*0) = pc from BitVec.add_zero pc] at h
  obtain ⟨u,run,pu,head,chain,_,g,mem⟩ :=
    batch_lookup_run first s hp hm hu ba be row base side l r x [] R buckets hv lo hi
  have state : BatchUseAt entry dst eb x q out Y u := by
    refine ⟨?_,(g _ (by decide)).trans left,?_,(g _ (by decide)).trans slab,
      (g _ (by decide)).trans quota,(g _ (by decide)).trans dstReg,chain,
      fun i hi => (mem _).trans (array i hi)⟩
    · rw [g _ (by decide),target]
    · apply BitVec.eq_of_toNat_eq
      have hHead : (u.getReg .x7).toNat = hd1 Y := head
      have bound : hd1 Y < 2^64 := hHead ▸ (u.getReg .x7).isLt
      exact hHead.trans (bv_ofNat_toNat_of_lt bound).symm
  have next : CodeAt image (pc+60) batchUseCode := CodeAt.sub hc 15 13 (by decide)
  have handler : BatchUsePairWithin track image entry (pc+60+12) dst eb x limit initial K c k i l r F Parent := by
    rwa [BitVec.add_assoc]
  have loop := batchUseWithin track next c k i l r F Parent handler frame da ea ebound Y
    (fun y hy => valid y (List.mem_of_mem_filter hy)) q out es u pu db within size sep state
    (lookupFrame s u es g mem parent)
  dsimp only
  apply Amt.steps (k1 := 27) run (by decide) le_rfl
  exact loop.mono le_rfl fun t z _ _ _ h => by
    obtain ⟨paid,pt,hp,sz,finish⟩ := h.unpack
    exact Meter.pack paid ⟨pt.trans (BitVec.add_assoc ..),hp,sz,finish⟩

def batchHeadUseCodeK := headCode ++ batchUseCode

theorem batchHeadUseWithinK (track : Bool) (hc : CodeAt image pc batchHeadUseCodeK)
    {m b dst eb x K limit initial : Nat} {entry : Word}
    (c : Ctx) (k i : Nat) (l r : PSt) (F : List PEnt)
    (Parent : MachineState → List PEnt → Prop)
    (handle : BatchUsePairWithin track image entry (pc+16) dst eb x limit initial K c k i l r F Parent)
    (frame : ∀ (s t : MachineState) (es : List PEnt),
      RegsPreserved [.x1,.x7,.x15,.x22,.x26] s t →
      MemEqOutside [(dst,dst+8*limit)] s t → Parent s es → Parent t es)
    (lookupFrame : ∀ (s t : MachineState) (es : List PEnt),
      RegsPreserved [.x6,.x7,.x13,.x14,.x28] s t →
      (∀ p, t.getMem p = s.getMem p) → Parent s es → Parent t es)
    (hm : 0 < m) (ba : b%8 = 0) (be : b+8*m ≤ MEMORY_BYTES)
    (da : dst%8 = 0) (ea : eb%8 = 0) (ebound : eb+24*r.es.length ≤ MEMORY_BYTES)
    (R : List Nat) (valid : ∀ y ∈ R, y < r.es.length)
    (q : Nat) (out : List Nat) (es : List PEnt) (s : MachineState) (hp : s.pc = pc)
    (db : dst+8*(out.length+q) ≤ MEMORY_BYTES) (within : out.length+q ≤ limit) (size : es.length ≤ initial+out.length)
    (sep : dst+8*(out.length+q) ≤ eb ∨ eb+24*r.es.length ≤ dst)
    (addr : s.getReg .x6 = BitVec.ofNat 64 (slot b ((l.at' x).toNat % m) 1))
    (buckets : BatchBuckets s b m eb r R)
    (dstReg : s.getReg .x22 = BitVec.ofNat 64 (dst+8*out.length))
    (slab : s.getReg .x19 = BitVec.ofNat 64 eb) (left : s.getReg .x12 = BitVec.ofNat 64 (x+1))
    (quota : s.getReg .x26 = BitVec.ofNat 64 q) (target : s.getReg .x31 &&& ~~~1#64 = entry)
    (array : Arr s dst out) (parent : Parent s es) :
    let Y := inResidue m r.es R ((l.at' x).toNat % m)
    Amt image s (useP c k i l r F ((Y.take q).map fun y => (x,y)) es out)
      (1+((K+13)*min q Y.length+2)) fun t z _ calls =>
        Meter track calls (min q Y.length) <| t.pc = pc+56 ∧ Parent t z.1 ∧ z.2.length = out.length+min q Y.length ∧
          BatchUseAt entry dst eb x (q-min q Y.length) z.2 (Y.drop q) t := by
  let Y := inResidue m r.es R ((l.at' x).toNat % m)
  let z := (l.at' x).toNat % m
  have ch : CodeAt image pc headCode := by
    have h := CodeAt.sub hc 0 1 (by decide)
    rwa [show pc+BitVec.ofNat 64 (4*0) = pc from BitVec.add_zero pc] at h
  have align : slot b z 1 % 2 = 0 := by unfold slot; omega
  have bound : slot b z 1 + 2 ≤ MEMORY_BYTES := by have := Nat.mod_lt (l.at' x).toNat hm; unfold slot; omega
  obtain ⟨u,run,pu,hd,g,mem⟩ := head_run ch s hp _ addr align bound
  have qb := buckets z (Nat.mod_lt _ hm)
  have head : (u.getReg .x7).toNat = hd1 Y := by rw [hd]; exact qb.1
  have chain : Chain 32 u eb Y := Chain.congr (fun _ _ => by unfold fld lw; rw [mem]) qb.2.2
  have state : BatchUseAt entry dst eb x q out Y u := by
    refine ⟨?_,(g _ (by decide)).trans left,?_,(g _ (by decide)).trans slab,
      (g _ (by decide)).trans quota,(g _ (by decide)).trans dstReg,chain,
      fun i hi => (mem _).trans (array i hi)⟩
    · rw [g _ (by decide),target]
    · apply BitVec.eq_of_toNat_eq
      have hHead : (u.getReg .x7).toNat = hd1 Y := head
      have bound : hd1 Y < 2^64 := hHead ▸ (u.getReg .x7).isLt
      exact hHead.trans (bv_ofNat_toNat_of_lt bound).symm
  have next : CodeAt image (pc+4) batchUseCode := CodeAt.sub hc 1 13 (by decide)
  have handler : BatchUsePairWithin track image entry (pc+4+12) dst eb x limit initial K c k i l r F Parent := by
    rwa [BitVec.add_assoc]
  have loop := batchUseWithin track next c k i l r F Parent handler frame da ea ebound Y
    (fun y hy => valid y (List.mem_of_mem_filter hy)) q out es u pu db within size sep state
    (lookupFrame s u es (g.mono (by decide)) mem parent)
  dsimp only
  apply Amt.steps (k1 := 1) run le_rfl le_rfl
  exact loop.mono le_rfl fun t z _ _ _ h => by
    obtain ⟨paid,pt,hp,sz,finish⟩ := h.unpack
    exact Meter.pack paid ⟨pt.trans (BitVec.add_assoc ..),hp,sz,finish⟩

theorem batch_lookup_use_run_bounded (hc : CodeAt image pc batchLookupUseCode)
    {a m b dst eb x K limit : Nat} {entry : Word}
    (c : Ctx) (k i : Nat) (l r : PSt) (F : List PEnt)
    (Parent : MachineState → List PEnt → Prop)
    (handle : BatchUsePairBounded image entry (pc+72) dst eb x limit K c k i l r F Parent)
    (frame : ∀ (s t : MachineState) (es : List PEnt),
      RegsPreserved [.x1,.x7,.x15,.x22,.x26] s t →
      MemEqOutside [(dst,dst+8*limit)] s t → Parent s es → Parent t es)
    (lookupFrame : ∀ (s t : MachineState) (es : List PEnt),
      RegsPreserved [.x6,.x7,.x13,.x14,.x28] s t →
      (∀ p, t.getMem p = s.getMem p) → Parent s es → Parent t es)
    (hm : 0 < m) (hu : m ≤ 2^20) (ba : b%8 = 0) (be : b+8*m ≤ MEMORY_BYTES)
    (da : dst%8 = 0) (ea : eb%8 = 0) (ebound : eb+24*r.es.length ≤ MEMORY_BYTES)
    (R : List Nat) (valid : ∀ y ∈ R, y < r.es.length)
    (q : Nat) (out : List Nat) (es : List PEnt) (s : MachineState) (hp : s.pc = pc)
    (db : dst+8*(out.length+q) ≤ MEMORY_BYTES) (within : out.length+q ≤ limit) (size : es.length ≤ F.length+out.length)
    (sep : dst+8*(out.length+q) ≤ eb ∨ eb+24*r.es.length ≤ dst)
    (row : RowAt s a m b) (base : s.getReg .x9 = BitVec.ofNat 64 a)
    (side : s.getReg .x17 = 0) (buckets : BatchBuckets s b m eb r R)
    (hv : InMerkle (l.at' x) ∨ m = 1) (lo : s.getReg .x13 = nodeLo0 (l.at' x))
    (hi : s.getReg .x14 = nodeLo1 (l.at' x))
    (dstReg : s.getReg .x22 = BitVec.ofNat 64 (dst+8*out.length))
    (slab : s.getReg .x19 = BitVec.ofNat 64 eb) (left : s.getReg .x12 = BitVec.ofNat 64 (x+1))
    (quota : s.getReg .x26 = BitVec.ofNat 64 q) (target : s.getReg .x31 &&& ~~~1#64 = entry)
    (array : Arr s dst out) (parent : Parent s es) :
    let Y := inResidue m r.es R ((l.at' x).toNat % m)
    Amt image s (useP c k i l r F ((Y.take q).map fun y => (x,y)) es out)
      (27+((K+13)*min q Y.length+2)) fun t z _ _ =>
        t.pc = pc+112 ∧ Parent t z.1 ∧ z.2.length = out.length+min q Y.length ∧
          BatchUseAt entry dst eb x (q-min q Y.length) z.2 (Y.drop q) t :=
  batchLookupUseWithin false hc c k i l r F Parent handle frame lookupFrame hm hu ba be da ea ebound
    R valid q out es s hp db within size sep row base side buckets hv lo hi dstReg slab
    left quota target array parent

theorem batch_lookup_use_run (hc : CodeAt image pc batchLookupUseCode)
    {a m b dst eb x K limit : Nat} {entry : Word}
    (c : Ctx) (k i : Nat) (l r : PSt) (F : List PEnt)
    (Parent : MachineState → List PEnt → Prop)
    (handle : BatchUsePair image entry (pc+72) dst eb x K c k i l r F Parent)
    (frame : ∀ (s t : MachineState) (es : List PEnt),
      RegsPreserved [.x1,.x7,.x15,.x22,.x26] s t →
      MemEqOutside [(dst,dst+8*limit)] s t → Parent s es → Parent t es)
    (lookupFrame : ∀ (s t : MachineState) (es : List PEnt),
      RegsPreserved [.x6,.x7,.x13,.x14,.x28] s t →
      (∀ p, t.getMem p = s.getMem p) → Parent s es → Parent t es)
    (hm : 0 < m) (hu : m ≤ 2^20) (ba : b%8 = 0) (be : b+8*m ≤ MEMORY_BYTES)
    (da : dst%8 = 0) (ea : eb%8 = 0) (ebound : eb+24*r.es.length ≤ MEMORY_BYTES)
    (R : List Nat) (valid : ∀ y ∈ R, y < r.es.length)
    (q : Nat) (out : List Nat) (es : List PEnt) (s : MachineState) (hp : s.pc = pc)
    (db : dst+8*(out.length+q) ≤ MEMORY_BYTES) (within : out.length+q ≤ limit)
    (sep : dst+8*(out.length+q) ≤ eb ∨ eb+24*r.es.length ≤ dst)
    (row : RowAt s a m b) (base : s.getReg .x9 = BitVec.ofNat 64 a)
    (side : s.getReg .x17 = 0) (buckets : BatchBuckets s b m eb r R)
    (hv : InMerkle (l.at' x) ∨ m = 1) (lo : s.getReg .x13 = nodeLo0 (l.at' x))
    (hi : s.getReg .x14 = nodeLo1 (l.at' x))
    (dstReg : s.getReg .x22 = BitVec.ofNat 64 (dst+8*out.length))
    (slab : s.getReg .x19 = BitVec.ofNat 64 eb) (left : s.getReg .x12 = BitVec.ofNat 64 (x+1))
    (quota : s.getReg .x26 = BitVec.ofNat 64 q) (target : s.getReg .x31 &&& ~~~1#64 = entry)
    (array : Arr s dst out) (parent : Parent s es) :
    let Y := inResidue m r.es R ((l.at' x).toNat % m)
    Amt image s (useP c k i l r F ((Y.take q).map fun y => (x,y)) es out)
      (27+((K+13)*min q Y.length+2)) fun t z _ _ =>
        t.pc = pc+112 ∧ Parent t z.1 ∧ z.2.length = out.length+min q Y.length ∧
          BatchUseAt entry dst eb x (q-min q Y.length) z.2 (Y.drop q) t :=
  batchLookupUseWithin false (initial := es.length) hc c k i l r F Parent (pairWithin_of_pair handle)
    frame lookupFrame hm hu ba be da ea ebound R valid q out es s hp db within
    (Nat.le_add_right ..) sep row base side buckets hv lo hi dstReg slab left quota target array parent

end ShrincsGolfCandidate.S2769.Machine.Sr.Packed


namespace ShrincsGolfCandidate.S2769.Machine.Sr.Packed

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv

private def markLoadCode : List (BitVec 32) :=
  [0xfff38793#32, 0x00379793#32, 0x00fc87b3#32, 0x0007b303#32]
private def markGateCode : List (BitVec 32) := [0x00030663#32]
private def markKnownCode : List (BitVec 32) := [0xfff30313#32, 0x00008067#32]
private def markFreshCode : List (BitVec 32) := [0x000f0067#32]

def batchUseMarkCode := markLoadCode ++ markGateCode ++ markKnownCode ++ markFreshCode

shrincs_block markLoadBlock := symRun {} markLoadCode 0x1000#64 4
shrincs_block markGateBlock := symRun {} markGateCode 0x1000#64 1
shrincs_block markKnownBlock := symRun {} (markKnownCode.take 1) 0x1000#64 1

variable {image : Image} {entry : Word}

private theorem use_mark_load (hc : CodeAt image entry markLoadCode) (s : MachineState) (hp : s.pc = entry)
    {a y : Nat} (ha : a%8 = 0) (hb : a+8*(y+1) ≤ MEMORY_BYTES)
    (base : s.getReg .x25 = BitVec.ofNat 64 a) (idx : s.getReg .x7 = BitVec.ofNat 64 (y+1)) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = entry+16 ∧
      t.getReg .x6 = s.getMem (BitVec.ofNat 64 (a+8*y)) ∧
      RegsPreserved [.x6,.x15] s t ∧ (∀ p, t.getMem p = s.getMem p) := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have addr : s.getReg .x25 + ((s.getReg .x7 + (-1 : Word)) <<< 3) =
      BitVec.ofNat 64 (a+8*y) := by
    rw [base, idx, ← bv_ofNat_add y 1]
    simp only [BitVec.add_assoc, show BitVec.ofNat 64 1 + (-1 : Word) = 0#64 from rfl, BitVec.add_zero]
    rw [bv_shl_ofNat_eq _ 3 (by omega) (by omega),bv_ofNat_add]
    congr 1
    omega
  have addr' : s.getReg .x25 + ((s.getReg .x7 + 18446744073709551615#64) <<<
      ((3#64).toNat % 64)) = BitVec.ofNat 64 (a+8*y) := addr
  refine ⟨_,symRun_reloc markLoadBlock rfl hc s hp ?_,bv_reloc_pc0 entry 16,?_,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩
  · simp only [Result.obligs,markLoadBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,BitVec.add_zero]
    exact accessValid_of_nat _ _ (by rw [addr',bv_ofNat_toNat_of_lt (by omega)]; omega)
      (by rw [addr',bv_ofNat_toNat_of_lt (by omega)]; omega)
  · simp only [SymState.toState_getReg,markLoadBlock.res,RegFile.get,E.eval,BinOp.eval,addr',UnOp.eval]

private theorem use_mark_gate (hc : CodeAt image (entry+16) markGateCode) (s : MachineState)
    (hp : s.pc = entry+16) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = (if s.getReg .x6 = 0 then entry+28 else entry+20) ∧
      RegsPreserved [] s t ∧ (∀ p, t.getMem p = s.getMem p) := by
  refine ⟨_,symRun_reloc markGateBlock rfl hc s hp trivial,?_,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩
  rw [SymState.toState_pc]
  change (if s.getReg .x6 == 0#64 then 4108#64 else 4100#64) + ((entry+16)-4096#64) = _
  by_cases h : s.getReg .x6 = 0
  · simp only [beq_iff_eq, h, if_true]
    exact (bv_reloc_pc0 (entry+16) 12).trans (BitVec.add_assoc ..)
  · simp only [beq_iff_eq, if_neg h, if_neg (show s.getReg .x6 ≠ 0#64 from h)]
    exact (bv_reloc_pc0 (entry+16) 4).trans (BitVec.add_assoc ..)

private theorem mark_jump {pc : Word} {w : BitVec 32} {r : Reg}
    (hc : CodeAt image pc [w]) (decode : decodeInstruction w = some (.base (.JALR .x0 r 0)))
    (s : MachineState) (hp : s.pc = pc) :
    Steps image s 1 1 (s.setPC (s.getReg r &&& ~~~1#64)) := by
  have hf : fetch image s = some (.base (.JALR .x0 r 0)) :=
    (CodeAt.fetch_at hc 0 w rfl s (by simpa using hp)).trans decode
  have hs : ordinaryStep s (.base (.JALR .x0 r 0)) =
      some (s.setPC (s.getReg r &&& ~~~1#64)) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,signExtend12]
  exact Steps.step hf hs (Steps.refl _)

theorem batch_use_mark_run (hc : CodeAt image entry batchUseMarkCode)
    (s : MachineState) (hp : s.pc = entry) {a y j : Nat} (ha : a%8 = 0)
    (hb : a+8*(y+1) ≤ MEMORY_BYTES) (hj : j < 2^64)
    (base : s.getReg .x25 = BitVec.ofNat 64 a) (idx : s.getReg .x7 = BitVec.ofNat 64 (y+1))
    (markWord : s.getMem (BitVec.ofNat 64 (a+8*y)) = BitVec.ofNat 64 j) :
    ∃ t n, Steps image s n n t ∧ RegsPreserved [.x6,.x15] s t ∧ (∀ p, t.getMem p = s.getMem p) ∧
      if j = 0 then n = 6 ∧ t.pc = s.getReg .x30 &&& ~~~1#64
      else n = 7 ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x6 = BitVec.ofNat 64 (j-1) := by
  have first : CodeAt image entry markLoadCode := by
    have h := CodeAt.sub hc 0 4 (by decide)
    rwa [show entry+BitVec.ofNat 64 (4*0) = entry from BitVec.add_zero entry] at h
  obtain ⟨u,run,pu,mark,gu,mu⟩ := use_mark_load first s hp ha hb base idx
  obtain ⟨v,gate,pv,gv,mv⟩ := use_mark_gate (CodeAt.sub hc 4 1 (by decide)) u pu
  have g : RegsPreserved [.x6,.x15] s v := gu.trans gv (by decide) (by decide)
  have mv' (p : Word) : v.getMem p = s.getMem p := (mv p).trans (mu p)
  rw [mark,markWord] at pv
  by_cases zero : j = 0
  · rw [if_pos (by simp [zero])] at pv
    have jump := mark_jump (CodeAt.sub hc 7 1 (by decide)) (r := .x30) rfl v pv
    refine ⟨_,6,(run.trans gate).trans jump,g,mv',?_⟩
    rw [if_pos zero]
    exact ⟨rfl,congrArg (· &&& ~~~1#64) (g _ (by decide))⟩
  · have nz : BitVec.ofNat 64 j ≠ 0 := by
      intro eq
      have e := congrArg BitVec.toNat eq
      rw [bv_ofNat_toNat_of_lt hj] at e
      exact zero e
    rw [if_neg nz] at pv
    have step := symRun_reloc markKnownBlock rfl (CodeAt.sub hc 5 1 (by decide)) v pv trivial
    let w := markKnownBlock.res.st.toState v (markKnownBlock.res.pc.eval v + ((entry+20)-4096#64))
    have pw : w.pc = entry+24 := (bv_reloc_pc0 (entry+20) 4).trans (BitVec.add_assoc ..)
    have jump := mark_jump (CodeAt.sub hc 6 1 (by decide)) (r := .x1) rfl w pw
    have gw : RegsPreserved [.x6] v w := SymState.regsPreserved rfl v _
    refine ⟨_,7,((run.trans gate).trans step).trans jump,g.trans gw (by decide) (by decide),mv',?_⟩
    rw [if_neg zero]
    refine ⟨rfl,congrArg (· &&& ~~~1#64) ((gw _ (by decide)).trans (g _ (by decide))),?_⟩
    change v.getReg .x6 + (-1 : Word) = _
    rw [gv _ (by decide),mark,markWord]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero zero
    rw [Nat.succ_eq_add_one,← bv_ofNat_add j 1,BitVec.add_assoc,Nat.add_sub_cancel]
    exact BitVec.add_zero _


def BatchUseFresh (image : Image) (entry fresh ret : Word) (dst eb x K : Nat)
    (c : Ctx) (k i : Nat) (l r : PSt) (F : List PEnt)
    (Parent : MachineState → List PEnt → Prop) : Prop :=
  ∀ (s : MachineState) (y q : Nat) (Y out : List Nat) (es : List PEnt),
    y < r.es.length → 0 < q → mark F x y = 0 → s.pc = fresh → s.getReg .x1 = ret →
    BatchUseAt entry dst eb x q out (y::Y) s → Parent s es →
    Amt image s (useP c k i l r F [(x,y)] es out) K fun t z _ _ =>
      t.pc = ret ∧ Parent t z.1 ∧ BatchUseAt entry dst eb x q out (y::Y) t ∧
        ∃ j, z.2 = out++[j] ∧ t.getReg .x6 = BitVec.ofNat 64 j

def BatchUseFreshBounded (image : Image) (entry fresh ret : Word) (dst eb x limit K : Nat)
    (c : Ctx) (k i : Nat) (l r : PSt) (F : List PEnt)
    (Parent : MachineState → List PEnt → Prop) : Prop :=
  ∀ (s : MachineState) (y q : Nat) (Y out : List Nat) (es : List PEnt),
    (∀ z ∈ Y, z < r.es.length) → out.length+q ≤ limit → es.length ≤ F.length+out.length →
    y < r.es.length → 0 < q → mark F x y = 0 → s.pc = fresh → s.getReg .x1 = ret →
    BatchUseAt entry dst eb x q out (y::Y) s → Parent s es →
    Amt image s (useP c k i l r F [(x,y)] es out) K fun t z _ _ =>
      t.pc = ret ∧ Parent t z.1 ∧ BatchUseAt entry dst eb x q out (y::Y) t ∧
        ∃ j, z.2 = out++[j] ∧ t.getReg .x6 = BitVec.ofNat 64 j

theorem batchUseMarkWith (track : Bool) (hc : CodeAt image entry batchUseMarkCode)
    {dst eb x K a : Nat} {fresh ret : Word}
    (c : Ctx) (k i : Nat) (l r : PSt) (F : List PEnt)
    (Parent : MachineState → List PEnt → Prop)
    (frame : ∀ (s t : MachineState) (es : List PEnt), RegsPreserved [.x6,.x15] s t →
      (∀ p, t.getMem p = s.getMem p) → Parent s es → Parent t es)
    (marks : ∀ (s : MachineState) (es : List PEnt), Parent s es →
      s.getReg .x25 = BitVec.ofNat 64 a ∧ s.getReg .x30 &&& ~~~1#64 = fresh ∧
        Wds s a r.es.length (mark F x))
    (ha : a%8 = 0) (hb : a+8*r.es.length ≤ MEMORY_BYTES) (hf : F.length < 2^64)
    (evenRet : ret &&& ~~~1#64 = ret)
    (s : MachineState) (y q : Nat) (Y out : List Nat) (es : List PEnt)
    (hy : y < r.es.length) (hp : s.pc = entry) (retAddr : s.getReg .x1 = ret)
    (cur : BatchUseAt entry dst eb x q out (y::Y) s) (parent : Parent s es)
    (freshRun : ∀ t, mark F x y = 0 → t.pc = fresh → t.getReg .x1 = ret →
      BatchUseAt entry dst eb x q out (y::Y) t → Parent t es →
      Amt image t (useP c k i l r F [(x,y)] es out) K fun u z _ calls =>
        Meter track calls 1 <| u.pc = ret ∧ Parent u z.1 ∧ BatchUseAt entry dst eb x q out (y::Y) u ∧
          ∃ j, z.2 = out++[j] ∧ u.getReg .x6 = BitVec.ofNat 64 j) :
    Amt image s (useP c k i l r F [(x,y)] es out) (7+K) fun t z _ calls =>
      Meter track calls 1 <| t.pc = ret ∧ Parent t z.1 ∧ BatchUseAt entry dst eb x q out (y::Y) t ∧
        ∃ j, z.2 = out++[j] ∧ t.getReg .x6 = BitVec.ofNat 64 j := by
  obtain ⟨base,freshAddr,words⟩ := marks s es parent
  have bound : mark F x y < 2^64 := by
    unfold mark
    split
    · rename_i j h
      have := (List.findIdx?_eq_some_iff_getElem.1 h).1
      omega
    · omega
  obtain ⟨t,n,run,g,mem,result⟩ := batch_use_mark_run hc s hp ha (by omega) bound base cur.right (words y hy)
  have inv : BatchUseAt entry dst eb x q out (y::Y) t := by
    refine ⟨?_,(g _ (by decide)).trans cur.left,(g _ (by decide)).trans cur.right,
      (g _ (by decide)).trans cur.slab,(g _ (by decide)).trans cur.count,
      (g _ (by decide)).trans cur.cursor,?_,fun i hi => (mem _).trans (cur.array i hi)⟩
    · rw [g _ (by decide),cur.target]
    · exact Chain.congr (fun _ _ => by unfold fld lw; rw [mem]) cur.chain
  have post := frame s t es g mem parent
  by_cases zero : mark F x y = 0
  · rw [if_pos zero,freshAddr] at result
    obtain ⟨rfl,pt⟩ := result
    have sim := Amt.steps (k1 := 6)
      (Q := fun t (z : List PEnt × List Nat) _ calls =>
        Meter track calls 1 <| t.pc = ret ∧ Parent t z.1 ∧ BatchUseAt entry dst eb x q out (y::Y) t ∧
          ∃ j, z.2 = out++[j] ∧ t.getReg .x6 = BitVec.ofNat 64 j)
      run le_rfl le_rfl (freshRun t zero pt ((g _ (by decide)).trans retAddr) inv post)
    exact sim.mono (by omega) fun _ _ _ _ _ result => result
  · rw [if_neg zero,retAddr,evenRet] at result
    obtain ⟨rfl,pt,idx⟩ := result
    rw [useP_cons,if_neg zero]
    simp only [useP]
    have sim := Amt.steps (k1 := 7) (K := 0)
      (Q := fun t (z : List PEnt × List Nat) _ calls =>
        Meter track calls 1 <| t.pc = ret ∧ Parent t z.1 ∧ BatchUseAt entry dst eb x q out (y::Y) t ∧
          ∃ j, z.2 = out++[j] ∧ t.getReg .x6 = BitVec.ofNat 64 j)
      run le_rfl le_rfl
      (Amt.pure (a := (es,out++[mark F x y-1])) (Meter.pack (by simp) ⟨pt,post,inv,_,rfl,idx⟩))
    exact sim.mono (by omega) fun _ _ _ _ _ result => result


theorem batch_use_pair_of_fresh_bounded (hc : CodeAt image entry batchUseMarkCode)
    {dst eb x limit K a : Nat} {fresh ret : Word}
    (c : Ctx) (k i : Nat) (l r : PSt) (F : List PEnt)
    (Parent : MachineState → List PEnt → Prop)
    (freshRun : BatchUseFreshBounded image entry fresh ret dst eb x limit K c k i l r F Parent)
    (frame : ∀ (s t : MachineState) (es : List PEnt), RegsPreserved [.x6,.x15] s t →
      (∀ p, t.getMem p = s.getMem p) → Parent s es → Parent t es)
    (marks : ∀ (s : MachineState) (es : List PEnt), Parent s es →
      s.getReg .x25 = BitVec.ofNat 64 a ∧ s.getReg .x30 &&& ~~~1#64 = fresh ∧
        Wds s a r.es.length (mark F x))
    (ha : a%8 = 0) (hb : a+8*r.es.length ≤ MEMORY_BYTES) (hf : F.length < 2^64)
    (evenRet : ret &&& ~~~1#64 = ret) :
    BatchUsePairBounded image entry ret dst eb x limit (7+K) c k i l r F Parent := by
  intro s y q Y out es valid within size hy hq hp retAddr cur parent
  exact batchUseMarkWith false hc c k i l r F Parent frame marks ha hb hf evenRet
    s y q Y out es hy hp retAddr cur parent (fun t => freshRun t y q Y out es valid within size hy hq)

theorem batch_use_pair_of_fresh (hc : CodeAt image entry batchUseMarkCode)
    {dst eb x K a : Nat} {fresh ret : Word}
    (c : Ctx) (k i : Nat) (l r : PSt) (F : List PEnt)
    (Parent : MachineState → List PEnt → Prop)
    (freshRun : BatchUseFresh image entry fresh ret dst eb x K c k i l r F Parent)
    (frame : ∀ (s t : MachineState) (es : List PEnt), RegsPreserved [.x6,.x15] s t →
      (∀ p, t.getMem p = s.getMem p) → Parent s es → Parent t es)
    (marks : ∀ (s : MachineState) (es : List PEnt), Parent s es →
      s.getReg .x25 = BitVec.ofNat 64 a ∧ s.getReg .x30 &&& ~~~1#64 = fresh ∧
        Wds s a r.es.length (mark F x))
    (ha : a%8 = 0) (hb : a+8*r.es.length ≤ MEMORY_BYTES) (hf : F.length < 2^64)
    (evenRet : ret &&& ~~~1#64 = ret) :
    BatchUsePair image entry ret dst eb x (7+K) c k i l r F Parent := by
  intro s y q Y out es hy hq hp retAddr cur parent
  exact batchUseMarkWith false hc c k i l r F Parent frame marks ha hb hf evenRet
    s y q Y out es hy hp retAddr cur parent (fun t => freshRun t y q Y out es hy hq)

theorem batch_use_indexed (c : Ctx) (k i : Nat) (l r : PSt) (F : List PEnt)
    (ps done : List (Nat × Nat)) (es : List PEnt) (out : List Nat)
    (used : UseI F done es out) (distinct : (done++ps).Nodup) :
    PathInv (fun z : List PEnt × List Nat => UseI F (done++ps) z.1 z.2)
      (useP c k i l r F ps es out) := by
  induction ps generalizing done es out with
  | nil => simpa [useP,PathInv] using used
  | cons p ps ih =>
    obtain ⟨x,y⟩ := p
    have nd : ((done++[(x,y)])++ps).Nodup := by simpa [List.append_assoc] using distinct
    have fresh : (x,y) ∉ done := fun hp =>
      distinct.disjoint hp List.mem_cons_self
    rw [useP_cons, ← show (done++[(x,y)])++ps = done++(x,y)::ps by rw [List.append_assoc]; rfl]
    by_cases zero : mark F x y = 0
    · rw [if_pos zero]
      have refs : PathInv (fun e => Sr.ixs e = (x,y)) (askP c k i l r (x,y)) := by
        unfold askP
        apply PathInv.bind (Top.path_triv _)
        intro a _
        apply PathInv.bind (Top.path_triv _)
        rintro ⟨v,mid⟩ _
        rfl
      exact PathInv.bind refs fun e he => ih _ _ _ (used.ask zero fresh he) nd
    · rw [if_neg zero]
      exact ih _ _ _ (used.known zero) nd

theorem batch_use_indices (c : Ctx) (k i m cap : Nat) (l r : PSt) (L R : List Nat)
    (F : List PEnt) (marks : (F.map Sr.ixs).Nodup) (left : L.Nodup) (right : R.Nodup) :
    PathInv (fun z : List PEnt × List Nat =>
      z.2.Nodup ∧ (∀ j ∈ z.2, j < z.1.length) ∧ z.2.length ≤ cap)
      (useP c k i l r F ((pairsP m l r L R).take cap) F []) := by
  have nd := (nodup_pairsP (b := m) (l := l) (r := r) left right).sublist
    (List.take_sublist cap (pairsP m l r L R))
  refine (batch_use_indexed c k i l r F _ [] F [] (UseI.init marks) (by simpa using nd)).mono ?_
  intro z h
  simp only [List.nil_append] at h
  exact ⟨h.nodup nd,fun _ hj => h.lt hj,h.len.trans_le (List.length_take_le cap _)⟩


def batchLeftGateCode : List (BitVec 32) := [0x000d0663#32, 0x00060463#32]

private theorem left_gate_branch {entry : Word} {r : Reg} {off : BitVec 13} {w : BitVec 32}
    (hc : CodeAt image entry [w]) (decode : decodeInstruction w = some (.base (.BEQ r .x0 off)))
    (s : MachineState) (hp : s.pc = entry) :
    ∃ t, Steps image s 1 1 t ∧
      t.pc = (if s.getReg r = 0 then entry + off.signExtend 64 else entry+4) ∧
      RegsPreserved [] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  have hf : fetch image s = some (.base (.BEQ r .x0 off)) :=
    (CodeAt.fetch_at hc 0 w rfl s (by simpa using hp)).trans decode
  let dest := if s.getReg r = 0 then entry + off.signExtend 64 else entry+4
  have step : ordinaryStep s (.base (.BEQ r .x0 off)) = some (s.setPC dest) := by
    have x0 : s.getReg .x0 = 0#64 := rfl
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,hp,signExtend13,dest,x0]
    split <;> rfl
  exact ⟨_,Steps.step hf step (Steps.refl _),rfl,fun _ _ => rfl,fun _ => rfl⟩

theorem batch_left_gate_run {pc : Word} (hc : CodeAt image pc batchLeftGateCode) (s : MachineState)
    (hp : s.pc = pc) :
    ∃ t n, Steps image s n n t ∧
      n = (if s.getReg .x26 = 0#64 then 1 else 2) ∧
      t.pc = (if s.getReg .x26 = 0#64 ∨ s.getReg .x12 = 0#64 then pc+12 else pc+8) ∧
      RegsPreserved [] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  have first : CodeAt image pc [0x000d0663#32] := by
    have h := CodeAt.sub hc 0 1 (by decide)
    rwa [show pc+BitVec.ofNat 64 (4*0) = pc from BitVec.add_zero pc] at h
  obtain ⟨u,run,pu,gu,mu⟩ :=
    left_gate_branch first (r := .x26) (off := 12) rfl s hp
  by_cases zero : s.getReg .x26 = 0#64
  · exact ⟨u,1,run,by simp [zero],by simpa [zero] using pu,gu,mu⟩
  · change u.pc = (if s.getReg .x26 = 0#64 then pc+12 else pc+4) at pu
    rw [if_neg zero] at pu
    have second : CodeAt image (pc+4) [0x00060463#32] := CodeAt.sub hc 1 1 (by decide)
    obtain ⟨t,run',pt,gt,mt⟩ :=
      left_gate_branch second (r := .x12) (off := 8) rfl u pu
    refine ⟨t,2,run.trans run',by simp [zero],?_,gu.trans gt (by decide) (by decide),
      fun p => (mt p).trans (mu p)⟩
    rw [gu _ (by decide)] at pt
    by_cases empty : s.getReg .x12 = 0#64 <;>
      simpa [zero,empty,BitVec.add_assoc] using pt

structure BatchLeftAt (State : MachineState → List Nat → Nat → List PEnt → List Nat → Prop)
    (s : MachineState) (L : List Nat) (q : Nat) (es : List PEnt) (out : List Nat) : Prop where
  head : s.getReg .x12 = BitVec.ofNat 64 (hd1 L)
  quota : s.getReg .x26 = BitVec.ofNat 64 q
  state : State s L q es out

section BatchLeft
variable {gate : Word} (c : Ctx) (k i m : Nat) (l r : PSt) (F : List PEnt) (R : List Nat)
variable (overhead : Nat → Nat) (perPair : Nat)
variable (State : MachineState → List Nat → Nat → List PEnt → List Nat → Prop)
variable (frame : ∀ s t L q es out, RegsPreserved [] s t → (∀ p, t.getMem p = s.getMem p) →
  State s L q es out → State t L q es out)
variable (track : Bool) (scanLeft : ∀ s x L q es out, 0 < q → s.pc = gate+8 →
  BatchLeftAt State s (x::L) q es out →
  let Y := inResidue m r.es R ((l.at' x).toNat % m)
  Amt image s (useP c k i l r F ((Y.take q).map fun y => (x,y)) es out)
    (overhead x + perPair * min q Y.length) fun t z _ calls =>
      Meter track calls (min q Y.length) <| t.pc = gate ∧ z.2.length = out.length+min q Y.length ∧
        BatchLeftAt State t L (q-Y.length) z.1 z.2)

include frame

private theorem BatchLeftAt.preserve (s t : MachineState) (L : List Nat) (q : Nat)
    (es : List PEnt) (out : List Nat) (atGate : BatchLeftAt State s L q es out)
    (regs : RegsPreserved [] s t) (mem : ∀ p, t.getMem p = s.getMem p) :
    BatchLeftAt State t L q es out :=
  ⟨(regs _ (by decide)).trans atGate.head,(regs _ (by decide)).trans atGate.quota,
    frame s t L q es out regs mem atGate.state⟩

include scanLeft

theorem batchLeftMeter (hc : CodeAt image gate batchLeftGateCode) (L : List Nat)
    (valid : ∀ x ∈ L, x+1 < 2^64) (q : Nat) (hq : q < 2^64)
    (es : List PEnt) (out : List Nat) (s : MachineState) (hp : s.pc = gate)
    (init : BatchLeftAt State s L q es out) :
    Amt image s (useP c k i l r F ((pairsP m l r L R).take q) es out)
      (2 + (L.map (fun x => 2+overhead x)).sum + perPair * min q (pairsP m l r L R).length)
      fun t z _ calls => Meter track calls (min q (pairsP m l r L R).length) <| t.pc = gate+12 ∧
        z.2.length = out.length+min q (pairsP m l r L R).length ∧
        ∃ tail, tail <:+ L ∧
          BatchLeftAt State t tail (q-(pairsP m l r L R).length) z.1 z.2 := by
  induction L generalizing q es out s with
  | nil =>
    obtain ⟨t,n,run,nn,pt,regs,mem⟩ := batch_left_gate_run hc s hp
    have stopped : t.pc = gate+12 := by simpa [init.head,hd1] using pt
    have hcost : n ≤ 2 := by split at nn <;> omega
    have atExit := BatchLeftAt.preserve State frame s t [] q es out init regs mem
    simp only [pairsP,List.flatMap_nil,List.take_nil,useP,List.map_nil,List.sum_nil,
      List.length_nil,Nat.min_zero,Nat.mul_zero,Nat.add_zero,Nat.sub_zero]
    apply Amt.steps (k1 := 2) (K := 0) run hcost hcost
    exact Amt.pure (Meter.pack (by simp) ⟨stopped,rfl,[],List.suffix_rfl,atExit⟩)
  | cons x L ih =>
    obtain ⟨u,n,run,nn,pu,regs,mem⟩ := batch_left_gate_run hc s hp
    have atBody := BatchLeftAt.preserve State frame s u (x::L) q es out init regs mem
    by_cases zero : q = 0
    · subst q
      simp only [init.quota,show BitVec.ofNat 64 0 = 0 from rfl,true_or,if_true] at nn pu
      simp only [List.take_zero,useP,Nat.zero_min,Nat.mul_zero,Nat.add_zero,Nat.zero_sub]
      have stop : Amt image u (pure (es,out)) 0 fun t z _ calls => Meter track calls 0 <|
          t.pc = gate+12 ∧ z.2.length = out.length ∧
            ∃ tail, tail <:+ x::L ∧ BatchLeftAt State t tail 0 z.1 z.2 :=
        Amt.pure (Meter.pack (by simp) ⟨pu,rfl,x::L,List.suffix_rfl,atBody⟩)
      exact (Amt.steps (k1 := n) run le_rfl le_rfl stop).mono
        (by omega) fun _ _ _ _ _ result => result
    · have hnx : s.getReg .x12 ≠ 0#64 := by
        intro eq
        have h := congrArg BitVec.toNat (init.head.symm.trans eq)
        rw [hd1,bv_ofNat_toNat_of_lt (valid x List.mem_cons_self)] at h
        exact Nat.succ_ne_zero x h
      have hnq : s.getReg .x26 ≠ 0#64 := by
        intro eq
        have h := congrArg BitVec.toNat (init.quota.symm.trans eq)
        rw [bv_ofNat_toNat_of_lt hq] at h
        exact zero h
      simp only [if_neg hnq,if_neg (show ¬ (s.getReg .x26 = 0#64 ∨ s.getReg .x12 = 0#64) from
        fun h => h.elim hnq hnx)] at nn pu
      subst n
      let Y := inResidue m r.es R ((l.at' x).toNat % m)
      let remain := pairsP m l r L R
      have count : (pairsP m l r (x::L) R).length = Y.length+remain.length := by
        rw [pairsP_cons_mod,List.length_append,List.length_map]
      have taken : min q (Y.length+remain.length) =
          min q Y.length + min (q-Y.length) remain.length := by omega
      rw [batch_use_split]
      rw [List.map_cons,List.sum_cons,count,taken,Nat.mul_add]
      let rowCost := overhead x + perPair * min q Y.length
      let tailCost := 2 + (L.map (fun x => 2+overhead x)).sum +
        perPair * min (q-Y.length) remain.length
      have budget : 2 + ((2+overhead x) + (L.map (fun x => 2+overhead x)).sum) +
          (perPair * min q Y.length + perPair * min (q-Y.length) remain.length) =
          2 + (rowCost + tailCost) := by dsimp [rowCost,tailCost]; omega
      rw [budget]
      apply Amt.steps (k1 := 2) run le_rfl le_rfl
      refine Amt.bind (scanLeft u x L q es out (by omega) pu atBody) (Nat.le_add_right ..) ?_
      intro v z cost blocks bound post
      obtain ⟨spent,pv,len,atNext⟩ := post.unpack
      have tail := ih (fun y hy => valid y (List.mem_cons_of_mem _ hy)) (q-Y.length)
        (by omega) z.1 z.2 v pv atNext
      change Amt image v _ tailCost _ at tail
      change cost ≤ rowCost at bound
      change z.2.length = out.length+min q Y.length at len
      exact tail.mono (by omega) (by
        intro t a _ _ _ result
        obtain ⟨paid,pt,size,rest,suffix,state⟩ := result.unpack
        apply Meter.pack
        · intro on; exact Nat.add_le_add (spent on) (paid on)
        change a.2.length = z.2.length+min (q-Y.length) remain.length at size
        refine ⟨pt,by omega,rest,suffix.trans (List.suffix_cons _ _),?_⟩
        simpa [Nat.sub_sub] using state)

end BatchLeft

section BatchLeft
variable {gate : Word} (c : Ctx) (k i m : Nat) (l r : PSt) (F : List PEnt) (R : List Nat)
variable (overhead : Nat → Nat) (perPair : Nat)
variable (State : MachineState → List Nat → Nat → List PEnt → List Nat → Prop)
variable (frame : ∀ s t L q es out, RegsPreserved [] s t → (∀ p, t.getMem p = s.getMem p) →
  State s L q es out → State t L q es out)
include frame
variable (scanLeft : ∀ s x L q es out, 0 < q → s.pc = gate+8 →
  BatchLeftAt State s (x::L) q es out →
  let Y := inResidue m r.es R ((l.at' x).toNat % m)
  Amt image s (useP c k i l r F ((Y.take q).map fun y => (x,y)) es out)
    (overhead x + perPair * min q Y.length) fun t z _ _ =>
      t.pc = gate ∧ z.2.length = out.length+min q Y.length ∧
        BatchLeftAt State t L (q-Y.length) z.1 z.2)

include scanLeft in
theorem batch_left_run (hc : CodeAt image gate batchLeftGateCode) (L : List Nat)
    (valid : ∀ x ∈ L, x+1 < 2^64) (q : Nat) (hq : q < 2^64)
    (es : List PEnt) (out : List Nat) (s : MachineState) (hp : s.pc = gate)
    (init : BatchLeftAt State s L q es out) :
    Amt image s (useP c k i l r F ((pairsP m l r L R).take q) es out)
      (2 + (L.map (fun x => 2+overhead x)).sum + perPair * min q (pairsP m l r L R).length)
      fun t z _ _ => t.pc = gate+12 ∧
        z.2.length = out.length+min q (pairsP m l r L R).length ∧
        ∃ tail, tail <:+ L ∧
          BatchLeftAt State t tail (q-(pairsP m l r L R).length) z.1 z.2 :=
  batchLeftMeter c k i m l r F R overhead perPair State frame false scanLeft
    hc L valid q hq es out s hp init

end BatchLeft

theorem batch_left_budget {F : List PEnt} {L : List Nat} (distinct : L.Nodup)
    (fixed perMark perPair quota pairCount : Nat) :
    2 + (L.map fun x => 2+fixed+perMark*(withL F x).length).sum +
        perPair * min quota pairCount ≤
      2 + (2+fixed)*L.length + perMark*F.length + perPair*quota := by
  have count (xs : List Nat) :
      (xs.map fun x => 2+fixed+perMark*(withL F x).length).sum =
        (2+fixed)*xs.length + perMark*wlS F xs := by
    induction xs with
    | nil => simp [wlS]
    | cons x xs ih =>
      have marks : wlS F (x::xs) = (withL F x).length + wlS F xs := rfl
      rw [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.mul_succ,marks,Nat.mul_add]
      omega
  rw [count]
  have marks := Nat.mul_le_mul_left perMark (wlS_le (F := F) distinct)
  have pairs := Nat.mul_le_mul_left perPair (Nat.min_le_left quota pairCount)
  omega

def batchRowMarkCode : List (BitVec 32) :=
  [0x04028463#32, 0xfff28313#32, 0x00131393#32, 0x006383b3#32, 0x00339393#32,
   0x007583b3#32, 0x0103b383#32, 0x02039393#32, 0x0303d393#32, 0x00339393#32,
   0x007c83b3#32, 0x00331313#32, 0x00680333#32, 0x00033303#32, 0x01b2fe33#32,
   0x01c3b023#32, 0x00030293#32, 0xfbdff06f#32]

shrincs_block rowMarkGate := symRun {} (batchRowMarkCode.take 1) 0x1000#64 1
shrincs_block rowMarkStep := symRun {} (batchRowMarkCode.drop 1) 0x1000#64 17

private theorem row_mark_gate {image : Image} {entry : Word}
    (hc : CodeAt image entry batchRowMarkCode) (s : MachineState) (hp : s.pc = entry) :
    ∃ t, Steps image s 1 1 t ∧
      t.pc = (if s.getReg .x5 = 0 then entry+72 else entry+4) ∧
      RegsPreserved [] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  have code := CodeAt.sub hc 0 1 (by decide)
  rw [show entry+BitVec.ofNat 64 (4*0) = entry from BitVec.add_zero entry] at code
  refine ⟨_,symRun_reloc rowMarkGate rfl code s hp trivial,?_,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩
  rw [SymState.toState_pc]
  change (if s.getReg .x5 == 0#64 then 4168#64 else 4100#64) + (entry-4096#64) = _
  by_cases zero : s.getReg .x5 = 0#64
  · simpa [zero] using bv_reloc_pc0 entry 72
  · simpa [zero] using bv_reloc_pc0 entry 4

private theorem row_mark_step {image : Image} {entry : Word}
    (hc : CodeAt image entry batchRowMarkCode) (s : MachineState) (hp : s.pc = entry+4)
    {eb links marks count rights j : Nat} {F : List PEnt}
    (e8 : eb%8 = 0) (l8 : links%8 = 0) (m8 : marks%8 = 0)
    (eB : eb+24*count ≤ MEMORY_BYTES) (lB : links+8*count ≤ MEMORY_BYTES)
    (mB : marks+8*rights ≤ MEMORY_BYTES)
    (hj : j < count) (valid : j < F.length) (hy : (F.getD j default).ri < rights)
    (head : s.getReg .x5 = BitVec.ofNat 64 (j+1))
    (entries : s.getReg .x11 = BitVec.ofNat 64 eb)
    (next : s.getReg .x16 = BitVec.ofNat 64 links)
    (base : s.getReg .x25 = BitVec.ofNat 64 marks)
    (stored : Lws s eb F) :
    ∃ t, Steps image s 17 17 t ∧ t.pc = entry ∧
      t.getReg .x5 = s.getMem (BitVec.ofNat 64 (links+8*j)) ∧
      RegsPreserved [.x5,.x6,.x7,.x28] s t ∧
      ∀ p, t.getMem p = if p = BitVec.ofNat 64 (marks+8*(F.getD j default).ri)
        then s.getReg .x5 &&& s.getReg .x27 else s.getMem p := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have code : CodeAt image (entry+4) (batchRowMarkCode.drop 1) := CodeAt.sub hc 1 17 (by decide)
  have addr : s.getReg .x11 + ((((s.getReg .x5 + 18446744073709551615#64) <<< 1) +
        s.getReg .x5 + 18446744073709551615#64) <<< 3) + 16#64 =
      BitVec.ofNat 64 (eb+24*j+16) := by
    have assoc : (((s.getReg .x5 + 18446744073709551615#64) <<< (1 : Nat)) +
        s.getReg .x5) + 18446744073709551615#64 =
        ((s.getReg .x5 + 18446744073709551615#64) <<< (1 : Nat)) +
          (s.getReg .x5 + 18446744073709551615#64) := BitVec.add_assoc ..
    rw [assoc,head,entries,sub8 _ (by decide),bv_shl_ofNat_eq _ 1 (by omega) (by omega),
      ad8,bv_shl_ofNat_eq _ 3 (by omega) (by omega),ad8,ad8]
    congr 1
    omega
  have ma : s.getReg .x25 + riA (s.getMem (BitVec.ofNat 64 (eb+24*j+16))) =
      BitVec.ofNat 64 (marks+8*(F.getD j default).ri) := by
    obtain ⟨v,lo,_⟩ := stored j valid
    rw [base,riA_eq,ad8]
    unfold lw at v
    rw [v]
    congr 1
    omega
  have na : s.getReg .x16 + ((s.getReg .x5 + 18446744073709551615#64) <<< 3) =
      BitVec.ofNat 64 (links+8*j) := by
    rw [next,head,sub8 _ (by decide),bv_shl_ofNat_eq _ 3 (by omega) (by omega),ad8]
    congr 1
    omega
  have run := symRun_reloc rowMarkStep rfl code s hp (by
    simp only [Result.obligs,rowMarkStep.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      evA,evL _ 1 (by decide),evL _ 3 (by decide),evL _ 32 (by decide),
      evR _ 48 (by decide),BitVec.add_zero]
    rw [addr,ma,na]
    exact ⟨ok (by omega) (by omega),ok (by omega) (by omega),ok (by omega) (by omega)⟩)
  refine ⟨_,run,?_,?_,SymState.regsPreserved rfl s _,?_⟩
  · rw [SymState.toState_pc]
    change 4092#64 + (entry+4-4096#64) = entry
    rw [show 4092#64 = 4096#64 + -4#64 by decide, bv_reloc_pc0, BitVec.add_assoc]
    simp
  · simp only [SymState.toState_getReg,rowMarkStep.res,RegFile.get,E.eval,evA,evL _ 3 (by decide)]
    rw [na]
  · intro p
    simp only [SymState.toState_getMem,rowMarkStep.res,memEval,Addr.eval,E.eval,evA,evN,
      evL _ 1 (by decide),evL _ 3 (by decide),evL _ 32 (by decide),evR _ 48 (by decide),BitVec.add_zero]
    rw [addr,ma]

def BatchMarkLinks (s : MachineState) (links : Nat) : Nat → List Nat → Prop
  | head, [] => head = 0
  | head, j :: rest =>
    head = j+1 ∧ BatchMarkLinks s links
      (s.getMem (BitVec.ofNat 64 (links+8*j))).toNat rest

private theorem BatchMarkLinks.congr {s t : MachineState} {links : Nat} :
    ∀ {xs : List Nat} {head : Nat}, BatchMarkLinks s links head xs →
      (∀ j ∈ xs, t.getMem (BitVec.ofNat 64 (links+8*j)) =
        s.getMem (BitVec.ofNat 64 (links+8*j))) →
      BatchMarkLinks t links head xs
  | [], _, h, _ => h
  | j :: rest, _, h, keep => ⟨h.1, by
    rw [keep j List.mem_cons_self]
    exact h.2.congr fun k hk => keep k (List.mem_cons_of_mem _ hk)⟩

private theorem BatchMarkLinks.head {s : MachineState} {links head : Nat} {xs : List Nat}
    (h : BatchMarkLinks s links head xs) : head = hd1 xs := by
  cases xs with | nil => exact h | cons _ _ => exact h.1

structure BatchMarkSpace (eb links marks count rights : Nat) : Prop where
  entryAlign : eb%8 = 0
  linkAlign : links%8 = 0
  markAlign : marks%8 = 0
  entryBound : eb+24*count ≤ MEMORY_BYTES
  linkBound : links+8*count ≤ MEMORY_BYTES
  markBound : marks+8*rights ≤ MEMORY_BYTES
  entrySeparate : eb+24*count ≤ marks ∨ marks+8*rights ≤ eb
  linkSeparate : links+8*count ≤ marks ∨ marks+8*rights ≤ links

structure BatchMarkAt (s : MachineState) (eb links marks : Nat) (F : List PEnt)
    (xs : List Nat) (on : Bool) : Prop where
  head : s.getReg .x5 = BitVec.ofNat 64 (hd1 xs)
  entries : s.getReg .x11 = BitVec.ofNat 64 eb
  next : s.getReg .x16 = BitVec.ofNat 64 links
  base : s.getReg .x25 = BitVec.ofNat 64 marks
  mask : s.getReg .x27 = (if on then -1#64 else 0#64)
  stored : Lws s eb F
  chain : BatchMarkLinks s links (hd1 xs) xs

theorem batch_row_mark_run {image : Image} {entry : Word}
    (hc : CodeAt image entry batchRowMarkCode)
    {eb links marks rights : Nat} {F : List PEnt}
    (space : BatchMarkSpace eb links marks F.length rights)
    (right : ∀ j < F.length, (F.getD j default).ri < rights)
    (xs : List Nat) (valid : ∀ j ∈ xs, j < F.length) {on : Bool}
    (s : MachineState) (hp : s.pc = entry) (state : BatchMarkAt s eb links marks F xs on)
    {f : Nat → Nat} (old : Wds s marks rights f) :
    ∃ t, Steps image s (18*xs.length+1) (18*xs.length+1) t ∧ t.pc = entry+72 ∧
      RegsPreserved [.x5,.x6,.x7,.x28] s t ∧ t.getReg .x5 = 0#64 ∧
      Wds t marks rights (xs.foldl (fun g j =>
        Function.update g (F.getD j default).ri (if on then j+1 else 0)) f) ∧
      MemEqOutside [(marks,marks+8*rights)] s t := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  induction xs generalizing s f with
  | nil =>
    obtain ⟨t,run,pt,regs,mem⟩ := row_mark_gate hc s hp
    have zero : s.getReg .x5 = 0#64 := state.head
    exact ⟨t,run,by simpa [zero] using pt,fun r _ => regs r (by simp),
      (regs _ (by decide)).trans zero,fun j hj => (mem _).trans (old j hj),fun p _ => mem p⟩
  | cons j xs ih =>
    have hj := valid j List.mem_cons_self
    have hy := right j hj
    have hhead : s.getReg .x5 = BitVec.ofNat 64 (j+1) := state.head
    have nz : s.getReg .x5 ≠ 0#64 := by
      intro eq
      have n := congrArg BitVec.toNat (hhead.symm.trans eq)
      rw [bv_ofNat_toNat_of_lt (by have := space.entryBound; omega)] at n
      exact Nat.succ_ne_zero j n
    obtain ⟨u,gate,pu,gu,mu⟩ := row_mark_gate hc s hp
    obtain ⟨v,step,pv,vhead,gv,mv⟩ := row_mark_step hc u (by simpa [nz] using pu)
      space.entryAlign space.linkAlign space.markAlign space.entryBound space.linkBound
      space.markBound hj hj hy ((gu _ (by decide)).trans hhead)
      ((gu _ (by decide)).trans state.entries) ((gu _ (by decide)).trans state.next)
      ((gu _ (by decide)).trans state.base) (fun k hk => by unfold lw; rw [mu]; exact state.stored k hk)
    let y := (F.getD j default).ri
    let value := if on then j+1 else 0
    have word : u.getReg .x5 &&& u.getReg .x27 = BitVec.ofNat 64 value := by
      rw [gu _ (by decide),gu _ (by decide),hhead,state.mask]
      cases on
      · exact BitVec.and_zero
      · exact BitVec.and_allOnes
    have mem : ∀ p, v.getMem p = if p = BitVec.ofNat 64 (marks+8*y)
        then BitVec.ofNat 64 value else s.getMem p := by
      intro p
      rw [mv,word,mu]
    have outside : MemEqOutside [(marks,marks+8*rights)] s v :=
      out1 mem (by have := space.markBound; omega) (by omega) (by omega)
    have keepEntry (k : Nat) (hk : k < F.length) : lw v eb k = lw s eb k := by
      unfold lw
      apply congrArg BitVec.toNat
      apply outside
      intro range h
      rw [List.mem_singleton.mp h,tn (by have := space.entryBound; omega)]
      obtain h | h := space.entrySeparate <;> (dsimp only; omega)
    have keepLink (k : Nat) (hk : k < F.length) :
        v.getMem (BitVec.ofNat 64 (links+8*k)) = s.getMem (BitVec.ofNat 64 (links+8*k)) := by
      apply outside
      intro range h
      rw [List.mem_singleton.mp h,tn (by have := space.linkBound; omega)]
      obtain h | h := space.linkSeparate <;> (dsimp only; omega)
    have links' : BatchMarkLinks s links (hd1 (j::xs)) (j::xs) := state.chain
    have tail := links'.2
    have regs : RegsPreserved [.x5,.x6,.x7,.x28] s v :=
      gu.trans gv (by decide) (by decide)
    have state' : BatchMarkAt v eb links marks F xs on := by
      refine ⟨?_,(regs _ (by decide)).trans state.entries,(regs _ (by decide)).trans state.next,
        (regs _ (by decide)).trans state.base,(regs _ (by decide)).trans state.mask,
        fun k hk => ?_,?_⟩
      · rw [vhead,mu,← tail.head,BitVec.ofNat_toNat,BitVec.setWidth_eq]
      · rw [keepEntry k hk]; exact state.stored k hk
      · exact tail.head ▸ tail.congr (fun k hk => keepLink k (valid k (List.mem_cons_of_mem _ hk)))
    have old' : Wds v marks rights (Function.update f y value) := by
      intro k hk
      rw [mem]
      by_cases eq : k = y
      · subst k
        rw [if_pos rfl,Function.update_self]
      · rw [if_neg (ne' (by have := space.markBound; omega)
          (by have := space.markBound; omega) (by omega)),Function.update_of_ne eq,old k hk]
    obtain ⟨t,rest,pt,gt,head,words,frame⟩ :=
      ih (fun k hk => valid k (List.mem_cons_of_mem _ hk)) v pv state' old'
    have run := (gate.trans step).trans rest
    have cycles : 1+17+(18*xs.length+1) = 18*(j::xs).length+1 := by simp; omega
    rw [cycles] at run
    exact ⟨t,run,pt,regs.trans gt (by decide) (by decide),head,words,outside.trans frame⟩

theorem batch_row_marks {image : Image} {entry : Word}
    (hc : CodeAt image entry batchRowMarkCode)
    {eb links marks rights x : Nat} {F : List PEnt}
    (space : BatchMarkSpace eb links marks F.length rights)
    (right : ∀ j < F.length, (F.getD j default).ri < rights)
    (distinct : (F.map ixs).Nodup) {on : Bool}
    (s : MachineState) (hp : s.pc = entry) (state : BatchMarkAt s eb links marks F (withL F x) on)
    (old : Wds s marks rights (if on then fun _ => 0 else mark F x)) :
    ∃ t, Steps image s (18*(withL F x).length+1) (18*(withL F x).length+1) t ∧
      t.pc = entry+72 ∧ RegsPreserved [.x5,.x6,.x7,.x28] s t ∧ t.getReg .x5 = 0#64 ∧
      Wds t marks rights (if on then mark F x else fun _ => 0) ∧
      MemEqOutside [(marks,marks+8*rights)] s t := by
  obtain ⟨t,run,pt,regs,head,words,mem⟩ :=
    batch_row_mark_run hc space right (withL F x) (fun _ hj => (mem_withL.1 hj).1)
      s hp state old
  refine ⟨t,run,pt,regs,head,fun y hy => ?_,mem⟩
  have w := words y hy
  cases on
  · simpa only [Bool.false_eq_true,if_false,unmark_loop] using w
  · simpa only [if_true,mark_loop distinct] using w

private def rowMarkOnCode : List (BitVec 32) := [0xfff00d93#32, 0x0080006f#32]
private def rowMarkOffCode : List (BitVec 32) := [0x00000d93#32]

private def rowMarkArgsCode : List (BitVec 32) :=
  [0x01013583#32, 0x02813803#32, 0x03013e83#32, 0xfff60293#32, 0x00329293#32,
   0x005e82b3#32, 0x0002b283#32]

def batchRowMarkCallbacksCode :=
  rowMarkOnCode ++ rowMarkOffCode ++ rowMarkArgsCode ++ batchRowMarkCode ++ [0x00008067#32]

shrincs_block rowMarkOn := symRun {} rowMarkOnCode 0x1000#64 2
shrincs_block rowMarkOff := symRun {} rowMarkOffCode 0x1000#64 1
shrincs_block rowMarkArgs := symRun {} rowMarkArgsCode 0x1000#64 7

private theorem row_mark_mode {image : Image} {entry : Word}
    (hc : CodeAt image entry batchRowMarkCallbacksCode) (on : Bool)
    (s : MachineState) (hp : s.pc = entry + (if on then 0 else 8)) :
    ∃ t, Steps image s (if on then 2 else 1) (if on then 2 else 1) t ∧
      t.pc = entry+12 ∧ t.getReg .x27 = (if on then -1#64 else 0#64) ∧
      RegsPreserved [.x27] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  cases on
  · have code : CodeAt image (entry+8) rowMarkOffCode := CodeAt.sub hc 2 1 (by decide)
    exact ⟨_,symRun_reloc rowMarkOff rfl code s hp trivial,bv_reloc_off entry 8 4100 12 rfl,
      rfl,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  · have code : CodeAt image entry rowMarkOnCode := by
      have cut := CodeAt.sub hc 0 2 (by decide)
      rwa [show entry+BitVec.ofNat 64 (4*0) = entry from BitVec.add_zero entry] at cut
    rw [show (entry + (if true then 0 else 8) : Word) = entry from BitVec.add_zero entry] at hp
    exact ⟨_,symRun_reloc rowMarkOn rfl code s hp trivial,bv_reloc_pc0 entry 12,
      rfl,SymState.regsPreserved rfl s _,fun _ => rfl⟩

structure BatchMarkArgs (s : MachineState) (sp eb links heads x head : Nat) : Prop where
  stack : s.getReg .x2 = BitVec.ofNat 64 sp
  left : s.getReg .x12 = BitVec.ofNat 64 (x+1)
  entries : s.getMem (BitVec.ofNat 64 (sp+16)) = BitVec.ofNat 64 eb
  next : s.getMem (BitVec.ofNat 64 (sp+40)) = BitVec.ofNat 64 links
  table : s.getMem (BitVec.ofNat 64 (sp+48)) = BitVec.ofNat 64 heads
  headWord : s.getMem (BitVec.ofNat 64 (heads+8*x)) = BitVec.ofNat 64 head

private theorem row_mark_args {image : Image} {entry : Word}
    (hc : CodeAt image entry rowMarkArgsCode) (s : MachineState) (hp : s.pc = entry)
    {sp eb links heads x head : Nat} (sa : sp%8 = 0) (sb : sp+56 ≤ MEMORY_BYTES)
    (ha : heads%8 = 0) (hb : heads+8*(x+1) ≤ MEMORY_BYTES)
    (args : BatchMarkArgs s sp eb links heads x head) :
    ∃ t, Steps image s 7 7 t ∧ t.pc = entry+28 ∧ t.getReg .x5 = BitVec.ofNat 64 head ∧
      t.getReg .x11 = BitVec.ofNat 64 eb ∧ t.getReg .x16 = BitVec.ofNat 64 links ∧
      RegsPreserved [.x5,.x11,.x16,.x29] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have e : s.getReg .x2+16#64 = BitVec.ofNat 64 (sp+16) := by rw [args.stack,ad8]
  have n : s.getReg .x2+40#64 = BitVec.ofNat 64 (sp+40) := by rw [args.stack,ad8]
  have a : s.getReg .x2+48#64 = BitVec.ofNat 64 (sp+48) := by rw [args.stack,ad8]
  have h : s.getMem (s.getReg .x2+48#64) +
      ((s.getReg .x12 + 18446744073709551615#64) <<< (3 : Nat)) =
      BitVec.ofNat 64 (heads+8*x) := by
    rw [a,args.table,args.left,sub8 _ (by decide),bv_shl_ofNat_eq _ 3 (by omega) (by omega),ad8]
    congr 1
    omega
  have run := symRun_reloc rowMarkArgs rfl hc s hp (by
    simp only [Result.obligs,rowMarkArgs.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,evA,
      evL _ 3 (by decide),BitVec.add_zero]
    rw [h,a,n,e]
    exact ⟨ok (by omega) (by omega),ok (by omega) (by omega),ok (by omega) (by omega),
      ok (by omega) (by omega)⟩)
  refine ⟨_,run,bv_reloc_pc0 entry 28,?_,?_,?_,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  · simp only [SymState.toState_getReg,rowMarkArgs.res,RegFile.get,E.eval,evA,evL _ 3 (by decide)]
    rw [h,args.headWord]
  · simp only [SymState.toState_getReg,rowMarkArgs.res,RegFile.get,E.eval,evA]
    rw [e,args.entries]
  · simp only [SymState.toState_getReg,rowMarkArgs.res,RegFile.get,E.eval,evA]
    rw [n,args.next]

theorem batch_row_mark_callback_indexed {image : Image} {entry ret : Word}
    (hc : CodeAt image entry batchRowMarkCallbacksCode)
    {sp eb links heads marks rights x storedX : Nat} {F : List PEnt}
    (space : BatchMarkSpace eb links marks F.length rights)
    (right : ∀ j < F.length, (F.getD j default).ri < rights)
    (distinct : (F.map ixs).Nodup) (on : Bool)
    (s : MachineState) (hp : s.pc = entry + (if on then 0 else 8))
    (sa : sp%8 = 0) (sb : sp+56 ≤ MEMORY_BYTES)
    (ha : heads%8 = 0) (hb : heads+8*(x+1) ≤ MEMORY_BYTES)
    (args : BatchMarkArgs s sp eb links heads x (hd1 (withL F storedX)))
    (base : s.getReg .x25 = BitVec.ofNat 64 marks)
    (stored : Lws s eb F) (chain : BatchMarkLinks s links (hd1 (withL F storedX)) (withL F storedX))
    (old : Wds s marks rights (if on then fun _ => 0 else mark F storedX))
    (ra : s.getReg .x1 &&& ~~~1#64 = ret) :
    let n := 18*(withL F storedX).length + (if on then 11 else 10)
    ∃ t, Steps image s n n t ∧ t.pc = ret ∧
      RegsPreserved [.x5,.x6,.x7,.x11,.x16,.x27,.x28,.x29] s t ∧
      Wds t marks rights (if on then mark F storedX else fun _ => 0) ∧
      MemEqOutside [(marks,marks+8*rights)] s t := by
  obtain ⟨u,mode,pu,mask,gu,mu⟩ := row_mark_mode hc on s hp
  have ac : CodeAt image (entry+12) rowMarkArgsCode := CodeAt.sub hc 3 7 (by decide)
  have au : BatchMarkArgs u sp eb links heads x (hd1 (withL F storedX)) :=
    ⟨(gu _ (by decide)).trans args.stack,(gu _ (by decide)).trans args.left,
      (mu _).trans args.entries,(mu _).trans args.next,(mu _).trans args.table,
      (mu _).trans args.headWord⟩
  obtain ⟨v,load,pv,head,entries,next,gv,mv⟩ := row_mark_args ac u pu sa sb ha hb au
  have mc : CodeAt image (entry+40) batchRowMarkCode := CodeAt.sub hc 10 18 (by decide)
  have start : v.pc = entry+40 := pv.trans (BitVec.add_assoc ..)
  have atMarks : BatchMarkAt v eb links marks F (withL F storedX) on := by
    refine ⟨head,entries,next,?_,(gv _ (by decide)).trans mask,?_,?_⟩
    · exact (gv _ (by decide)).trans ((gu _ (by decide)).trans base)
    · intro j hj
      unfold lw
      rw [mv,mu]
      exact stored j hj
    · exact chain.congr (fun _ _ => (mv _).trans (mu _))
  obtain ⟨w,run,pw,gw,_,words,mw⟩ :=
    batch_row_marks mc space right distinct v start atMarks
      (fun j hj => (mv _).trans ((mu _).trans (old j hj)))
  have g : RegsPreserved [.x5,.x6,.x7,.x11,.x16,.x27,.x28,.x29] s w :=
    (gu.trans gv (c := [.x5,.x6,.x11,.x16,.x27,.x29]) (by decide) (by decide)).trans
      gw (by decide) (by decide)
  have finish := Steps.of_ret hc 28 rfl w (pw.trans (BitVec.add_assoc ..))
  let t := w.setPC (w.getReg .x1 &&& ~~~1#64)
  have cost : (if on then 2 else 1) + 7 + (18*(withL F storedX).length+1) + 1 =
      18*(withL F storedX).length + (if on then 11 else 10) := by cases on <;> simp <;> omega
  have all := ((mode.trans load).trans run).trans finish
  rw [cost] at all
  exact ⟨t,all,by change w.getReg .x1 &&& ~~~1#64 = ret; rw [g _ (by decide),ra],
    g,words,fun p hp => (mw p hp).trans ((mv p).trans (mu p))⟩

theorem batch_row_mark_callback_run {image : Image} {entry ret : Word}
    (hc : CodeAt image entry batchRowMarkCallbacksCode)
    {sp eb links heads marks rights x : Nat} {F : List PEnt}
    (space : BatchMarkSpace eb links marks F.length rights)
    (right : ∀ j < F.length, (F.getD j default).ri < rights)
    (distinct : (F.map ixs).Nodup) (on : Bool)
    (s : MachineState) (hp : s.pc = entry + (if on then 0 else 8))
    (sa : sp%8 = 0) (sb : sp+56 ≤ MEMORY_BYTES)
    (ha : heads%8 = 0) (hb : heads+8*(x+1) ≤ MEMORY_BYTES)
    (args : BatchMarkArgs s sp eb links heads x (hd1 (withL F x)))
    (base : s.getReg .x25 = BitVec.ofNat 64 marks)
    (stored : Lws s eb F) (chain : BatchMarkLinks s links (hd1 (withL F x)) (withL F x))
    (old : Wds s marks rights (if on then fun _ => 0 else mark F x))
    (ra : s.getReg .x1 &&& ~~~1#64 = ret) :
    let n := 18*(withL F x).length + (if on then 11 else 10)
    ∃ t, Steps image s n n t ∧ t.pc = ret ∧
      RegsPreserved [.x5,.x6,.x7,.x11,.x16,.x27,.x28,.x29] s t ∧
      Wds t marks rights (if on then mark F x else fun _ => 0) ∧
      MemEqOutside [(marks,marks+8*rights)] s t :=
  batch_row_mark_callback_indexed hc space right distinct on s hp sa sb ha hb args base stored chain old ra

theorem BatchMarkLinks.of_legacy {s : MachineState} :
    ∀ {xs : List Nat} {h : Nat}, Lk s h xs → BatchMarkLinks s aHN h xs
  | [], _, h => h
  | _ :: _, _, h => ⟨h.1,of_legacy h.2⟩

theorem batch_legacy_mark_head {s : MachineState} {F : List PEnt} {nx x : Nat}
    (heads : HlI s F nx 0) (hx : x < nx) :
    s.getMem (BitVec.ofNat 64 (aHL+8*x)) = BitVec.ofNat 64 (hd1 (withL F x)) ∧
      BatchMarkLinks s aHN (hd1 (withL F x)) (withL F x) := by
  have chain := BatchMarkLinks.of_legacy (wl_zero F x ▸ heads x hx)
  have eq := chain.head
  refine ⟨?_,eq ▸ chain⟩
  rw [← eq,BitVec.ofNat_toNat,BitVec.setWidth_eq]

def batchLeftReloadCode : List (BitVec 32) := [0x00018513#32]
shrincs_block batchLeftReload := symRun {} batchLeftReloadCode 0x1000#64 1

theorem batch_left_resume_run {image : Image} {entry gate : Word} {w : BitVec 32} {off : BitVec 21}
    (reload : CodeAt image entry batchLeftReloadCode)
    (advance : CodeAt image (entry+4) batchLeftAdvanceCode)
    (back : CodeAt image (entry+28) [w])
    (dec : decodeInstruction w = some (.base (.JAL .x0 off)))
    (target : entry+28+signExtend21 off = gate)
    (s : MachineState) (hp : s.pc = entry) {eb x : Nat} (L : List Nat)
    (align : eb%8 = 0) (bound : eb+24*(x+1) ≤ MEMORY_BYTES)
    (base : s.getReg .x3 = BitVec.ofNat 64 eb) (idx : s.getReg .x12 = BitVec.ofNat 64 (x+1))
    (chain : Chain 32 s eb (x::L)) :
    ∃ t, Steps image s 8 8 t ∧ t.pc = gate ∧
      t.getReg .x10 = BitVec.ofNat 64 eb ∧ t.getReg .x12 = BitVec.ofNat 64 (hd1 L) ∧
      Chain 32 t eb L ∧ RegsPreserved [.x10,.x12,.x15,.x16] s t ∧
      ∀ p, t.getMem p = s.getMem p := by
  have load := symRun_reloc batchLeftReload rfl reload s hp trivial
  let u := batchLeftReload.res.st.toState s (batchLeftReload.res.pc.eval s + (entry-4096#64))
  have gu : RegsPreserved [.x10] s u := SymState.regsPreserved rfl s _
  have x10 : u.getReg .x10 = s.getReg .x3 := rfl
  obtain ⟨v,run,pv,head,tail,gv,mem⟩ := batch_left_advance_run advance u (bv_reloc_pc0 entry 4)
    L align bound (x10.trans base) ((gu _ (by decide)).trans idx)
    (Chain.congr (s := s) (fun _ _ => rfl) chain)
  have pc : v.pc = entry+28 := pv.trans (BitVec.add_assoc ..)
  have fetch' : fetch image v = some (.base (.JAL .x0 off)) :=
    (CodeAt.fetch_at back 0 w rfl v (by simpa using pc)).trans dec
  have jump : ordinaryStep v (.base (.JAL .x0 off)) = some (v.setPC gate) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,pc]
    exact congrArg v.setPC target
  have finish := Steps.step fetch' jump (Steps.refl _)
  exact ⟨_,(load.trans run).trans finish,rfl,(gv _ (by decide)).trans (x10.trans base),head,
    Chain.congr (s := v) (fun _ _ => rfl) tail,gu.trans gv (by decide) (by decide),mem⟩

theorem batch_left_clear_resume_run {image : Image} {entry resume gate : Word}
    {w : BitVec 32} {off : BitVec 21}
    (callbacks : CodeAt image entry batchRowMarkCallbacksCode)
    (reload : CodeAt image resume batchLeftReloadCode)
    (advance : CodeAt image (resume+4) batchLeftAdvanceCode)
    (back : CodeAt image (resume+28) [w])
    (dec : decodeInstruction w = some (.base (.JAL .x0 off)))
    (target : resume+28+signExtend21 off = gate)
    {sp eb links heads marks rights left cap x storedX : Nat} {F : List PEnt}
    (space : BatchMarkSpace eb links marks F.length rights)
    (right : ∀ j < F.length, (F.getD j default).ri < rights)
    (distinct : (F.map ixs).Nodup) (s : MachineState) (hp : s.pc = entry+8)
    (sa : sp%8 = 0) (sb : sp+56 ≤ MEMORY_BYTES)
    (ha : heads%8 = 0) (hb : heads+8*(x+1) ≤ MEMORY_BYTES)
    (args : BatchMarkArgs s sp eb links heads x (hd1 (withL F storedX)))
    (base : s.getReg .x25 = BitVec.ofNat 64 marks)
    (stored : Lws s eb F) (linksAt : BatchMarkLinks s links (hd1 (withL F storedX)) (withL F storedX))
    (old : Wds s marks rights (mark F storedX))
    (ra : s.getReg .x1 &&& ~~~1#64 = resume)
    (L : List Nat) (align : left%8 = 0) (bound : left+24*cap ≤ MEMORY_BYTES)
    (valid : ∀ y ∈ x::L, y < cap)
    (separate : left+24*cap ≤ marks ∨ marks+8*rights ≤ left)
    (leftBase : s.getReg .x3 = BitVec.ofNat 64 left)
    (chain : Chain 32 s left (x::L)) :
    let n := 18*(withL F storedX).length + 18
    ∃ t, Steps image s n n t ∧ t.pc = gate ∧
      t.getReg .x10 = BitVec.ofNat 64 left ∧ t.getReg .x12 = BitVec.ofNat 64 (hd1 L) ∧
      Chain 32 t left L ∧ Wds t marks rights (fun _ => 0) ∧
      RegsPreserved [.x5,.x6,.x7,.x10,.x11,.x12,.x15,.x16,.x27,.x28,.x29] s t ∧
      MemEqOutside [(marks,marks+8*rights)] s t := by
  obtain ⟨u, clear, pu, gu, zero, mu⟩ :=
    batch_row_mark_callback_indexed callbacks space right distinct false s hp sa sb ha hb
      args base stored linksAt old ra
  have access (y : Nat) (hy : y ∈ x::L) :
      left+24*y+16 < 2^64 ∧ (left+24*y+16 < marks ∨ marks+8*rights ≤ left+24*y+16) := by
    have vy := valid y hy
    have mem : MEMORY_BYTES = 2^24 := rfl
    rcases separate with h | h <;> omega
  have uc : Chain 32 u left (x::L) := by
    apply Chain.congr _ chain
    intro y hy
    have ⟨fit, outside⟩ := access y hy
    unfold fld lw
    rw [mu]
    intro p member
    simp only [List.mem_singleton] at member
    subst p
    simpa only [bv_ofNat_toNat_of_lt fit] using outside
  have xBound := valid x (List.mem_cons_self ..)
  obtain ⟨t, onward, pt, tbase, tidx, tail, gt, mt⟩ :=
    batch_left_resume_run reload advance back dec target u pu L align (by omega)
      ((gu .x3 (by decide)).trans leftBase) ((gu .x12 (by decide)).trans args.left) uc
  refine ⟨t, (clear.trans onward).of_eq (by simp) (by simp), pt,
    tbase, tidx, tail, ?_, gu.trans gt (by decide) (by decide), ?_⟩
  · intro j hj
    exact (mt _).trans (zero j hj)
  · intro p outside
    exact (mt p).trans (mu p outside)

end ShrincsGolfCandidate.S2769.Machine.Sr.Packed
