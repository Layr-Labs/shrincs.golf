/-
EXT stream (extraction / classification). Every call of a verification is at an honest site.

The events of `Scheme.lean` compare a call with "the honest value at its address". The honest structure
of `big/SPEC.md` section 4 has a value at an address only inside the ranges of section 2 (layer below `d`,
key index below `2^(H - o_i)`, input position of a step below `w - 1`, node height between 1 and the
tree height, ...), and the byte framing of section 3 is injective only there. `trace_inRange` shows
that every call of the verifier's trace is inside these ranges, so the events produced by
`Classification.lean` are events at honest sites: the stream that defines the events on raw oracle
inputs can add the range conditions to its definitions and still obtain them from the classification.
-/
import ShrincsGolfCandidate.BigRung.Sec.Extract.Classification

namespace ShrincsGolfCandidate.BigRung.Sec.Extract

/-! ### Ranges inside one object -/

/-- A chain-step call of a child is on a position that has a successor. -/
def ChildCall.InRange {P : Cover.Params} {V : Type*} : ChildCall P V → Prop
  | .step _ _ p _ => p + 1 < P.w
  | .gstep _ p _ => p + 1 < P.w2
  | .grp _ _ => True
  | .pk _ => True

theorem ChildHash.calls_inRange {P : Cover.Params} {V N : Type*} (F : ChildHash P V N)
    (c : Cover.Codeword P) (σ : ChildSig P V) : ∀ call ∈ F.calls c σ, call.InRange := by
  intro call hcall
  rcases ChildHash.mem_calls.1 hcall with ⟨g, hg⟩ | rfl
  · cases hcg : c.1 g with
    | inl a =>
      rcases (ChildHash.mem_groupCalls_inl hcg).1 hg with ⟨i, s, hs, rfl⟩ | rfl | ⟨s, hs, rfl⟩
      · have := (pos_of_mem_walkCalls hs).2
        have hai : (a.1 i : ℕ) < P.w := (a.1 i).isLt
        show s.pos + 1 < P.w
        omega
      · trivial
      · have := (pos_of_mem_walkCalls hs).2
        show s.pos + 1 < P.w2
        omega
    | inr b =>
      obtain ⟨s, hs, rfl⟩ := (ChildHash.mem_groupCalls_inr hcg).1 hg
      have := (pos_of_mem_walkCalls hs).2
      have hb : (b : ℕ) < P.w2 := b.isLt
      show s.pos + 1 < P.w2
      omega
  · trivial

/-- A chain-step call of a one-time key is on a position that has a successor. -/
def OtsCall.InRange {l : ℕ} {V : Type*} (w : Fin l → ℕ) : OtsCall l V → Prop
  | .step c p _ => p + 1 < w c
  | .pk _ => True

theorem OtsHash.calls_inRange {l : ℕ} {V N : Type*} (F : OtsHash l V N) (w : Fin l → ℕ)
    (x : Fin l → ℕ) (sv : Fin l → V) (hx : ∀ c, x c < w c) :
    ∀ call ∈ F.calls w x sv, call.InRange w := by
  intro call hcall
  rcases OtsHash.mem_calls.1 hcall with ⟨c, s, hs, rfl⟩ | rfl
  · have := (pos_of_mem_walkCalls hs).2
    have hxc := hx c
    show s.pos + 1 < w c
    omega
  · trivial

/-! ### Ranges of the scheme -/

namespace Shape

variable (Sh : Shape)

theorem off_le {i j : ℕ} (h : i ≤ j) : Sh.off i ≤ Sh.off j := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact le_rfl
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with hlt | hge
    · exact (ih (by omega)).trans (by rw [off_succ]; omega)
    · obtain rfl : i = j + 1 := by omega
      exact le_rfl

/-- The key of layer `i` of an instance index below `2^H` is below `2^(H - o_i)`. -/
theorem key_lt {idx : ℕ} (hidx : idx < 2 ^ Sh.off Sh.d) {i : ℕ} (hi : i ≤ Sh.d) :
    Sh.key idx i < 2 ^ (Sh.off Sh.d - Sh.off i) := by
  unfold key
  apply Nat.div_lt_of_lt_mul
  rw [← pow_add, Nat.add_sub_cancel' (Sh.off_le hi)]
  exact hidx

/-- A global child index is below `kt n`. -/
theorem gc_lt (t : Fin Sh.kt) {c : ℕ} (hc : c < 2 ^ Sh.a) : Sh.gc t c < Sh.kt * 2 ^ Sh.a := by
  unfold gc
  calc t.val * 2 ^ Sh.a + c < t.val * 2 ^ Sh.a + 2 ^ Sh.a := by omega
    _ = (t.val + 1) * 2 ^ Sh.a := by ring
    _ ≤ Sh.kt * 2 ^ Sh.a := Nat.mul_le_mul_right _ t.isLt

end Shape

/-- The address of a call is one at which the honest structure of this shape has a value (`big/SPEC.md`
section 2): instance below `2^H`, child below `kt n`, layer below `d`, key below `2^(H - o_i)`, node
height between 1 and the tree height with its index inside the level, and a chain-step position that has
a successor. -/
def Call.InRange {Sh : Shape} {P : Cover.Params} {V N Msg Rand DCtr LCtr : Type} :
    Call Sh P V N Msg Rand DCtr LCtr → Prop
  | .mdig _ _ _ => True
  | .fstep idx gc _ _ p _ => idx < 2 ^ Sh.off Sh.d ∧ gc < Sh.kt * 2 ^ Sh.a ∧ p + 1 < P.w
  | .fgrp idx gc _ _ => idx < 2 ^ Sh.off Sh.d ∧ gc < Sh.kt * 2 ^ Sh.a
  | .fgstep idx gc _ p _ => idx < 2 ^ Sh.off Sh.d ∧ gc < Sh.kt * 2 ^ Sh.a ∧ p + 1 < P.w2
  | .fpk idx gc _ => idx < 2 ^ Sh.off Sh.d ∧ gc < Sh.kt * 2 ^ Sh.a
  | .fnode idx e y _ _ => idx < 2 ^ Sh.off Sh.d ∧ 1 ≤ e ∧ e ≤ Sh.a ∧ y < Sh.kt * 2 ^ (Sh.a - e)
  | .froot idx _ => idx < 2 ^ Sh.off Sh.d
  | .odig i q _ _ => i < Sh.d ∧ q < 2 ^ (Sh.off Sh.d - Sh.off i)
  | .ostep i q c p _ => i < Sh.d ∧ q < 2 ^ (Sh.off Sh.d - Sh.off i) ∧ p + 1 < Sh.w i c
  | .opk i q _ => i < Sh.d ∧ q < 2 ^ (Sh.off Sh.d - Sh.off i)
  | .onode i e g _ _ => i < Sh.d ∧ 1 ≤ e ∧ e ≤ Sh.h i ∧ g < 2 ^ (Sh.off Sh.d - Sh.off i - e)

namespace Scheme

variable {Sh : Shape} {P : Cover.Params} {V N D Msg Rand DCtr LCtr Ans : Type}
variable (S : Scheme Sh P V N D Msg Rand DCtr LCtr Ans)

theorem inRange_ofChild {idx gc : ℕ} (hidx : idx < 2 ^ Sh.off Sh.d) (hgc : gc < Sh.kt * 2 ^ Sh.a)
    {c : ChildCall P V} (hc : c.InRange) :
    (Call.ofChild idx gc c : Call Sh P V N Msg Rand DCtr LCtr).InRange := by
  cases c with
  | step g i p v => exact ⟨hidx, hgc, hc⟩
  | grp g e => exact ⟨hidx, hgc⟩
  | gstep g p v => exact ⟨hidx, hgc, hc⟩
  | pk e => exact ⟨hidx, hgc⟩

theorem inRange_ofOts {i q : ℕ} (hi : i < Sh.d) (hq : q < 2 ^ (Sh.off Sh.d - Sh.off i))
    {c : OtsCall (Sh.l i) V} (hc : c.InRange (Sh.w i)) :
    (Call.ofOts i q c : Call Sh P V N Msg Rand DCtr LCtr).InRange := by
  cases c with
  | step c p v => exact ⟨hi, hq, hc⟩
  | pk e => exact ⟨hi, hq⟩

theorem treeCalls_inRange (sel : Selection Sh P) (σ : Sig Sh P V N Rand DCtr LCtr) (t : Fin Sh.kt)
    (hidx : sel.idx < 2 ^ Sh.off Sh.d) (hchild : sel.child t < 2 ^ Sh.a) :
    ∀ c ∈ S.treeCalls (Msg := Msg) sel σ t, c.InRange := by
  intro c hc
  have hgc := Sh.gc_lt t hchild
  rcases (S.mem_treeCalls).1 hc with ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩
  · exact inRange_ofChild hidx hgc (ChildHash.calls_inRange _ _ _ c' hc')
  · obtain ⟨s, hs, hh, hi⟩ := address_of_mem_climbCalls hc'
    refine ⟨hidx, by omega, by omega, ?_⟩
    show c'.index < Sh.kt * 2 ^ (Sh.a - c'.height)
    rw [hi, hh]
    apply Nat.div_lt_of_lt_mul
    have e : 2 ^ (s + 1) * (Sh.kt * 2 ^ (Sh.a - (0 + s + 1))) = Sh.kt * 2 ^ Sh.a := by
      have : Sh.a = (s + 1) + (Sh.a - (0 + s + 1)) := by omega
      conv_rhs => rw [this, pow_add]
      ring
    rw [e]
    exact hgc

theorem forestCalls_inRange (sel : Selection Sh P) (σ : Sig Sh P V N Rand DCtr LCtr)
    (hidx : sel.idx < 2 ^ Sh.off Sh.d) (hchild : ∀ t, sel.child t < 2 ^ Sh.a) :
    ∀ c ∈ S.forestCalls (Msg := Msg) sel σ, c.InRange := by
  intro c hc
  rcases (S.mem_forestCalls).1 hc with ⟨t, ht⟩ | rfl
  · exact S.treeCalls_inRange sel σ t hidx (hchild t) c ht
  · exact hidx

theorem layerCalls_inRange (wf : S.WellFormed) (idx : ℕ) (σ : Sig Sh P V N Rand DCtr LCtr) (i : ℕ)
    (hidx : idx < 2 ^ Sh.off Sh.d) (hi : i < Sh.d) (x : Fin (Sh.l i) → ℕ) (a : Ans)
    (hdec : S.decode i a = some x) :
    ∀ c ∈ S.layerCalls (Msg := Msg) idx σ i x, c.InRange := by
  intro c hc
  have hq := Sh.key_lt hidx (Nat.le_of_lt hi)
  rcases (S.mem_layerCalls).1 hc with ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩
  · exact inRange_ofOts hi hq (OtsHash.calls_inRange _ _ _ _ (wf.decode_lt i a x hdec) c' hc')
  · obtain ⟨s, hs, hh, hidx'⟩ := address_of_mem_climbCalls hc'
    have hoff : Sh.off i + Sh.h i ≤ Sh.off Sh.d := by
      rw [← Sh.off_succ]
      exact Sh.off_le (by omega)
    refine ⟨hi, by omega, by omega, ?_⟩
    show c'.index < 2 ^ (Sh.off Sh.d - Sh.off i - c'.height)
    rw [hidx', hh]
    apply Nat.div_lt_of_lt_mul
    rw [← pow_add]
    have e : s + 1 + (Sh.off Sh.d - Sh.off i - (0 + s + 1)) = Sh.off Sh.d - Sh.off i := by omega
    rw [e]
    exact hq

theorem layersCalls_inRange (wf : S.WellFormed) (idx : ℕ) (σ : Sig Sh P V N Rand DCtr LCtr)
    (hidx : idx < 2 ^ Sh.off Sh.d) :
    ∀ (r i : ℕ) (M : N), i + r ≤ Sh.d → ∀ c ∈ S.layersCalls (Msg := Msg) idx σ i r M, c.InRange := by
  intro r
  induction r with
  | zero =>
    intro i M _ c hc
    simp [layersCalls] at hc
  | succ r ih =>
    intro i M hir c hc
    have hi : i < Sh.d := by omega
    cases hdec : S.decode i (S.odig i (Sh.key idx i) (σ.lctr i) M) with
    | none =>
      simp only [layersCalls, hdec, List.mem_singleton] at hc
      subst hc
      exact ⟨hi, Sh.key_lt hidx (Nat.le_of_lt hi)⟩
    | some x =>
      rw [S.layersCalls_succ hdec] at hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact ⟨hi, Sh.key_lt hidx (Nat.le_of_lt hi)⟩
      · rcases List.mem_append.1 hc with hc | hc
        · exact S.layerCalls_inRange wf idx σ i hidx hi x _ hdec c hc
        · exact ih (i + 1) _ (by omega) c hc

/-- **Every call of a verification is at an honest site**: its address fields are in the ranges in which
the honest structure has a value and the framing is injective. -/
theorem trace_inRange (wf : S.WellFormed) (m : Msg) (σ : Sig Sh P V N Rand DCtr LCtr) :
    ∀ c ∈ S.trace m σ, c.InRange := by
  intro c hc
  cases hsel : S.select (S.mdig σ.dctr σ.R m) with
  | none =>
    simp only [trace, hsel, List.mem_singleton] at hc
    subst hc
    trivial
  | some sel =>
    rw [S.trace_of_select hsel] at hc
    have hidx := wf.select_idx_lt _ sel hsel
    rcases List.mem_cons.1 hc with rfl | hc
    · trivial
    · rcases List.mem_append.1 hc with hc | hc
      · exact S.forestCalls_inRange sel σ hidx (wf.select_child_lt _ sel hsel) c hc
      · exact S.layersCalls_inRange wf sel.idx σ hidx Sh.d 0 _ (by omega) c hc

/-! ### The counters of the digest calls -/

end Scheme

/-- The counter of a digest call is the one the signature carries: `ctr_D` for MDIG, `ctr_i` for the ODIG
call of layer `i`. (No condition on the other classes.) -/
def Call.CtrOf {Sh : Shape} {P : Cover.Params} {V N Msg Rand DCtr LCtr : Type}
    (σ : Sig Sh P V N Rand DCtr LCtr) : Call Sh P V N Msg Rand DCtr LCtr → Prop
  | .mdig ctr _ _ => ctr = σ.dctr
  | .odig i _ ctr _ => ctr = σ.lctr i
  | _ => True

namespace Scheme

variable {Sh : Shape} {P : Cover.Params} {V N D Msg Rand DCtr LCtr Ans : Type}
variable (S : Scheme Sh P V N D Msg Rand DCtr LCtr Ans)

theorem ctrOf_ofChild (σ : Sig Sh P V N Rand DCtr LCtr) (idx gc : ℕ) (c : ChildCall P V) :
    (Call.ofChild idx gc c : Call Sh P V N Msg Rand DCtr LCtr).CtrOf σ := by
  cases c <;> trivial

theorem ctrOf_ofOts (σ : Sig Sh P V N Rand DCtr LCtr) (i q : ℕ) (c : OtsCall (Sh.l i) V) :
    (Call.ofOts i q c : Call Sh P V N Msg Rand DCtr LCtr).CtrOf σ := by
  cases c <;> trivial

theorem layersCalls_ctr (idx : ℕ) (σ : Sig Sh P V N Rand DCtr LCtr) :
    ∀ (r i : ℕ) (M : N), ∀ c ∈ S.layersCalls (Msg := Msg) idx σ i r M, c.CtrOf σ := by
  intro r
  induction r with
  | zero =>
    intro i M c hc
    simp [layersCalls] at hc
  | succ r ih =>
    intro i M c hc
    cases hdec : S.decode i (S.odig i (Sh.key idx i) (σ.lctr i) M) with
    | none =>
      simp only [layersCalls, hdec, List.mem_singleton] at hc
      subst hc
      exact rfl
    | some x =>
      rw [S.layersCalls_succ hdec] at hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact rfl
      · rcases List.mem_append.1 hc with hc | hc
        · rcases (S.mem_layerCalls).1 hc with ⟨c', -, rfl⟩ | ⟨c', -, rfl⟩
          · exact ctrOf_ofOts σ _ _ c'
          · trivial
        · exact ih (i + 1) _ c hc

/-- **The digest calls of a verification carry the counters of the signature**: the only MDIG call has
`ctr_D`, the ODIG call of layer `i` has `ctr_i`. -/
theorem trace_ctr (m : Msg) (σ : Sig Sh P V N Rand DCtr LCtr) : ∀ c ∈ S.trace m σ, c.CtrOf σ := by
  intro c hc
  cases hsel : S.select (S.mdig σ.dctr σ.R m) with
  | none =>
    simp only [trace, hsel, List.mem_singleton] at hc
    subst hc
    exact rfl
  | some sel =>
    rw [S.trace_of_select hsel] at hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact rfl
    · rcases List.mem_append.1 hc with hc | hc
      · rcases (S.mem_forestCalls).1 hc with ⟨t, ht⟩ | rfl
        · rcases (S.mem_treeCalls).1 ht with ⟨c', -, rfl⟩ | ⟨c', -, rfl⟩
          · exact ctrOf_ofChild σ _ _ c'
          · trivial
        · trivial
      · exact S.layersCalls_ctr sel.idx σ Sh.d 0 _ c hc

end Scheme

end ShrincsGolfCandidate.BigRung.Sec.Extract

#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.Scheme.trace_inRange
#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.Scheme.trace_ctr
