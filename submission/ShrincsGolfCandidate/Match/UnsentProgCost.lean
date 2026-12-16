-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.UnsentProg

/-! Indexed offers. The good-table bound uses ordered query equality, including
guard reads. The hard bound remains valid after a delayed twin. -/

namespace ShrincsGolfCandidate.S2769.BudU

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Signer ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud ShrincsGolfCandidate.S2769.SearchP
open ShrincsGolfCandidate.S2795.Red (asked)
open ShrincsGolfCandidate.S2795.Scheme (compBlocks hQuery evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2795.Budgets (OnlyQueries onlyQueries_pure onlyQueries_hQuery onlyQueries_bind)

/-- The properties used to transfer the stopped search budget. -/
structure ProgU (U : WordFn) : Prop where
  same : ∀ h c A (t : Tr) k, 0 < t.cap →
    evalWithAnswerFn h (U c A t k) = evalWithAnswerFn h (askU fullU c A t k)
  only : ∀ {P : Query → Prop} {c : Ctx}, (∀ k i n a b, P (c.ask k i n a b)) →
    (∀ k i a, OnlyQueries P (c.finish k i a)) → ∀ A t k, OnlyQueries P (U c A t k)
  good : ∀ h c A t k, WFt t → Gd h c t k 0 →
    compBlocks h (U c A t k) ≤ compBlocks h (fullU c A t k)
  cap : ∀ h c A (t : Tr) k w, Bud.One c → Weigh h c w → 0 < t.cap →
    compBlocks h (U c A t k) ≤ t.cap + t.lazyHard w k

namespace Prog

section
variable {P : Query → Prop} {c : Ctx} (hc : ∀ k i n a b, P (c.ask k i n a b))
variable (hf : ∀ k i a, OnlyQueries P (c.finish k i a))
include hc hf

theorem only_askP (k i : Nat) (l r : PSt) (p : Nat × Nat) : OnlyQueries P (askP c k i l r p) :=
  onlyQueries_bind ((onlyQueries_hQuery _ _).mpr (hc _ _ _ _ _)) fun a =>
    onlyQueries_bind (hf k i a) fun _ => onlyQueries_pure _ _
theorem only_tipP (k i n : Nat) : OnlyQueries P (tipP c k i n) :=
  onlyQueries_bind ((onlyQueries_hQuery _ _).mpr (hc _ _ _ _ _)) fun a =>
    onlyQueries_bind (hf k i a) fun _ => onlyQueries_pure _ _
omit hc hf in
theorem only_fillP {b : Nat} {nl nr : PSt → OracleComp HashSpec (Bool × PSt)} (hl : ∀ s, OnlyQueries P (nl s)) (hr : ∀ s, OnlyQueries P (nr s)) :
    ∀ fuel H, OnlyQueries P (fillP b nl nr fuel H)
  | 0, _ => onlyQueries_pure _ _
  | fuel + 1, H => by
    rw [fillP]
    split_ifs
    · exact onlyQueries_pure _ _
    · refine onlyQueries_bind (hl _) fun y => ?_
      obtain ⟨ok, l'⟩ := y
      dsimp only
      split_ifs
      · exact only_fillP hl hr fuel _
      · exact onlyQueries_pure _ _
    · refine onlyQueries_bind (hr _) fun y => ?_
      obtain ⟨ok, l'⟩ := y
      dsimp only
      split_ifs
      · exact only_fillP hl hr fuel _
      · exact onlyQueries_pure _ _
theorem only_nextP : ∀ t k i s, OnlyQueries P (nextP c t k i s)
  | .tip r, k, i, .tip es => by
    rw [nextP]; split_ifs
    · exact onlyQueries_bind (only_tipP hc hf _ _ _) fun _ => onlyQueries_pure _ _
    · exact onlyQueries_pure _ _
  | .join b n tl tr, k, i, .join es l r s q => by
    rw [nextP]; split_ifs
    · refine onlyQueries_bind (only_fillP (only_nextP tl _ _) (only_nextP tr _ _) _ _) fun y => ?_
      obtain ⟨ok, H⟩ := y
      dsimp only
      split
      · exact onlyQueries_bind (only_askP hc hf _ _ _ _ _) fun _ => onlyQueries_pure _ _
      · exact onlyQueries_pure _ _
    · exact onlyQueries_pure _ _
  | .tip _, _, _, .join .. => onlyQueries_pure _ _
  | .join .., _, _, .tip _ => onlyQueries_pure _ _
omit hf in
theorem only_offP (A : Judge) (k : Nat) (l r : PSt) : ∀ ps n j, OnlyQueries P (offP c A k l r ps n j)
  | [], _, _ => onlyQueries_pure _ _
  | p :: ps, n, j => by
    rw [offP]
    refine onlyQueries_bind ((onlyQueries_hQuery _ _).mpr (hc _ _ _ _ _)) fun a => ?_
    split_ifs
    exacts [onlyQueries_pure _ _, onlyQueries_pure _ _, only_offP A k l r ps _ _]
theorem only_tryP (A : Judge) (b : Nat) (tl tr : Tr) (k : Nat) : ∀ f n j H, OnlyQueries P (tryP c A b tl tr k f n j H)
  | 0, _, _, _ => onlyQueries_pure _ _
  | f + 1, n, j, H => by
    rw [tryP_body]
    refine onlyQueries_bind (only_fillP (only_nextP hc hf tl _ _) (only_nextP hc hf tr _ _) _ _) fun z => ?_
    rw [bodyP]
    by_cases hz : z.1 = true
    · rw [if_pos hz]
      refine onlyQueries_bind (only_offP hc A k _ _ _ _ _) fun o => ?_
      rcases o with (_ | _) | _
      exacts [onlyQueries_pure _ _, onlyQueries_pure _ _, only_tryP A b tl tr k f _ _ _]
    · rw [if_neg hz]; exact onlyQueries_pure _ _
theorem only_fullUP (A : Judge) : ∀ t k, OnlyQueries P (fullUP c A t k)
  | .tip _, _ => onlyQueries_pure _ _
  | .join b _ tl tr, k => only_tryP hc hf A b tl tr k _ _ _ _
end

theorem eval_askU (h : Hash) (c : Ctx) (A : Judge) (t : Tr) (k : Nat) :
    evalWithAnswerFn h (askU fullU c A t k) = (evalWithAnswerFn h (fullU c A t k)).map fun p => (p, h (c.ask k 0 0 p.1.val p.2.val)) := by
  unfold askU
  rw [evalWithAnswerFn_bind]
  cases evalWithAnswerFn h (fullU c A t k) with
  | none => rfl
  | some q => dsimp only; rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]; rfl


theorem prog_fullUP : ProgU fullUP where
  same h c A t k ht := by rw [eval_askU]; exact fullUP_eq h c A t k ht
  only hc hf := only_fullUP hc hf
  good h c A t k wf g := by
    rw [compBlocks_asked, compBlocks_asked, fullUP_good h c A t k wf g]
  cap h c A t k w hc hw ht := by
    cases t with
    | tip _ => exact Nat.zero_le _
    | join b n tl tr => exact fullUP_calls h c A w hc hw b n tl tr k ht

end Prog
end ShrincsGolfCandidate.S2769.BudU
