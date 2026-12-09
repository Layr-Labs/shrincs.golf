import ShrincsGolfCandidate.Match.UnsentBudMain
import ShrincsGolfCandidate.Match.UnsentProg

/-!
# The signing budget with the program's joint search (`UnsentProgCost.lean`)

`prog_fullUP`: `fullUP` is a `ProgU` (2,760: also in the few-time top), so `V_signS` (`UnsentBudMain.lean`) charges the program for its own calls. After a twin it asks more than `fullU`. A twin means a bad hash, so these calls
count only in the term `errG * z ^ capU l` of `Signer.V_unsent_le`, and `fullUP_calls` keeps them below `capU l`.
-/

namespace ShrincsGolfCandidate.S2769.BudU.Prog

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Signer ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud ShrincsGolfCandidate.S2769.SearchP
open ShrincsGolfCandidate.S2795.Red (asked)
open ShrincsGolfCandidate.S2795.Scheme (compBlocks hQuery evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2795.Budgets (zSign V OnlyQueries onlyQueries_pure onlyQueries_hQuery onlyQueries_bind)

/-! ### Own calls only (as in `SearchP6.lean`) -/

section
variable {P : Query → Prop} {c : Ctx} (hc : ∀ k i n a b, P (c.ask k i n a b))
include hc

theorem only_askP (k i : Nat) (l r : PSt) (p : Nat × Nat) : OnlyQueries P (askP c k i l r p) :=
  onlyQueries_bind ((onlyQueries_hQuery _ _).mpr (hc _ _ _ _ _)) fun _ => onlyQueries_pure _ _
theorem only_tipP (k i n : Nat) : OnlyQueries P (tipP c k i n) :=
  onlyQueries_bind ((onlyQueries_hQuery _ _).mpr (hc _ _ _ _ _)) fun _ => onlyQueries_pure _ _
omit hc in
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
    · exact onlyQueries_bind (only_tipP hc _ _ _) fun _ => onlyQueries_pure _ _
    · exact onlyQueries_pure _ _
  | .join b n tl tr, k, i, .join es l r s q => by
    rw [nextP]; split_ifs
    · refine onlyQueries_bind (only_fillP (only_nextP tl _ _) (only_nextP tr _ _) _ _) fun y => ?_
      obtain ⟨ok, H⟩ := y
      dsimp only
      split
      · exact onlyQueries_bind (only_askP hc _ _ _ _ _) fun _ => onlyQueries_pure _ _
      · exact onlyQueries_pure _ _
    · exact onlyQueries_pure _ _
  | .tip _, _, _, .join .. => onlyQueries_pure _ _
  | .join .., _, _, .tip _ => onlyQueries_pure _ _
theorem only_tipsP (k i : Nat) : ∀ m es, OnlyQueries P (tipsP c k i m es)
  | 0, _ => onlyQueries_pure _ _
  | m + 1, _ => onlyQueries_bind (only_tipP hc _ _ _) fun _ => only_tipsP k i m _
theorem only_moreP (b n k i : Nat) (l r : PSt) (X Y : List PEnt) : ∀ fuel es s q, OnlyQueries P (moreP c b n k i l r X Y fuel es s q)
  | 0, _, _, _ => onlyQueries_pure _ _
  | fuel + 1, es, s, q => by
    rw [moreP_succ]
    cases q with
    | cons p q' =>
      dsimp only; split_ifs
      · exact onlyQueries_pure _ _
      · exact onlyQueries_bind (only_askP hc _ _ _ _ _) fun _ => only_moreP b n k i l r X Y fuel _ _ _
    | nil =>
      dsimp only; split_ifs
      · exact onlyQueries_pure _ _
      · exact only_moreP b n k i l r X Y fuel _ _ _
      · exact onlyQueries_pure _ _
theorem only_useP (k i : Nat) (l r : PSt) (F : List PEnt) : ∀ ps es out, OnlyQueries P (useP c k i l r F ps es out)
  | [], _, _ => onlyQueries_pure _ _
  | p :: ps, es, out => by
    rw [useP]; split
    · exact only_useP k i l r F ps _ _
    · exact onlyQueries_bind (only_askP hc _ _ _ _ _) fun _ => only_useP k i l r F ps _ _
theorem only_batchP : ∀ t k i s, OnlyQueries P (batchP c t k i s)
  | .tip _, _, _, .tip _ => onlyQueries_bind (only_tipsP hc _ _ _ _) fun _ => onlyQueries_pure _ _
  | .join _ _ tl tr, _, _, .join .. => onlyQueries_bind (only_batchP tl _ _ _) fun _ => onlyQueries_bind (only_batchP tr _ _ _) fun _ =>
      onlyQueries_bind (only_moreP hc _ _ _ _ _ _ _ _ _ _ _ _) fun _ => onlyQueries_bind (only_useP hc _ _ _ _ _ _ _ _) fun _ => onlyQueries_pure _ _
  | .tip _, _, _, .join .. => onlyQueries_pure _ _
  | .join .., _, _, .tip _ => onlyQueries_pure _ _

theorem only_offP (A : Judge) (k : Nat) (l r : PSt) : ∀ ps n j, OnlyQueries P (offP c A k l r ps n j)
  | [], _, _ => onlyQueries_pure _ _
  | p :: ps, n, j => by
    rw [offP]
    refine onlyQueries_bind ((onlyQueries_hQuery _ _).mpr (hc _ _ _ _ _)) fun a => ?_
    split_ifs
    exacts [onlyQueries_pure _ _, onlyQueries_pure _ _, only_offP A k l r ps _ _]
theorem only_restUP (A : Judge) (b : Nat) (tl tr : Tr) (k n j : Nat) (H : HalfP) : OnlyQueries P (restUP c A b tl tr k n j H) := by
  rw [restUP]
  split_ifs
  · exact onlyQueries_pure _ _
  refine onlyQueries_bind (only_batchP hc _ _ _ _) fun _ => onlyQueries_bind (only_batchP hc _ _ _ _) fun _ => onlyQueries_bind (only_offP hc A k _ _ _ _ _) fun o => ?_
  rcases o with (_ | _) | _ <;> exact onlyQueries_pure _ _
theorem only_tryP (A : Judge) (b : Nat) (tl tr : Tr) (k : Nat) : ∀ f n j H, OnlyQueries P (tryP c A b tl tr k f n j H)
  | 0, _, _, _ => onlyQueries_pure _ _
  | f + 1, n, j, H => by
    rw [tryP_body]
    refine onlyQueries_bind (only_fillP (only_nextP hc tl _ _) (only_nextP hc tr _ _) _ _) fun z => ?_
    rw [bodyP]
    by_cases hz : z.1 = true
    · rw [if_pos hz]
      refine onlyQueries_bind (only_offP hc A k _ _ _ _ _) fun o => ?_
      rcases o with (_ | _) | _
      exacts [onlyQueries_pure _ _, onlyQueries_pure _ _, only_tryP A b tl tr k f _ _ _]
    · rw [if_neg hz]; exact only_restUP hc A b tl tr k n j _
theorem only_fullUP (A : Judge) : ∀ t k, OnlyQueries P (fullUP c A t k)
  | .tip _, _ => onlyQueries_pure _ _
  | .join b _ tl tr, k => only_tryP hc A b tl tr k _ _ _ _
end

/-! ### The link -/

/-- One block per call. -/
theorem blocks_len (h : Hash) {α : Type} (q : OracleComp HashSpec α) (hq : OnlyQueries (fun q => q.blocks = 1) q) : compBlocks h q = (asked h q).length := by
  rw [Signer.compBlocks_asked, List.map_congr_left (g := fun _ => 1) (asked_only h _ hq)]; simp

theorem cap_pos : ∀ l < 3, 0 < (htShape l).cap := by decide +kernel

theorem eval_askU (h : Hash) (c : Ctx) (A : Judge) (t : Tr) (k : Nat) :
    evalWithAnswerFn h (askU fullU c A t k) = (evalWithAnswerFn h (fullU c A t k)).map fun p => (p, h (c.ask k 0 0 p.1.val p.2.val)) := by
  unfold askU
  rw [evalWithAnswerFn_bind]
  cases evalWithAnswerFn h (fullU c A t k) with
  | none => rfl
  | some q => dsimp only; rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]; rfl

/-- **Hard cap of the program's joint search**: that of `fullU`. -/
theorem hard_fullUP (h : Hash) {l : Nat} (hl : l < 3) (p : HTPos) (nds : List Node) (A : Judge) : compBlocks h (fullUP (upOf p l nds) A (htShape l) (htHeight l)) ≤ capU l := by
  rw [blocks_len h _ (only_fullUP (P := fun q => q.blocks = 1) (one_up p l nds) A _ _), capU]
  have hm := cap_pos l hl
  obtain ⟨b, tl, tr, hj⟩ := Red.Leak.shape_eq l hl
  rw [hj] at hm ⊢
  exact fullUP_calls h _ A b (mTop l) tl tr _ hm

theorem fts_cap_pos : ∀ u < 7, 4 ≤ u → 0 < (ftsShape u).cap := by decide +kernel
theorem M0_eq : Signer.U0.M0 = mTop 4 := by decide

/-- **Hard cap of the program's search of a few-time top**: that of `fullU`. -/
theorem hard_fullUPF (h : Hash) (p : HTPos) (tops : List (Node × Node)) (A : Judge) :
    compBlocks h (fullUP (BudU60.upF p tops) A (ftsShape p.uLog) p.uLog) ≤ Next60.HB 3 + Next60.mF := by
  obtain ⟨h4, h7⟩ := BudU60.uLog_range p
  rw [blocks_len h _ (only_fullUP (P := fun q => q.blocks = 1) (BudU60.one_upF p tops) A _ _)]
  have hm := fts_cap_pos _ h7 h4
  have hb := BudU60.hard_nums.2 _ h7 h4
  obtain ⟨b, tl, tr, hj⟩ := BudU60.fts_join p
  rw [hj] at hm hb ⊢
  rw [M0_eq] at hj hm hb ⊢
  exact (fullUP_calls h _ A b (mTop 4) tl tr _ hm).trans hb

/-- **The program's joint search fits the signing budget**: in the few-time top and in trees 0 to 2. -/
theorem prog_fullUP : ProgU fullUP where
  sameF h p tops A := by
    obtain ⟨h4, h7⟩ := BudU60.uLog_range p
    rw [eval_askU]; exact fullUP_eq h _ A _ _ (fts_cap_pos _ h7 h4)
  same h l hl p nds A := by rw [eval_askU]; exact fullUP_eq h _ A _ _ (cap_pos l hl)
  only hc A t k := only_fullUP hc A t k
  goodF h p tops A g := by
    obtain ⟨h4, h7⟩ := BudU60.uLog_range p
    obtain ⟨_, f2, _⟩ := okb_sound (ok_fts _ h7 h4).1
    rw [blocks_len h _ (only_fullUP (P := fun q => q.blocks = 1) (BudU60.one_upF p tops) A _ _),
      blocks_len h _ (only_full (P := fun q => q.blocks = 1) (BudU60.one_upF p tops) A _ _), fullUP_good h _ A _ _ f2 g]
  good h l hl p nds A g := by
    obtain ⟨_, f2, _⟩ := okb_sound (ok_ht l (by omega)).1
    rw [blocks_len h _ (only_fullUP (P := fun q => q.blocks = 1) (one_up p l nds) A _ _), blocks_len h _ (only_full (P := fun q => q.blocks = 1) (one_up p l nds) A _ _), fullUP_good h _ A _ _ f2 g]
  capF h p tops A := hard_fullUPF h p tops A
  cap h l hl p nds A := (hard_fullUP h hl p nds A).trans (by rw [capU]; exact BudU60.hard_nums.1 l hl)

/-- Signing budget with `fullUP`, for every first search that `V_signS` takes. -/
theorem V_sign_fullUP {S : SearchFn} (hL : LinkS S) (hS : Like S) (sk : SecretKey) (msg : Message) : V zSign (signIdealS S fullUP sk msg) ∅ ≤ 2 ^ 16 := V_signS hL hS prog_fullUP sk msg

end ShrincsGolfCandidate.S2769.BudU.Prog
