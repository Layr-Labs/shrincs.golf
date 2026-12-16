-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.UnsentLeak2
import ShrincsGolfCandidate.Match.SkelCorrFts

/-! Address separation and the probability that two variants coalesce.
At step j condition on the complete prefix before drawing from step j.
Shared suffixes are charged at the first coincidence. -/
namespace ShrincsGolfCandidate.S2769.Red.Offer

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Signer
open ShrincsGolfCandidate.S2795.Budgets (RCache roRun footprint tableDraw extend)
open ShrincsGolfCandidate.S2795.BudF (pr pr_le_one pr_or_le pr_mono pr_congr pr_false pr_le_ov ov ov_pos ov_neg)
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.Match (disc disc_nodup lt_tauH errG pT)
open scoped ENNReal BigOperators

attribute [local instance 10] Classical.propDecidable
noncomputable section

open ShrincsGolfCandidate.S2795 (TAG_H_WOTS TAG_CIRCUIT)

theorem msg_inj (u p x : Nat) {a b d e : Node}
    (h : wireHWots u p x 0 a b = wireHWots u p x 0 d e) : a = d ∧ b = e := by
  have cut (l r : Node) : wireHWots u p x 0 l r = wireHWots (u%16) (p%2^64) (x%4096) 0 l r := by
    unfold wireHWots
    apply congrArg (mkQuery 1 (by decide))
    funext j
    have hp : BitVec.ofNat 64 (p%2^64) = BitVec.ofNat 64 p := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
    simp only [Nat.mod_mod, hp]
  rw [cut a b, cut d e] at h
  exact (wireHWots_inj (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (by decide) (by decide) h).2.2.2.2

def Tagged (c : Ctx) : Prop := ∀ j i n a b, queryTag (c.ask j i n a b) = TAG_CIRCUIT

theorem inj_up {c : Ctx} {t : Tr} {k : Nat} (tag : Tagged c)
    (hc : AskInjAt c t k 0) (ht : ∀ i n, At t k 0 k i n → i = 0 ∧ n = 0)
    (u p lf : Nat) : AskInjAt (upCtx c k u p lf) t k 0 := by
  intro j j' i i' n n' a a' b b' t1 t2 e
  simp only [upCtx] at e
  split_ifs at e with h h'
  · subst j j'
    obtain ⟨rfl,rfl⟩ := ht _ _ t1
    obtain ⟨rfl,rfl⟩ := ht _ _ t2
    exact ⟨rfl, rfl, rfl, fun _ => msg_inj _ _ _ e⟩
  · have := tag j' i' n' a' b'
    rw [← e, queryTag_wireHWots] at this
    contradiction
  · have := tag j i n a b
    rw [e, queryTag_wireHWots] at this
    contradiction
  · exact hc _ _ _ _ _ _ _ _ _ _ t1 t2 e

theorem ht_tag (l tree : Nat) (ends : List (List Node)) : Tagged (htCtx l tree ends) := by
  intro j i n a b
  simp only [htCtx]
  split <;> exact queryTag_wireCircuit ..

theorem fts_tag (pos : Nat) (tops : List (Node × Node)) (ds : List Nat) :
    Tagged (ftsCtx pos tops ds) := by
  intro j i n a b
  match j with
  | 0 | 1 | 2 | 3 | _+4 => exact queryTag_wireCircuit 1 (by decide) _ _ _ _ _ _ _

def edge (pos k i st : Nat) (x : Node) : Query :=
  wireBgsGuard pos 0 (i / 2^(3-k)) (2-k) (i % 2^(3-k)) st x

def aux (pos k : Nat) (q : Query) : Prop :=
  k < 3 ∧ ∃ i st x, st < 8 ∧ q = edge pos k i st x

theorem edge_inj {pos k k' i i' s s' : Nat} {a b : Node}
    (hk : k < 3) (hk' : k' < 3) (hs : s < 8) (hs' : s' < 8)
    (he : edge pos k i s a = edge pos k' i' s' b) : k = k' ∧ s = s' ∧ a = b := by
  have hx (j n : Nat) : n % 2^(3-j) < 4096 :=
    (Nat.mod_lt _ (by positivity)).trans_le
      ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le 3 j)).trans (by decide))
  obtain ⟨_,_,_,_,_,h,ht,hv⟩ := wireCircuit_inj (hb1 := by decide) (hb2 := by decide) (by decide) (by decide) (by decide) (by decide)
    (bgsWord1_lt ..) (bgsWord1_lt ..) (hx k i) (hx k' i') (by omega) (by omega)
    (by omega) (by omega) (by rfl) (by simp) (by simp) he
  exact ⟨by omega, ht, (List.cons.inj hv).1⟩

private theorem kind (k l t i j s : Nat) (xs : List Node) (hk : k < 16) :
    (unpackWord (wireCircuit 1 (by decide) k l t i j s xs).2 0).toNat / 256 % 16 = k := by
  rw [wireCircuit, query_word _ _ _ (by decide : 0 < 8 * 1), if_pos rfl, packHdr0, BitVec.toNat_ofNat]
  unfold TAG_CIRCUIT
  omega

theorem raw_not_edge {pos u p lf K j i q : Nat} {tops : List (Node × Node)} {ds : List Nat}
    {a : Query} (ha : RawAt (upCtx (ftsCtx pos tops ds) K u p lf) j i a) :
    ¬ aux pos q a := by
  obtain ⟨n,x,y,rfl⟩ := ha
  rintro ⟨_,d,st,z,_,e⟩
  simp only [upCtx] at e
  split at e
  · have h := congrArg queryTag e
    rw [queryTag_wireHWots, edge, wireBgsGuard, queryTag_wireCircuit] at h
    contradiction
  · have h := congrArg (fun v : Query => (unpackWord v.2 0).toNat / 256 % 16) e
    dsimp only [edge, wireBgsGuard] at h
    simp only [kind _ _ _ _ _ _ _ (by decide : (3:Nat) < 16)] at h
    have ne (v : Nat) : (unpackWord ((ftsCtx pos tops ds).ask v i n x y).2 0).toNat / 256 % 16 ≠ 3 := by
      match v with
      | 0 => exact fun e => (by decide : 5 ≠ 3) ((kind 5 0 (bgsWord1 pos 0 (i/8)) (i%8) 3 n [x,y] (by decide)).symm.trans e)
      | 1 => exact fun e => (by decide : 5 ≠ 3) ((kind 5 0 (bgsWord1 pos 0 (i/4)) (i%4) 2 0 [x,y] (by decide)).symm.trans e)
      | 2 => exact fun e => (by decide : 5 ≠ 3) ((kind 5 0 (bgsWord1 pos 0 (i/2)) (i%2) 1 0 [x,y] (by decide)).symm.trans e)
      | 3 => exact fun e => (by decide : 5 ≠ 3) ((kind 5 0 (bgsWord1 pos 0 i) 0 0 0 [x,y] (by decide)).symm.trans e)
      | w+4 => exact fun e => (by decide : 6 ≠ 3) ((kind 6 0 (bgsWord1 pos 0 0) i (w+4-4) 0 [x,y] (by decide)).symm.trans e)
    exact ne j h

/-- Merkle reduction and chain reduction have different low widths. -/
private theorem chain_nat (v : Ans) :
    (chainNodeOf v).toNat = v.toNat % 2^121 + v.toNat / 2^128 % 2^64 % HI_A * 2^121 := by
  simp only [chainNodeOf, BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
    pow_zero, Nat.div_one]
  unfold HI_A
  omega

open Finset in
theorem share_chain (y : Node) :
    (#{v : Ans | chainNodeOf v = y} : ℝ) ≤ 1 / 2^128 * Fintype.card Ans := by
  have h1 : #{v : Ans | chainNodeOf v = y} ≤ #(range (2^7) ×ˢ (range (2^57) ×ˢ range (2^64))) := by
    refine card_le_card_of_injOn (fun v => (v.toNat / 2^121 % 2^7,
      v.toNat / 2^128 % 2^64 / HI_A, v.toNat / 2^192)) (fun v _ => ?_) fun v hv w hw e => ?_
    · have := v.isLt
      simp only [coe_product, Set.mem_prod, coe_range, Set.mem_Iio, show HI_A = 135 from rfl]
      omega
    · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv hw
      have e1 := congrArg BitVec.toNat (hv.trans hw.symm)
      rw [chain_nat, chain_nat] at e1
      simp only [Prod.mk.injEq, show HI_A = 135 from rfl] at e e1
      apply BitVec.eq_of_toNat_eq
      omega
  rw [card_product, card_product, card_range, card_range, card_range] at h1
  rw [Fintype.card_bitVec]
  calc (#{v : Ans | chainNodeOf v = y} : ℝ) ≤ ((2^7 * (2^57 * 2^64) : ℕ) : ℝ) := by exact_mod_cast h1
    _ ≤ _ := by norm_num

variable {Q : Finset Query}

theorem collision (π : Ans → Node) {x : ℝ} (hx : 0 ≤ x)
    (hp : ∀ y, ((Finset.univ.filter fun v => π v = y).card : ℝ) ≤ x * Fintype.card Ans)
    {q r : Query} (hq : q ∈ Q) (hr : r ∈ Q) (hne : q ≠ r) :
    Match.pr (fun g : Table Q => π (read g q) = π (read g r)) ≤ x := by
  let a : Q := ⟨q,hq⟩
  let b : Q := ⟨r,hr⟩
  have hn : b ≠ a := fun e => hne (congrArg Subtype.val e.symm)
  have he := Match.pr_coord_le π x hp a (fun g => π (g b)) (fun _ => True)
    (fun g v => by rw [Function.update_of_ne hn]) (fun _ _ => Iff.rfl)
  refine (Match.pr_mono ?_).trans (he.trans (mul_le_of_le_one_right hx (Match.pr_le_one _)))
  intro g h
  rw [← read_key g a, ← read_key g b]
  exact ⟨h,trivial⟩

def atStep (h : Hash) (pos k i : Nat) (q : Query) : Nat → Node
  | 0 => chainNodeOf (h q)
  | j+1 => chainNodeOf (h (edge pos k i j (atStep h pos k i q j)))

variable {pos k i : Nat} {q r : Query}

theorem atStep_eval (h : Hash) (pos k i : Nat) (q : Query) (j : Nat) :
    evalWithAnswerFn h (ftsChainM pos 0 (i/2^(3-k)) (2-k) (i%2^(3-k)) 0 j (chainNodeOf (h q))) =
      atStep h pos k i q j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Corr.fchain_add h _ _ _ _ _ j 0 1, ih, Nat.zero_add, ftsChainM, evalWithAnswerFn_bind,
      evalWithAnswerFn_hQuery]
    rfl

theorem atStep_eq {h h' : Hash} {j : Nat} (hq : h q = h' q)
    (he : ∀ s < j, ∀ x, h (edge pos k i s x) = h' (edge pos k i s x)) :
    atStep h pos k i q j = atStep h' pos k i q j := by
  induction j with
  | zero => rw [atStep, atStep, hq]
  | succ j ih =>
    rw [atStep, atStep, he j (by omega), ih (fun s hs => he s (by omega))]

theorem fts_low {tops : List (Node × Node)} {ds : List Nat} {K u p lf : Nat}
    (hd : ∀ d, ds.getD d 0 ≤ cap 0 d) (hk : k < 3) (h : Hash) (i : Nat) (q : Query) :
    value h (upCtx (ftsCtx pos tops ds) K u p lf) k i q =
      atStep h pos k i q (cap 0 (2-k)) := by
  rw [← atStep_eval]
  interval_cases k
  · exact Corr.save_fst h (U := 16) (r := 0) (d := 2) (pos := pos) (ow := i/8) (i := i%8) (hd 2) _
  · exact Corr.save_fst h (U := 16) (r := 0) (d := 1) (pos := pos) (ow := i/4) (i := i%4) (hd 1) _
  · exact Corr.save_fst h (U := 16) (r := 0) (d := 0) (pos := pos) (ow := i/2) (i := i%2) (hd 0) _

theorem fts_high {tops : List (Node × Node)} {ds : List Nat} {K u p lf : Nat}
    (hk : 3 ≤ k) (h : Hash) (i : Nat) (q : Query) :
    value h (upCtx (ftsCtx pos tops ds) K u p lf) k i q = merkleNodeOf (h q) := by
  match k with
  | 0 | 1 | 2 => omega
  | _+3 => rfl

def StepSet (pos k i j : Nat) (z : Query) : Prop := ∃ x, z = edge pos k i j x

theorem past {j : Nat} (hk : k < 3) (hj : j < 8) (hq : ¬ aux pos k q) (g g₀ : Table Q) :
    atStep (read (fresh (StepSet pos k i j) g g₀)) pos k i q j = atStep (read g₀) pos k i q j := by
  refine atStep_eq (read_old (fun ⟨x,e⟩ => hq ⟨hk,i,j,x,hj,e⟩) _ _) fun s hs x => read_old ?_ _ _
  rintro ⟨y,e⟩
  exact hs.ne (edge_inj hk hk (by omega) hj e).2.1

theorem step_twin {j : Nat} (hk : k < 3) (hj : j < 8)
    (hQ : ∀ x, edge pos k i j x ∈ Q) (hq : ¬ aux pos k q) (hr : ¬ aux pos k r) :
    Match.pr (fun g : Table Q =>
      atStep (read g) pos k i q j ≠ atStep (read g) pos k i r j ∧
      atStep (read g) pos k i q (j+1) = atStep (read g) pos k i r (j+1)) ≤ 1 / 2^128 := by
  refine resample (StepSet pos k i j) _ _ fun g₀ => ?_
  by_cases e : atStep (read g₀) pos k i q j = atStep (read g₀) pos k i r j
  · rw [Match.pr_congr (Q := fun _ => False) fun g => iff_false_intro fun a =>
      a.1 ((past hk hj hq g g₀).trans (e.trans (past hk hj hr g g₀).symm))]
    simp [Match.pr]
  have ne : edge pos k i j (atStep (read g₀) pos k i q j) ≠ edge pos k i j (atStep (read g₀) pos k i r j) :=
    fun a => e (edge_inj hk hk hj hj a).2.2
  refine (Match.pr_mono ?_).trans (collision chainNodeOf (by positivity) share_chain (hQ _) (hQ _) ne)
  intro g a
  have eq := a.2
  rw [atStep, atStep, past hk hj hq, past hk hj hr] at eq
  have h (x : Node) := read_fresh (S := StepSet pos k i j) (q := edge pos k i j x) ⟨x,rfl⟩ g g₀
  rwa [h, h] at eq

theorem guard_twin (hk : k < 3) (hQ : ∀ z, aux pos k z → z ∈ Q)
    (hq : ¬ aux pos k q) (hr : ¬ aux pos k r) (hq' : q ∈ Q) (hr' : r ∈ Q) (hn : q ≠ r)
    (j : Nat) (hj : j ≤ 8) :
    Match.pr (fun g : Table Q => atStep (read g) pos k i q j = atStep (read g) pos k i r j) ≤
      (j+1 : ℝ) * (1 / 2^128) := by
  induction j with
  | zero =>
    rw [Nat.cast_zero, zero_add, one_mul]
    exact collision chainNodeOf (by positivity) share_chain hq' hr' hn
  | succ j ih =>
    have step := step_twin (i := i) (j := j) hk (by omega)
      (fun x => hQ _ ⟨hk,i,j,x,by omega,rfl⟩) hq hr
    refine (Match.pr_mono ?_).trans ((Match.pr_or _ _).trans
      ((add_le_add (ih (by omega)) step).trans (by push_cast; ring_nf; exact le_rfl)))
    intro g hg
    by_cases e : atStep (read g) pos k i q j = atStep (read g) pos k i r j
    · exact .inl e
    · exact .inr ⟨e,hg⟩

theorem chain_length (hk : k < 3) : cap 0 (2-k) ≤ 8 := by interval_cases k <;> decide

end
end ShrincsGolfCandidate.S2769.Red.Offer
