-- Modified 2026-12-18 by Kasimir to track the paired program and signer history.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.PkChain
import ShrincsGolfCandidate.Match.RedPkC2
import ShrincsGolfCandidate.Match.Bind2Ht
import ShrincsGolfCandidate.Match.RedBillDet1
set_option debug.skipKernelTC true

/-! The three root domains in the detached game's newest-first list of closed calls. -/

namespace ShrincsGolfCandidate.J8

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open S2769 S2769.Scheme S2769.Red
open S2795.Scheme (evalWithAnswerFn_hQuery)
open S2795.Red (Within within_bind within_hQuery decodeBy_eq decodeBy_spec decodeBy_none)
open PkChain
open scoped ENNReal

noncomputable def rootSpec (w : Plant) : PkChainSpec Nat :=
  pkChainSpecMod w.rt.first (w.rt.rep 0) (w.rt.rep 1)

noncomputable def rootStage (q : Query) : Option ChainQuery :=
  match rootRepFrame q with
  | some (j, x) => some (if j = 0 then .stage1 x else .stage2 x)
  | none => (rootFrame q).map fun _ => .stage0

open S2795.Wire (wireCircuit_inj)
open S2769.BudU (adr_circ tkl)

theorem rootQuery_inj {a b a' b' : Node} (h : rootQuery a b = rootQuery a' b') : a = a' ∧ b = b' := by
  obtain ⟨-, -, -, -, -, -, -, e⟩ := wireCircuit_inj (hb1 := by decide) (hb2 := by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by simp) (by simp) (by simp) h
  simpa using e
theorem rootFrame_rootQuery (p : Node × Node) : rootFrame (rootQuery p.1 p.2) = some p :=
  decodeBy_eq (f := fun a : Node × Node => rootQuery a.1 a.2) (a := p) (fun _ _ _ _ e => Prod.ext_iff.2 (rootQuery_inj e)) trivial

theorem rootRepFrame_query (j : Fin 2) (x : BitVec 256) :
    rootRepFrame (rootRepQuery j x) = some (j,x) :=
  decodeBy_eq (a := (j,x)) (f := fun a : Fin 2 × BitVec 256 => rootRepQuery a.1 a.2)
    (fun _ _ _ _ e => Prod.ext_iff.2 (rootRepQuery_inj e)) trivial

theorem node_inside (c : NodeCall) : Unsent4.Inside c.t c.q := by
  obtain ⟨t,k,i,n,a,b⟩ := c
  cases t with
  | ht l tree => exact BudU.tq_ask l.isLt (PkACD.tree_lt _ tree) [] k i n a b
  | fts p => exact BudU.fq_ask (p.isLt.trans (by decide)) [] [] k i n a b

theorem node_ne_root {c : NodeCall} (hc : c.Ok) (a b : Node) : c.q ≠ rootQuery a b := by
  intro he
  have ht := belongs_inj (t := c.t) (t' := topTree) (.inl (node_inside c))
    (.inl (he.symm ▸ PkACD.root_inside a b))
  obtain ⟨t,k,i,n,x,y⟩ := c
  change t = topTree at ht
  subst t
  exact PkACD.top_ask [] a b k hc.1.1 i n x y he

theorem frame_root (a b : Node) : frame (rootQuery a b) = none := by
  refine decodeBy_none fun ⟨s,xs⟩ hs e => ?_
  rcases PkACD.site_plain hs.2.2 xs with hp | ⟨l,tr,lf,n,rfl⟩
  · exact PkACD.inside_not_plain (e.symm ▸ PkACD.root_inside a b) hp
  · have he := (congrArg tkl e).trans (PkACD.root_header a b).1
    unfold siteQuery Fold.wireFoldLeaf at he
    rw [(adr_circ ..).1] at he
    change 1 % 16 * 2^8 + l.val % 16 * 2^12 = 12800 at he
    omega

theorem rootStage_zero (p : Node × Node) :
    rootStage (rootQuery p.1 p.2) = some .stage0 := by
  have hn : rootRepFrame (rootQuery p.1 p.2) = none :=
    decodeBy_none fun _ _ e => PkACD.rootRep_ne_root _ _ _ _ e.symm
  have he : rootFrame (rootQuery p.1 p.2) = some p :=
    decodeBy_eq (f := fun a : Node × Node => rootQuery a.1 a.2) (a := p)
      (fun _ _ _ _ e => Prod.ext_iff.2 (rootQuery_inj e)) trivial
  rw [rootStage, hn, he]; rfl

theorem rootStage_rep (j : Fin 2) (x : BitVec 256) :
    rootStage (rootRepQuery j x) = some (if j = 0 then .stage1 x else .stage2 x) := by
  rw [rootStage, rootRepFrame_query]

theorem rootStage_one {q : Query} {x : BitVec 256} :
    rootStage q = some (.stage1 x) ↔ q = rootRepQuery 0 x := by
  constructor
  · intro h
    unfold rootStage at h
    rcases he : rootRepFrame q with _ | ⟨j, a⟩
    · simp [he, Option.map_eq_some_iff] at h
    · have eq := (decodeBy_spec he).2
      fin_cases j <;> simp [he] at h
      subst a; exact eq.symm
  · rintro rfl; exact rootStage_rep 0 x

theorem rootStage_two {q : Query} {x : BitVec 256} :
    rootStage q = some (.stage2 x) ↔ q = rootRepQuery 1 x := by
  constructor
  · intro h
    unfold rootStage at h
    rcases he : rootRepFrame q with _ | ⟨j, a⟩
    · simp [he, Option.map_eq_some_iff] at h
    · have eq := (decodeBy_spec he).2
      fin_cases j <;> simp [he] at h
      subst a; exact eq.symm
  · rintro rfl; exact rootStage_rep 1 x

noncomputable def chainStateOf : List Check → ChainState
  | [] => .init
  | ch :: xs =>
    match rootStage ch.2.2.1 with
    | none => chainStateOf xs
    | some k => (chainStateOf xs).step k ch.2.2.2

noncomputable def rootWeight (w : Plant) (xs : List Check) : ℝ≥0∞ :=
  pkWeight (rootSpec w) (chainStateOf xs)

def RootHit (w : Plant) (xs : List Check) : Prop :=
  ChainHit (rootSpec w) (chainStateOf xs)

theorem rootWeight_nil (w : Plant) : rootWeight w [] = 1 := pkWeight_init _

theorem rootWeight_le_one (w : Plant) (xs : List Check) : rootWeight w xs ≤ 1 :=
  pkWeight_le_one _ _

theorem root_domains (xs : List Check) (x : BitVec 256) :
    (x ∈ (chainStateOf xs).dom1 ↔ ∃ ch ∈ xs, ch.2.2.1 = rootRepQuery 0 x) ∧
    (x ∈ (chainStateOf xs).dom2 ↔ ∃ ch ∈ xs, ch.2.2.1 = rootRepQuery 1 x) := by
  induction xs with
  | nil => simp [chainStateOf, ChainState.init]
  | cons ch xs ih =>
    rw [chainStateOf]
    simp only [← rootStage_one, ← rootStage_two] at ih ⊢
    rcases hs : rootStage ch.2.2.1 with _ | (_ | a | a) <;>
      simp [ChainState.step, ChainState.query0, ChainState.query1, ChainState.query2, ih.1, ih.2, hs, eq_comm]

theorem root_fresh {xs : List Check} {q : Query} {k : ChainQuery} (hs : rootStage q = some k)
    (hf : ¬ ∃ ch ∈ xs, ch.2.2.1 = q) : (chainStateOf xs).fresh k := by
  cases k with
  | stage0 => trivial
  | stage1 x => rw [rootStage_one.mp hs] at hf; exact mt (root_domains xs x).1.mp hf
  | stage2 x => rw [rootStage_two.mp hs] at hf; exact mt (root_domains xs x).2.mp hf

theorem root_first_mem {xs : List Check} {ch : Check} (hc : ch ∈ xs)
    (hz : rootStage ch.2.2.1 = some .stage0) : ch.2.2.2 ∈ (chainStateOf xs).s0 := by
  induction xs with
  | nil => cases hc
  | cons a xs ih =>
    rw [chainStateOf]
    rcases List.mem_cons.mp hc with rfl | hm
    · rw [hz]; exact Finset.mem_insert_self _ _
    · rcases rootStage a.2.2.1 with _ | (_ | x | x)
      · exact ih hm
      · exact Finset.mem_insert_of_mem (ih hm)
      · exact ih hm
      · exact ih hm

theorem root_values (h : Hash) (xs : List Check) (hc : ∀ ch ∈ xs, ch.2.2.2 = h ch.2.2.1)
    (x : BitVec 256) :
    (x ∈ (chainStateOf xs).dom1 → (chainStateOf xs).val1 x = h (rootRepQuery 0 x)) ∧
    (x ∈ (chainStateOf xs).dom2 → (chainStateOf xs).val2 x = h (rootRepQuery 1 x)) := by
  induction xs with
  | nil => simp [chainStateOf, ChainState.init]
  | cons a xs ih =>
    have hv := hc a (.head _)
    obtain ⟨h1,h2⟩ := ih (fun ch hch => hc ch (.tail _ hch))
    rw [chainStateOf]
    rcases hs : rootStage a.2.2.1 with _ | (_ | y | y)
    · exact ⟨h1,h2⟩
    · exact ⟨h1,h2⟩
    · rw [rootStage_one.mp hs] at hv
      refine ⟨?_, h2⟩
      by_cases e : x = y
      · subst y; simp [ChainState.step, ChainState.query1, hv]
      · simpa [ChainState.step, ChainState.query1, e] using h1
    · rw [rootStage_two.mp hs] at hv
      refine ⟨h1, ?_⟩
      by_cases e : x = y
      · subst y; simp [ChainState.step, ChainState.query2, hv]
      · simpa [ChainState.step, ChainState.query2, e] using h2

/-- A closed call is recorded with its actual answer. Honest calls may be open. -/
def RootKnown (w : Plant) (xs : List Check) (q : Query) : Prop :=
  q = rootQuery (rootPair w.vals w.sr).1 (rootPair w.vals w.sr).2 ∨
  (∃ j, q = rootRepQuery j (w.rt.input j)) ∨ ∃ ch ∈ xs, ch.2.2.1 = q

theorem rootHit_of_chain (w : Plant) (xs : List Check) (h : Hash) (p : Node × Node)
    (hc : ∀ ch ∈ xs, ch.2.2.2 = h ch.2.2.1)
    (hq : Within h (RootKnown w xs) (pkChainM p))
    (hit : evalWithAnswerFn h (pkChainM p) = w.pk) (hne : p ≠ rootPair w.vals w.sr) :
    RootHit w xs := by
  let y := h (rootQuery p.1 p.2)
  let z := h (rootRepQuery 0 y)
  simp only [pkChainM, within_bind, within_hQuery, evalWithAnswerFn_hQuery] at hq
  have h0 : RootKnown w xs (rootQuery p.1 p.2) := hq.1
  have h1 : RootKnown w xs (rootRepQuery 0 y) := hq.2.1
  have h2 : RootKnown w xs (rootRepQuery 1 z) := hq.2.2.1
  have hy : y ∈ (chainStateOf xs).s0 := by
    rcases h0 with e | ⟨j,e⟩ | ⟨ch,hm,e⟩
    · exact (hne (Prod.ext_iff.2 (rootQuery_inj e))).elim
    · exact (PkACD.rootRep_ne_root _ _ _ _ e).elim
    · have hmem := root_first_mem hm (by rw [e]; exact rootStage_zero p)
      rw [hc _ hm, e] at hmem
      exact hmem
  refine chainHit_of_pkPack_hit (rootPair w.vals w.sr).1 (rootPair w.vals w.sr).2 p.1 p.2
    w.rt.first (w.rt.rep 0) (w.rt.rep 1) _ hy ?_
  rcases h1 with e | ⟨j,e⟩ | hm
  · exact (PkACD.rootRep_ne_root _ _ _ _ e.symm).elim
  · obtain ⟨hj, he⟩ := rootRepQuery_inj e
    subst j; exact .inl he
  have hd := (root_domains xs y).1.mpr hm
  refine .inr ⟨hd, ?_⟩
  rw [(root_values h xs hc y).1 hd]
  rcases h2 with e | ⟨j,e⟩ | hm'
  · exact (PkACD.rootRep_ne_root _ _ _ _ e.symm).elim
  · obtain ⟨hj, he⟩ := rootRepQuery_inj e
    subst j; exact .inl he
  have hd' := (root_domains xs z).2.mpr hm'
  refine .inr ⟨hd', ?_⟩
  rw [(root_values h xs hc z).2 hd']
  simp only [pkChainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure] at hit
  exact hit

open Classical in
theorem rootWeight_step (w : Plant) (xs : List Check) (sd : List PairedVerify.Item) (sw : Words)
    {q : Query} {k : ChainQuery} (hs : rootStage q = some k)
    (hf : ¬ ∃ ch ∈ xs, ch.2.2.1 = q) {h : ℝ≥0∞} (hh : h ≠ ⊤)
    (hc : PkE.circuitCharge ≤ PkE.nS + h) (sv : ℝ≥0∞) (hsv : sv ≤ 1) :
    0 + sv * (rootWeight w xs * (1 - h)) ≤
      PkE.nS + sv * expectedValue ($ᵗ BitVec 256) (fun y =>
        if decide (¬ RootHit w xs ∧ RootHit w ((sd, sw, q, y) :: xs)) then 0
        else rootWeight w ((sd, sw, q, y) :: xs)) := by
  have H := pkWeight_step (rootSpec w) hh hc (chainStateOf xs) k (root_fresh hs hf) zero_le_gCap sv hsv
  simp only [rootWeight, RootHit, chainStateOf, hs, decide_eq_true_eq]
  simpa only [pkFlag, decide_eq_true_eq] using H


theorem rootRep_apart {q : Query} {p : Fin 2 × BitVec 256} (h : rootRepFrame q = some p) :
    frame q = none ∧ nodeFrame q = none ∧ rootFrame q = none ∧ wotsFrame q = none ∧
    prfAny q = none ∧ S2795.Red.prfMsgFrame q = none ∧ ∀ a : GuardRead, a.q ≠ q := by
  obtain ⟨-, rfl⟩ := decodeBy_spec h
  have tag : S2795.Wire.queryTag (rootRepQuery p.1 p.2) = TAG_CIRCUIT :=
    S2795.Wire.queryTag_wireHRep _ _ _ _ _ _
  refine ⟨decodeBy_none fun a _ => PkACD.rootRep_ne_site _ _ _ _,
    decodeBy_none fun c _ e => PkACD.rep_apart (t := c.t) _ _ (.inl (e ▸ node_inside c)),
    decodeBy_none fun a _ => PkACD.rootRep_ne_root _ _ _ _,
    decodeBy_none fun a _ e => ?_, decodeBy_none fun a _ e => ?_,
    Option.eq_none_iff_forall_ne_some.2 fun a ha => ?_, fun a => PkACD.rootRep_ne_site a.site [a.x] _ _⟩
  · rw [← e, wotsQuery, S2795.Wire.queryTag_wireHWots] at tag; exact absurd tag (by decide)
  · rw [← e, PkACD.queryTag_prfQuery] at tag; exact absurd tag (by decide)
  · rw [S2795.Red.queryTag_of_prfMsgFrame ha] at tag; exact absurd tag (by decide)

end ShrincsGolfCandidate.J8
