-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.SkelCorrFts
import ShrincsGolfCandidate.Match.RedPlantMerge
import ShrincsGolfCandidate.Match.UnsentSignBase
import ShrincsGolfCandidate.Match.RedPkD

import ShrincsGolfCandidate.Match.UnsentSign
import ShrincsGolfCandidate.Match.SkelCorrHt

/-! Static few-time computation stops at the eight eighths per owner.
The search performs all subsequent node and guard calls. -/

namespace ShrincsGolfCandidate.S2769.Red

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Red (asked asked_bind asked_pure asked_hQuery Within)
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2795.Wire (wireBgsMerge)

/-- A shared child consumes exactly the ordered five raw calls. -/
theorem asked_group_shared (h : Hash) (g : MergeGroup) (tp : Node × Node) :
    asked h (ftsGroupM (posU g.pos.val) g.pos.val g.r.val g.t.val tp) =
      ([3, 4, 5, 6, 7] : List (Fin 8)).map fun j => siteQuery (g.site j) [tp.1, tp.2] := by
  rw [ftsGroupM, if_pos g.masked, asked_bind, asked_pure, List.append_nil]
  rfl

/-- The signer and a verifier reading one lane share a lazy oracle, including any earlier calls. -/
theorem lazy_group_lane (cache : HashSpec.QueryCache) (g : MergeGroup) (j : Fin 8) (tp : Node × Node) :
    let run : OracleComp HashSpec (Node × Node) := do
      let row ← ftsGroupM (posU g.pos.val) g.pos.val g.r.val g.t.val tp
      let x ← ftsVerifyMergeM (posU g.pos.val) g.pos.val g.r.val (smOwnerAt g.r.val g.t.val j.val) g.leaf tp
      pure (row.getD j.val 0, x)
    Pr[fun v => v.1.1 = v.1.2 | (simulateQ HashSpec.randomOracle run).run cache] = 1 := by
  intro run
  refine (probEvent_eq_one_simulateQ_randomOracle_run_iff run cache
    (fun z => z.1 = z.2)).2 fun h _ => ?_
  simp only [run, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  have e := Corr.group_lane h (U := posU g.pos.val) (pos := g.pos.val) tp g.round g.r.isLt
    (lt_of_lt_of_le (g.owner_lt j) (nOwners_posU_le _ _)) g.leaf_lt
  rw [g.group_eq, show smLaneAt g.r.val (smOwnerAt g.r.val g.t.val j.val) = j.val from g.lane_site j] at e
  exact e

end ShrincsGolfCandidate.S2769.Red

namespace ShrincsGolfCandidate.S2769.Red.SignU

open ShrincsGolf OracleComp
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.S2769.Red.PkACD (SiteAgrees)
open ShrincsGolfCandidate.S2795.Wire (wireBgsGuard wireBgsMerge wireBgsNode wireBgsPrf)
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2795.Red (eval_seqM_range getD_map_range map_finRange roundL_pos)

/-! ### Values by number -/

/-- Value after `st` steps of the edge chain on node `i` of depth `d + 1`. -/
def edgeVal (v : CircuitVals) (pos : PosN) (r : Fin 15) (ow : OwnerN pos.val r.val) (d : Fin (roundL r.val)) (i st : Nat) : Node :=
  if hi : i < 2 ^ (d.val + 1) ∧ st ≤ CodeW.capAt (posU pos.val) ow.val r.val d.val then labelNode v (edgeLabel pos r ow d ⟨i, hi.1⟩ st hi.2) else 0
/-- The two chain ends on top of an owner. -/
def topAt (v : CircuitVals) (pos : PosN) (r : Nat) (o : Nat) : Node × Node :=
  if h : ∃ _hr : r < 15, o < nOwners (posU pos.val) r then (labelNode v (topEdge pos ⟨r, h.1⟩ ⟨o, h.2⟩ 0), labelNode v (topEdge pos ⟨r, h.1⟩ ⟨o, h.2⟩ 1)) else 0
/-- Edge value that a target with leaf `lf` and digits `ds` opens at level `d`. -/
def edgeAt (v : CircuitVals) (pos : PosN) (r : Nat) (o lf : Nat) (ds : List Nat) (d : Nat) : Node :=
  if h : ∃ _hr : r < 15, o < nOwners (posU pos.val) r ∧ d < roundL r then
    edgeVal v pos ⟨r, h.1⟩ ⟨o, h.2.1⟩ ⟨d, h.2.2⟩ (lf / 2 ^ (roundL r - 1 - d) ^^^ 1) (CodeW.capAt (posU pos.val) o r d - ds.getD d 0) else 0

theorem edgeLabel_pos (pos r ow d i) : ∀ st hst (h0 : 0 < st),
    edgeLabel pos r ow d i st hst = .inr (.bgsEdge pos r ow d i ⟨st - 1, by omega⟩)
  | _ + 1, _, _ => rfl

theorem edgeVal_end (v : CircuitVals) (pos : PosN) (r : Fin 15) (ow : OwnerN pos.val r.val) (d : Fin (roundL r.val)) (i : Fin (2 ^ (d.val + 1))) :
    edgeVal v pos r ow d i.val (CodeW.capAt (posU pos.val) ow.val r.val d.val) = labelNode v (edgeEnd pos r ow d i) := by
  unfold edgeVal; rw [dif_pos ⟨i.isLt, le_rfl⟩, edgeLabel_pos _ _ _ _ _ _ _ (owner_cap _ _ r d).1]; rfl

section
variable {h : Hash} {v : CircuitVals} (ha : SiteAgrees h v)
include ha

/-! ### Chains -/

theorem eval_edgeChain (pos : PosN) (r : Fin 15) (ow : OwnerN pos.val r.val) (d : Fin (roundL r.val)) (i : Nat) (hi : i < 2 ^ (d.val + 1))
    (static : r.val = 0 → 3 ≤ d.val) :
    ∀ n st, st + n ≤ CodeW.capAt (posU pos.val) ow.val r.val d.val →
      evalWithAnswerFn h (ftsChainM pos.val r.val ow.val d.val i st n (edgeVal v pos r ow d i st)) = edgeVal v pos r ow d i (st + n)
  | 0, _, _ => rfl
  | n + 1, st, hn => by
    have e : h (wireBgsGuard pos.val r.val ow.val d.val i st (edgeVal v pos r ow d i st)) = v.av (.bgsEdge pos r ow d ⟨i, hi⟩ ⟨st, by omega⟩) := by
      unfold edgeVal; rw [dif_pos ⟨hi, by omega⟩]; exact ha (.bgsEdge pos r ow d ⟨i, hi⟩ ⟨st, by omega⟩) (by simp [Site.inSearch]; omega)
    have e' : ftsRed r.val d.val st (v.av (.bgsEdge pos r ow d ⟨i, hi⟩ ⟨st, by omega⟩)) = edgeVal v pos r ow d i (st + 1) := by
      have hd := d.isLt
      have hn : ¬ (r.val = 14 ∧ d.val = 2 ∧ st = 0) := fun ⟨a, b, _⟩ => absurd (b ▸ a ▸ hd : 2 < roundL 14) (by decide)
      unfold edgeVal ftsRed; rw [dif_pos ⟨hi, by omega⟩, if_neg hn]; rfl
    rw [ftsChainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, e, e', eval_edgeChain pos r ow d i hi static n (st + 1) (by omega)]
    congr 1; omega

theorem eval_guardChain (pos : PosN) (ow x : Nat) (ho : ow < 512) (hx : x < 4) : ∀ n st, st + n ≤ 17 →
    evalWithAnswerFn h (ftsChainM pos.val 14 ow 2 x st n (guardVal v pos ow x st)) = guardVal v pos ow x (st + n)
  | 0, _, _ => rfl
  | n + 1, st, hn => by
    have e : h (wireBgsGuard pos.val 14 ow 2 x st (guardVal v pos ow x st)) = v.av (.bgsGuard pos ⟨ow, ho⟩ ⟨x, hx⟩ ⟨st, by omega⟩) := by
      unfold guardVal; rw [dif_pos ⟨ho, hx, by omega⟩]; exact ha (.bgsGuard pos ⟨ow, ho⟩ ⟨x, hx⟩ ⟨st, by omega⟩) rfl
    have e' : ftsRed 14 2 st (v.av (.bgsGuard pos ⟨ow, ho⟩ ⟨x, hx⟩ ⟨st, by omega⟩)) = guardVal v pos ow x (st + 1) := by
      unfold guardVal ftsRed; rw [dif_pos ⟨ho, hx, by omega⟩]
      change _ = (if st = 0 then step1NodeOf else chainNodeOf) _
      by_cases h0 : st = 0
      · rw [if_pos ⟨rfl, rfl, h0⟩, if_pos h0]
      · rw [if_neg fun a => h0 a.2.2, if_neg h0]
    rw [ftsChainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, e, e', eval_guardChain pos ow x ho hx n (st + 1) (by omega)]
    congr 1; omega

/-! ### One owner -/

/-- Values at the chain starts of level `d`: the leaves, or the nodes of depth `d + 1`. -/
def edgeRow (v : CircuitVals) (pos : PosN) (r : Fin 15) (ow : OwnerN pos.val r.val) (d : Fin (roundL r.val)) : List Node :=
  (List.range (2 ^ (d.val + 1))).map fun i => edgeVal v pos r ow d i 0

theorem eval_ftsNodeM (pos : PosN) (r : Fin 15) (ow : OwnerN pos.val r.val) (d : Fin (roundL r.val)) (p : Fin (2 ^ d.val)) (hr : d.val ≠ 0)
    (static : r.val = 0 → 3 < d.val) :
    evalWithAnswerFn h (ftsNodeM pos.val r.val ow.val d.val p.val 0 (edgeVal v pos r ow d (2 * p.val) (CodeW.capAt (posU pos.val) ow.val r.val d.val))
      (edgeVal v pos r ow d (2 * p.val + 1) (CodeW.capAt (posU pos.val) ow.val r.val d.val))) = labelNode v (.inr (.bgsNode pos r ow d p hr)) := by
  have hp := p.isLt
  have h2 : 2 ^ (d.val + 1) = 2 * 2 ^ d.val := pow_succ' _ _
  have e1 := edgeVal_end v pos r ow d ⟨2 * p.val, by omega⟩
  have e2 := edgeVal_end v pos r ow d ⟨2 * p.val + 1, by omega⟩
  dsimp only at e1 e2
  have e : h (wireBgsNode pos.val r.val ow.val d.val p.val (labelNode v (edgeEnd pos r ow d ⟨2 * p.val, by omega⟩))
      (labelNode v (edgeEnd pos r ow d ⟨2 * p.val + 1, by omega⟩))) = v.av (.bgsNode pos r ow d p hr) := ha (.bgsNode pos r ow d p hr) (by simp [Site.inSearch]; omega)
  rw [e1, e2, ftsNodeM, if_neg (by omega), evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, e, evalWithAnswerFn_pure]; rfl

omit ha in
theorem edgeVal_node (pos : PosN) (r : Fin 15) (ow : OwnerN pos.val r.val) (d : Nat) (hd : d + 1 < roundL r.val) (p : Fin (2 ^ (d + 1))) :
    edgeVal v pos r ow ⟨d, by omega⟩ p.val 0 = labelNode v (.inr (.bgsNode pos r ow ⟨d + 1, hd⟩ p (Nat.succ_ne_zero _))) := by
  unfold edgeVal
  rw [dif_pos ⟨p.isLt, Nat.zero_le _⟩]
  unfold edgeLabel; rw [dif_neg (by change ¬ d + 1 = roundL r.val; omega)]

/-- All chains of level `d`: ends and opened values. -/
theorem eval_edgeRow (pos : PosN) (r : Fin 15) (ow : OwnerN pos.val r.val) (d : Fin (roundL r.val)) (e : Nat) (he : e ≤ CodeW.capAt (posU pos.val) ow.val r.val d.val)
    (static : r.val = 0 → 3 ≤ d.val) :
    evalWithAnswerFn h (seqM (fun j => ftsChainSaveM (posU pos.val) pos.val r.val ow.val d.val j e ((edgeRow v pos r ow d).getD j 0)) (2 ^ (d.val + 1)) 0) =
      (List.range (2 ^ (d.val + 1))).map fun j => (edgeVal v pos r ow d j (CodeW.capAt (posU pos.val) ow.val r.val d.val), edgeVal v pos r ow d j (CodeW.capAt (posU pos.val) ow.val r.val d.val - e)) := by
  rw [eval_seqM_range]
  refine List.map_congr_left fun j hj => ?_
  have hj := List.mem_range.1 hj
  have e1 := eval_edgeChain ha pos r ow d j hj static (CodeW.capAt (posU pos.val) ow.val r.val d.val - e) 0 (by omega)
  have e2 := eval_edgeChain ha pos r ow d j hj static e (CodeW.capAt (posU pos.val) ow.val r.val d.val - e) (by omega)
  rw [Nat.zero_add] at e1
  rw [Nat.sub_add_cancel he] at e2
  unfold edgeRow
  rw [getD_map_range _ _ hj, ftsChainSaveM, evalWithAnswerFn_bind, e1, evalWithAnswerFn_bind, e2, evalWithAnswerFn_pure]


def cutoff (r : Fin 15) : Fin (roundL r.val) :=
  ⟨if r.val = 0 then 3 else 0, by
    split
    · rename_i h; rw [h]; decide
    · exact roundL_pos _⟩

def rowEnds (v : CircuitVals) (pos : PosN) (r : Fin 15) (ow : OwnerN pos.val r.val)
    (d : Fin (roundL r.val)) :=
  (List.range (2 ^ (d.val + 1))).map fun i => edgeVal v pos r ow d i (CodeW.capAt (posU pos.val) ow.val r.val d.val)

theorem row_succ (pos : PosN) (r : Fin 15) (ow : OwnerN pos.val r.val) (d : Nat)
    (hd : d + 1 < roundL r.val) (hs : r.val = 0 → 3 < d+1) :
    let ends := rowEnds v pos r ow ⟨d+1,hd⟩
    evalWithAnswerFn h (seqM (fun p => ftsNodeM pos.val r.val ow.val (d+1) p 0
      (ends.getD (2*p) 0) (ends.getD (2*p+1) 0)) (2^(d+1)) 0) =
      edgeRow v pos r ow ⟨d, by omega⟩ := by
  intro ends
  rw [eval_seqM_range]
  refine List.map_congr_left fun p hp => ?_
  have hp := List.mem_range.1 hp
  have h2 : 2 ^ (d + 1 + 1) = 2 * 2 ^ (d + 1) := pow_succ' _ _
  unfold ends rowEnds
  dsimp only
  rw [getD_map_range _ _ (by omega), getD_map_range _ _ (by omega)]
  exact (eval_ftsNodeM ha pos r ow ⟨d+1,hd⟩ ⟨p,hp⟩ (Nat.succ_ne_zero _) hs).trans
    (edgeVal_node pos r ow d hd ⟨p,hp⟩).symm

theorem climb_ends (pos : PosN) (r : Fin 15) (ow : OwnerN pos.val r.val) (lf : Nat)
    (ds : List Nat) (hds : ∀ d, ds.getD d 0 ≤ CodeW.capAt (posU pos.val) ow.val r.val d) :
    ∀ d (hd : d < roundL r.val), (cutoff r).val ≤ d →
    (evalWithAnswerFn h (ftsClimbM (posU pos.val) pos.val r.val ow.val lf ds (d+1)
      (edgeRow v pos r ow ⟨d,hd⟩))).1 = rowEnds v pos r ow (cutoff r) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd hs
    have low : (if r.val = 0 then 3 else 0) ≤ d := hs
    have he := eval_edgeRow ha pos r ow ⟨d, hd⟩ (ds.getD d 0) (hds d)
      (fun hr => by rw [if_pos hr] at low; exact low)
    dsimp only at he
    rw [ftsClimbM, evalWithAnswerFn_bind, he]
    dsimp only
    rw [List.map_map]
    split
    · rename_i stop
      have eq : cutoff r = ⟨d,hd⟩ := Fin.ext (by
        change (if r.val = 0 then 3 else 0) = d
        split_ifs at * <;> omega)
      rw [evalWithAnswerFn_pure, eq]
      rfl
    · rename_i more
      have hb : (cutoff r).val < d := by
        change (if r.val = 0 then 3 else 0) < d
        split_ifs at * <;> omega
      obtain _ | d := d
      · omega
      have hn := row_succ ha pos r ow d hd (fun hr => by
        change (if r.val = 0 then 3 else 0) < d+1 at hb
        rw [if_pos hr] at hb; exact hb)
      unfold rowEnds at hn
      dsimp only at hn
      dsimp only [Function.comp_def]
      rw [evalWithAnswerFn_bind, hn, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      exact ih d (by omega) (by omega) (by omega)

end


def GuardStarts (v : CircuitVals) (pos : PosN) (seeds : List Node) : Prop :=
  ∀ (o : Fin 512) (x : Fin 4), seeds.getD (4*o.val+x.val) 0 = seedNode (v.gs ⟨pos,o,x⟩)

theorem seeds (sk : SecretKey) (t : HTab) (base : Hash) (pos : PosN) :
    GuardStarts t.vals pos
      (evalWithAnswerFn (planted sk t base) (ftsSeedsM (skSeedOf sk) pos.val)) := by
  intro o x
  rw [ftsSeedsM, evalWithAnswerFn_bind, eval_seqM_range, evalWithAnswerFn_pure]
  let a : GuardDraws := fun p i => t (.prf (.guard p i))
  have he : ((List.range D_CALLS).map fun i =>
      evalWithAnswerFn (planted sk t base) (hQuery (wireBgsPrf pos.val 14 0 i (skSeedOf sk)))) =
      List.ofFn (a pos) := by
    rw [← map_finRange, List.ofFn_eq_map]
    refine List.map_congr_left fun j _ => ?_
    rw [evalWithAnswerFn_hQuery]
    exact PlantU.prf sk t base (.guard pos j)
  rw [he]
  exact guardStart_row a ⟨pos,o,x⟩

def bottom (r : Fin 15) : Fin (roundL r.val) :=
  ⟨roundL r.val - 1, Nat.sub_lt (roundL_pos _) Nat.one_pos⟩

theorem bottom_succ (r : Fin 15) : (bottom r).val + 1 = roundL r.val :=
  Nat.sub_add_cancel (roundL_pos _)

theorem cutoff_le : ∀ r : Fin 15, (cutoff r).val ≤ (bottom r).val := by decide

def rows (v : CircuitVals) (p : PosN) (r : Nat) :=
  (List.range (nOwners (posU p.val) r)).map (topAt v p r)

section
variable {h : Hash} {v : CircuitVals} (ha : SiteAgrees h v)
include ha

theorem leaves (pos : PosN) (r : Fin 15) (ow : OwnerN pos.val r.val)
    (tops : List (Node × Node)) (seeds : List Node) (e : Nat)
    (hg : r.val = 14 → GuardStarts v pos seeds) (he : r.val = 14 → e ≤ 17)
    (ht : r.val < 14 → tops = rows v pos (r.val+1)) :
    (evalWithAnswerFn h (ftsLeavesM (posU pos.val) seeds pos.val r.val ow.val tops
      (evalWithAnswerFn h (ftsMergeRowM pos.val (posU pos.val) r.val tops)) e)).map Prod.fst =
    edgeRow v pos r ow (bottom r) := by
  unfold edgeRow
  rw [bottom_succ]
  unfold ftsLeavesM
  by_cases h14 : r.val = 14
  · rw [if_pos h14]
    obtain rfl : r = 14 := Fin.ext h14
    have ho : ow.val < 512 := ow.isLt
    rw [eval_seqM_range, List.map_map]
    refine List.map_congr_left fun x hx => ?_
    have hx : x < 4 := List.mem_range.1 hx
    have e0 : seeds.getD (4*ow.val+x) 0 = guardVal v pos ow.val x 0 := by
      unfold guardVal; rw [dif_pos ⟨ho, hx, Nat.zero_le _⟩]
      exact hg rfl ⟨_,ho⟩ ⟨_,hx⟩
    have e3 : edgeVal v pos 14 ow (bottom 14) x 0 = guardVal v pos ow.val x 17 := by
      unfold edgeVal guardVal; rw [dif_pos ⟨hx, Nat.zero_le _⟩, dif_pos ⟨ho, hx, le_rfl⟩]
      unfold edgeLabel; rw [dif_pos (by decide), dif_pos h14]; rfl
    dsimp only [Function.comp_apply]
    rw [e0, Corr.save_fst h (by exact he rfl), e3]
    exact eval_guardChain ha pos ow.val x ho hx 17 0 (by decide)
  · have hr := r.isLt
    let u : Fin 14 := ⟨r.val, by omega⟩
    have pair : ∀ x : Fin (2 ^ roundL r.val),
        (parents (.bgsMerge pos u ow x)).map (labelNode v) =
          [(tops.getD (child r.val ow.val x.val) 0).1, (tops.getD (child r.val ow.val x.val) 0).2] := by
      intro x
      have hc := child_lt ow.isLt x.isLt
      rw [ht u.isLt, rows, getD_map_range _ _ hc]
      unfold topAt
      rw [dif_pos ⟨by omega, hc⟩]
      rfl
    have leaf : ∀ x : Fin (2 ^ roundL r.val),
        edgeVal v pos r ow (bottom r) x.val 0 = labelNode v (.inr (.bgsMerge pos u ow x)) := by
      intro x
      unfold edgeVal
      rw [dif_pos ⟨by rw [bottom_succ]; exact x.isLt, Nat.zero_le _⟩]
      unfold edgeLabel
      rw [dif_pos (bottom_succ r), dif_neg h14]
    rw [if_neg h14]
    by_cases h1 : 1 ≤ r.val
    · rw [if_pos h1, evalWithAnswerFn_pure, List.map_map]
      refine List.map_congr_left fun x hx => ?_
      let i : Fin (2 ^ roundL r.val) := ⟨x, List.mem_range.mp hx⟩
      exact (eval_merge_row h v ha pos u h1 ow i tops (pair i)).trans (leaf i).symm
    · rw [if_neg h1, eval_seqM_range, List.map_map]
      refine List.map_congr_left fun x hx => ?_
      let i : Fin (2 ^ roundL r.val) := ⟨x, List.mem_range.mp hx⟩
      have hm : smMaskedAt (posU pos.val) r.val (child r.val ow.val x) = false := by
        exact Bool.eq_false_iff.mpr (fun hm => h1 (masked_pos hm))
      dsimp only [Function.comp_apply]
      rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure]
      exact (unshared_value h v ha pos u ow i (tops.getD (child r.val ow.val x) 0) (pair i) hm).trans
        (leaf i).symm


def block (v : CircuitVals) (p : PosN) (r : Fin 15) (o : Nat) : List (Node × Node) :=
  if ho : o < nOwners (posU p.val) r.val then
    let es := rowEnds v p r ⟨o,ho⟩ (cutoff r)
    (List.range (if r.val = 0 then 8 else 1)).map fun i => (es.getD (2*i) 0, es.getD (2*i+1) 0)
  else []

theorem owner (pos : PosN) (r : Fin 15) (ow : OwnerN pos.val r.val)
    (tops : List (Node × Node)) (seeds : List Node) (lf : Nat) (ds : List Nat)
    (hg : r.val = 14 → GuardStarts v pos seeds)
    (hds : ∀ i, ds.getD i 0 ≤ CodeW.capAt (posU pos.val) ow.val r.val i)
    (ht : r.val < 14 → tops = rows v pos (r.val+1)) :
    (evalWithAnswerFn h (ftsOwnerM (posU pos.val) seeds pos.val r.val tops
      (evalWithAnswerFn h (ftsMergeRowM pos.val (posU pos.val) r.val tops)) lf ds ow.val)).1 =
    block v pos r ow.val := by
  have hc := climb_ends ha pos r ow lf ds hds _ (bottom r).isLt (cutoff_le r)
  rw [bottom_succ] at hc
  have he : r.val = 14 → ds.getD 2 0 ≤ 17 := fun hr => by
    have H := hds 2
    obtain rfl : r = 14 := Fin.ext hr; exact H
  rw [ftsOwnerM, evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  dsimp only
  rw [leaves ha pos r ow tops seeds _ hg he ht, hc, block, dif_pos ow.isLt]

end

theorem block_pos (v : CircuitVals) (p : PosN) (r : Fin 15) (hr : 0 < r.val)
    (o : Nat) (ho : o < nOwners (posU p.val) r.val) :
    block v p r o = [topAt v p r.val o] := by
  have hk : (cutoff r).val = 0 := if_neg hr.ne'
  rw [block, dif_pos ho, if_neg hr.ne', topAt, dif_pos ⟨r.isLt,ho⟩]
  let ow : OwnerN p.val r.val := ⟨o,ho⟩
  have h0 : 0 < 2 ^ ((cutoff r).val+1) := Nat.two_pow_pos _
  have h1 : 1 < 2 ^ ((cutoff r).val+1) := by rw [hk]; decide
  change [((rowEnds v p r ow (cutoff r)).getD 0 0, (rowEnds v p r ow (cutoff r)).getD 1 0)] = _
  rw [rowEnds, getD_map_range _ _ h0, getD_map_range _ _ h1,
    edgeVal_end v p r ow (cutoff r) ⟨0,h0⟩, edgeVal_end v p r ow (cutoff r) ⟨1,h1⟩]
  have e : cutoff r = ⟨0,roundL_pos _⟩ := Fin.ext hk
  generalize cutoff r = d at h0 h1 e ⊢
  subst d
  rfl

theorem blocks_pos (v : CircuitVals) (p : PosN) (r : Fin 15) (hr : 0 < r.val) :
    (List.range (nOwners (posU p.val) r.val)).flatMap (block v p r) = rows v p r.val := by
  unfold rows
  rw [List.flatMap_def]
  have he := List.map_congr_left (l := List.range (nOwners (posU p.val) r.val))
    (fun o ho => block_pos v p r hr o (List.mem_range.mp ho))
  rw [he]
  clear he
  generalize List.range (nOwners (posU p.val) r.val) = os
  induction os <;> simp [*]

def eighthAt (v : CircuitVals) (p : PosN) (i : Nat) : Node × Node :=
  if hi : i < 8 * posU p.val then
    let u := STree.eighth p i hi
    (labelNode v u.1, labelNode v u.2)
  else 0

theorem block_zero (v : CircuitVals) (p : PosN) (o : Nat) (ho : o < posU p.val) :
    block v p 0 o = (List.range 8).map fun i => eighthAt v p (8*o+i) := by
  change o < nOwners (posU p.val) (0 : Fin 15).val at ho
  rw [block, dif_pos ho]
  change o < posU p.val at ho
  dsimp only [show (0 : Fin 15).val = 0 from rfl, if_pos]
  refine List.map_congr_left fun j hj => ?_
  have hj : j < 8 := List.mem_range.1 hj
  let ow : OwnerN p.val 0 := ⟨o,ho⟩
  have h0 : 2*j < 2 ^ ((cutoff 0).val+1) := by change 2*j < 16; omega
  have h1 : 2*j+1 < 2 ^ ((cutoff 0).val+1) := by change 2*j+1 < 16; omega
  rw [rowEnds, getD_map_range _ _ h0, getD_map_range _ _ h1,
    edgeVal_end v p 0 ow (cutoff 0) ⟨2*j,h0⟩, edgeVal_end v p 0 ow (cutoff 0) ⟨2*j+1,h1⟩]
  rw [eighthAt, dif_pos (by omega)]
  simp only [STree.eighth, show (8*o+j)/8 = o by omega, show (8*o+j)%8 = j by omega]
  rfl

theorem eight_ranges (n : Nat) :
    (List.range n).flatMap (fun i => (List.range 8).map (fun j => 8*i+j)) = List.range (8*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ (n := n), List.flatMap_append, ih, Nat.mul_succ]
    rw [List.range_add]
    simp

theorem blocks_zero (v : CircuitVals) (p : PosN) :
    (List.range (posU p.val)).flatMap (block v p 0) = ownerTops v p := by
  have ht : ownerTops v p = (List.range (8*posU p.val)).map (eighthAt v p) := by
    rw [ownerTops, ← map_finRange]
    refine List.map_congr_left fun i _ => ?_
    rw [eighthAt, dif_pos i.isLt]
  rw [ht, ← eight_ranges, List.map_flatMap, List.flatMap_def, List.flatMap_def]
  exact congrArg List.flatten (List.map_congr_left fun o ho =>
    (block_zero v p o (List.mem_range.1 ho)).trans (by rw [List.map_map]; rfl))


section
variable (sk : SecretKey) (t : HTab) (base : Hash)
local notation "oracle" => planted sk t base

theorem owner_row (gd : GoodDigest) (r : Nat) (hr : r < 15) (tops : List (Node × Node))
    (ht : r < 14 → tops = rows t.vals (posFin gd.pos) (r+1)) :
    let ss := evalWithAnswerFn oracle
      (if r = 14 then ftsSeedsM (skSeedOf sk) gd.pos.nat else pure [])
    let mg := evalWithAnswerFn oracle (ftsMergeRowM gd.pos.nat gd.pos.U r tops)
    (evalWithAnswerFn oracle (seqM (fun ow => ftsOwnerM gd.pos.U ss gd.pos.nat r tops mg (gd.ch.leaf r)
      (if t : r < 15 then CodeW.digitsAt gd.pos.U ow r (gd.ch.wd ⟨r,t⟩).val else []) ow)
      (nOwners gd.pos.U r) 0)).flatMap Prod.fst =
    (List.range (nOwners (posU (posFin gd.pos).val) r)).flatMap (block t.vals (posFin gd.pos) ⟨r,hr⟩) := by
  intro ss mg
  have hg : r = 14 → GuardStarts t.vals (posFin gd.pos) ss := fun he => by
    unfold ss; rw [if_pos he]; exact seeds sk t base _
  unfold mg
  rw [eval_seqM_range, List.flatMap_map, ← posU_nat gd.pos, List.flatMap_def, List.flatMap_def]
  refine congrArg List.flatten (List.map_congr_left fun o ho => ?_)
  refine owner (PlantU.sites sk t base) (posFin gd.pos) ⟨r,hr⟩ ⟨o,List.mem_range.mp ho⟩
    tops ss _ _ hg ?_ ht
  intro d
  have book := CodeW.wordsAt_ok (posU (posFin gd.pos).val) o r hr
  have hk : (gd.ch.wd ⟨r, hr⟩).val < (CodeW.wordsAt (posU (posFin gd.pos).val) o r).length :=
    book.1.symm ▸ (gd.ch.wd ⟨r,hr⟩).isLt
  dsimp only
  rw [dif_pos hr, CodeW.digitsAt, List.getD_eq_getElem _ _ hk]
  have hw := book.2 _ (List.getElem_mem hk)
  by_cases hd : d < (CodeW.wordsAt (posU (posFin gd.pos).val) o r)[(gd.ch.wd ⟨r,hr⟩).val].length
  · simpa only [CodeW.capAt, List.getD_eq_getElem?_getD] using hw.2.2 d hd
  · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _

theorem round_step (gd : GoodDigest) (r : Nat) (hr : r < 15) (tops : List (Node × Node))
    (ht : r < 14 → tops = rows t.vals (posFin gd.pos) (r+1)) :
    (evalWithAnswerFn oracle (ftsRoundsM (skSeedOf sk) gd (r+1) tops)).1 =
    (evalWithAnswerFn oracle (ftsRoundsM (skSeedOf sk) gd r
      ((List.range (nOwners (posU (posFin gd.pos).val) r)).flatMap
        (block t.vals (posFin gd.pos) ⟨r,hr⟩)))).1 := by
    have he := owner_row sk t base gd r hr tops ht
    dsimp only at he
    have join_seeds {α β : Type} (P : Prop) [Decidable P] (x y : OracleComp HashSpec α)
        (k : α → OracleComp HashSpec β) :
        (if P then x >>= k else y >>= k) = ((if P then x else y) >>= k) := by split <;> rfl
    rw [ftsRoundsM, join_seeds, evalWithAnswerFn_bind, evalWithAnswerFn_bind,
      evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    dsimp only
    rw [he]

private theorem iterate_rows (v : CircuitVals) (p : PosN) (F : Nat → List (Node × Node) → List (Node × Node))
    (start : ∀ tops, F 0 tops = tops)
    (step : ∀ r (hr : r < 15) tops, (r < 14 → tops = rows v p (r+1)) →
      F (r+1) tops = F r ((List.range (nOwners (posU p.val) r)).flatMap (block v p ⟨r,hr⟩))) :
    ∀ n ≤ 15, ∀ tops, (n < 15 → tops = rows v p n) → 0 < n → F n tops = ownerTops v p := by
  intro n
  induction n with
  | zero => intro _ _ _ h0; omega
  | succ r ih =>
    intro hn tops ht _
    rw [step r hn tops (fun hr => ht (by omega))]
    by_cases hz : r = 0
    · subst r
      rw [start]
      exact blocks_zero v p
    · exact ih (by omega) _ (fun _ => blocks_pos v p ⟨r,hn⟩ (by exact Nat.pos_of_ne_zero hz))
        (Nat.pos_of_ne_zero hz)

theorem eval_ftsRoundsM (gd : GoodDigest) :
    ∀ n ≤ 15, ∀ tops : List (Node × Node),
      (n < 15 → tops = rows t.vals (posFin gd.pos) n) → 0 < n →
      (evalWithAnswerFn oracle (ftsRoundsM (skSeedOf sk) gd n tops)).1 =
        ownerTops t.vals (posFin gd.pos) :=
  iterate_rows t.vals (posFin gd.pos)
    (fun n tops => (evalWithAnswerFn oracle (ftsRoundsM (skSeedOf sk) gd n tops)).1)
    (fun _ => rfl) (round_step sk t base gd)

theorem inputs : PlantU.Inputs sk t base :=
  ⟨PkACD.eval_htLeavesM sk t base, fun gd =>
    eval_ftsRoundsM sk t base gd 15 le_rfl [] (by omega) (by decide)⟩

end
end ShrincsGolfCandidate.S2769.Red.SignU

namespace ShrincsGolfCandidate.S2769

open Red

/-- All cached signers share one oracle, including overlapping trials
and all reads of the same search key. -/
theorem simulates [Fintype Site] (laws : CapU.ListLaws) : CapU.Simulates laws :=
  Bank.simulates_of laws SignU.inputs

end ShrincsGolfCandidate.S2769
