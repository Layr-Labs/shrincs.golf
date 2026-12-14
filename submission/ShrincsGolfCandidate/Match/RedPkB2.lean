import ShrincsGolfCandidate.Match.RedPkB1

/-! The static part of the F signature. The first two siblings are
supplied separately by the winning guard paths. -/
namespace ShrincsGolfCandidate.S2769.Red.SignU
open ShrincsGolf OracleComp
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Red (getD_map_range eval_seqM_range)

theorem owner_bound (g : GoodDigest) {r : Nat} (hr : r < 15) :
    g.owner r < nOwners (posU (posFin g.pos).val) r := by
  rw [posU_nat]; exact S2769.owner_lt_nOwners (Corr.U_pos _) g.ch r hr

theorem climb_edges {v : CircuitVals} {h : Hash} (ha : PkACD.SiteAgrees h v)
    (g : GoodDigest) (r : Nat) (hr : r < 15) :
    let ow : OwnerN (posFin g.pos).val r := ⟨g.owner r, owner_bound g hr⟩
    ∀ d (hd : d < roundL r), (if r = 0 then 2 else 0) ≤ d →
      (evalWithAnswerFn h (ftsClimbM g.pos.nat r (g.owner r) (g.ch.leaf r) (g.ch.digits r) (d+1)
        (edgeRow v (posFin g.pos) ⟨r,hr⟩ ow ⟨d,hd⟩))).2 =
      ((List.range (d+1)).drop (if r = 0 then 2 else 0)).map (staticEdge v g r) := by
  intro ow d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd hs
    have he := eval_edgeRow ha (posFin g.pos) ⟨r,hr⟩ ow ⟨d,hd⟩ _ (S2769.digit_le g.ch hr d)
      (fun hr' => by change r = 0 at hr'; rw [if_pos hr'] at hs; exact hs)
    have hi := Corr.idx_lt (choice_leaf_lt g.ch hr) hd
    have ed : edgeVal v (posFin g.pos) ⟨r,hr⟩ ow ⟨d,hd⟩
        (g.ch.leaf r / 2 ^ (roundL r - 1 - d) ^^^ 1) (cap r d - (g.ch.digits r).getD d 0) =
        staticEdge v g r d := by
      unfold staticEdge edgeVal
      rw [dif_pos ⟨hi,Nat.sub_le _ _⟩, dif_pos ⟨hr, owner_bound g hr, hd, hi⟩]
    dsimp only [ow,posFin] at he
    erw [ftsClimbM,evalWithAnswerFn_bind,he]
    dsimp only
    rw [getD_map_range _ _ hi, List.range_succ, List.drop_append_of_le_length (by simpa using hs),
      List.map_append,List.map_singleton]
    split
    · rename_i stop
      have eq : d = (if r = 0 then 2 else 0) := by split_ifs at * <;> omega
      rw [evalWithAnswerFn_pure,List.drop_eq_nil_of_le (by rw [List.length_range,eq])]
      exact congrArg (fun x => [x]) ed
    · rename_i more
      have hb : (if r = 0 then 2 else 0) < d := by split_ifs at * <;> omega
      obtain _|d := d
      · omega
      have hn := row_succ ha (posFin g.pos) ⟨r,hr⟩ ow d hd (fun hr' => by
        change r = 0 at hr'; rw [if_pos hr'] at hb; exact hb)
      unfold rowEnds at hn
      dsimp only [ow,posFin] at hn
      rw [List.map_map]
      dsimp only [Function.comp_def]
      rw [evalWithAnswerFn_bind, hn, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      exact congrArg₂ List.append (ih d (by omega) (by omega) (by omega)) (congrArg (fun x => [x]) ed)

variable (sk : SecretKey) (t : HTab) (base : Hash)
local notation "oracle" => planted sk t base
local notation "seed" => skSeedOf sk

theorem own_edges (g : GoodDigest) (r : Nat) (hr : r < 15) (tops : List (Node × Node))
    (ht : r < 14 → tops = rows t.vals (posFin g.pos) (r+1)) :
    (Corr.own oracle seed g r tops (g.owner r)).2.2 =
      ((List.range (roundL r)).drop (if r = 0 then 2 else 0)).map (staticEdge t.vals g r) := by
  let ss := Corr.rowSeeds oracle seed g r
  have hg : r = 14 → GuardStarts t.vals (posFin g.pos) ss := fun he => by
    unfold ss Corr.rowSeeds; rw [if_pos he]; exact seeds sk t base _
  have he : r = 14 → (g.ch.digits r).getD 2 0 ≤ 19 := fun he => by
    have H := S2769.digit_le g.ch hr 2
    rw [he] at H ⊢; exact H
  have hl := leaves (PlantU.sites sk t base) (posFin g.pos) ⟨r,hr⟩ ⟨_,owner_bound g hr⟩
    tops ss ((g.ch.digits r).getD 2 0) hg he ht
  have hc := climb_edges (PlantU.sites sk t base) g r hr _ (bottom ⟨r,hr⟩).isLt (cutoff_le ⟨r,hr⟩)
  rw [bottom_succ] at hc
  rw [Corr.own, ← posU_nat, Corr.eval_owner]
  dsimp only [Corr.lvs]
  erw [hl]
  exact hc

theorem next_tops (g : GoodDigest) (r : Nat) (hr : r < 15) (h0 : 0 < r)
    (tops : List (Node × Node)) (ht : r < 14 → tops = rows t.vals (posFin g.pos) (r+1)) :
    Corr.nextTops oracle seed g r tops = rows t.vals (posFin g.pos) r := by
  have e := owner_row sk t base g r hr tops ht
  dsimp only at e
  rw [eval_seqM_range,blocks_pos _ _ _ h0] at e
  exact e

def staticRows (v : CircuitVals) (g : GoodDigest) (n : Nat) :=
  (List.range n).flatMap fun r =>
    ((List.range (roundL r)).drop (if r = 0 then 2 else 0)).map (staticEdge v g r)

theorem all_edges (g : GoodDigest) : ∀ n ≤ 15, ∀ tops : List (Node × Node),
    (n < 15 → tops = rows t.vals (posFin g.pos) n) →
    (evalWithAnswerFn oracle (ftsRoundsM seed g n tops)).2.2 = staticRows t.vals g n := by
  intro n
  induction n with
  | zero => intro _ _ _; rfl
  | succ r ih =>
    intro hr tops ht
    have hh := fun h : r < 14 => ht (by omega)
    rw [Corr.rounds_succ _ _ _ hr]
    dsimp only
    rw [own_edges sk t base g r hr tops hh,staticRows,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    refine congrArg (· ++ _) ?_
    by_cases hz : r = 0
    · subst r; rfl
    · exact ih (by omega) _ (fun _ => next_tops sk t base g r hr (Nat.pos_of_ne_zero hz) tops hh)

def sentGuard (v : CircuitVals) (g : GoodDigest) :=
  guardVal v (posFin g.pos) (g.owner 14) (g.ch.leaf 14) (19 - (g.ch.digits 14).getD 2 0)

theorem final_guard (g : GoodDigest) :
    (evalWithAnswerFn oracle (ftsRoundsM seed g ROUNDS [])).2.1 = sentGuard t.vals g := by
  have ho : g.owner 14 < 512 := owner_bound g (r := 14) (by decide)
  have hx : g.ch.leaf 14 < 4 := choice_leaf_lt g.ch (r := 14) (by decide)
  have he : (g.ch.digits 14).getD 2 0 ≤ 19 := S2769.digit_le g.ch (r := 14) (by decide) 2
  have e0 : (Corr.rowSeeds oracle seed g 14).getD (4*g.owner 14 + g.ch.leaf 14) 0 =
      guardVal t.vals (posFin g.pos) (g.owner 14) (g.ch.leaf 14) 0 := by
    unfold guardVal Corr.rowSeeds
    rw [dif_pos ⟨ho,hx,Nat.zero_le _⟩, if_pos rfl]
    exact seeds sk t base (posFin g.pos) ⟨_,ho⟩ ⟨_,hx⟩
  rw [show ROUNDS = 14+1 from rfl, Corr.rounds_succ _ _ _ (r := 14) (by decide)]
  dsimp only [if_pos rfl, Corr.own]
  rw [Corr.eval_owner]
  simp only [Corr.lvs,ftsLeavesM,if_true]
  rw [eval_seqM_range,getD_map_range _ _ hx,e0,ftsChainSaveM,evalWithAnswerFn_bind,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
  have hf := eval_guardChain (PlantU.sites sk t base) (posFin g.pos) _ _ ho hx (19 - (g.ch.digits 14).getD 2 0) 0 (by omega)
  rw [Nat.zero_add] at hf
  exact hf

end ShrincsGolfCandidate.S2769.Red.SignU
