-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.Security
import ShrincsGolfCandidate.Match.RedBillDet2
import ShrincsGolfCandidate.Match.UnsentCap

/-! The top search can fail before a digest is drawn. Refresh all folded
leaf answers jointly with its first-read stream, leaving their inputs fixed. -/
namespace ShrincsGolfCandidate.S2769.Red.PkI

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.BudF (pr pr_equiv pr_prod sum_div_card_le)
open ShrincsGolfCandidate.S2795.Budgets (roRun)
open ShrincsGolfCandidate.S2795.Security (ofQ)
open scoped ENNReal BigOperators

attribute [local instance 10] Classical.propDecidable
abbrev Draw := Leak.LeafDraw × (TimeN → BitVec 256)

/-- This is an exchange of independent coordinates, without conditioning
on a chosen nonce or an output value. -/
noncomputable def exchange (x : Plant × Draw) : Plant × Draw :=
  let w := x.1
  let g := x.2.1
  let old := fun s => match s with
    | .htLeaf .. => w.av s
    | _ => g s
  ({ w with av := (Leak.refresh w.vals g).av, sr := Function.update w.sr topTree x.2.2 },
    (old,w.sr topTree))

theorem exchange_twice (x : Plant × Draw) : exchange (exchange x) = x := by
  obtain ⟨⟨k,d,b,a,s,r⟩,g,f⟩ := x
  simp only [exchange, Function.update_idem, Function.update_self,Function.update_eq_self]
  congr 2
  all_goals funext i; cases i <;> rfl

noncomputable def swap : Plant × Draw ≃ Plant × Draw :=
  ⟨exchange,exchange,exchange_twice,exchange_twice⟩

theorem swap_top (w : Plant) (x : Draw) :
    ¬ TreesOk (swap (w,x)).1.vals (swap (w,x)).1.sr ↔
      pairOf (Leak.refresh w.vals x.1) x.2 topTree = none := by
  simp only [TreesOk,swap,Equiv.coe_fn_mk,exchange,Function.update_self]
  exact Option.not_isSome_iff_eq_none

theorem top_room : topTree.shape.hard ≤ TIMES := by decide +kernel

theorem room_search {t : STree} (v : CircuitVals) (c : Memo.Fixed)
    (hp : Signer.Plain (ctxOf v t)) (hr : t.shape.hard ≤ TIMES) : Memo.Room (srchM (ctxOf v t) t) c 0 := by
  intro H _
  rw [zero_add]
  exact (Signer.search2_calls H (ctxOf v t) hp t.shape t.height).trans hr

section
variable [Fintype Site]

theorem pair_law (v : CircuitVals) (t : STree)
    (hp : Signer.Plain (ctxOf v t)) (hr : t.shape.hard ≤ TIMES) :
    𝒮[(simulateQ HashSpec.randomOracle (srchM (ctxOf v t) t)).run' ∅] =
    𝒮[do let g ← $ᵗ Leak.LeafDraw
         let f ← $ᵗ (TimeN → BitVec 256)
         pure (pairOf (Leak.refresh v g) f t)] := by
  rw [Leak.joint_law v]
  refine evalSPMF_bind_congr' _ fun g => ?_
  have h := room_search (t:=t) v (fixedLeaf (Leak.refresh v g)) hp hr
  rw [Leak.run'_law _ _ h]
  simp only [pairOf,srchRun,Leak.refresh_ctx]

omit [Fintype Site] in
theorem top_bound (v : CircuitVals) :
    Pr[fun x => x.1 = none | roRun (srchM (ctxOf v topTree) topTree) ∅] ≤ ofQ (1/2^136) := by
  obtain ⟨inj,fits⟩ := Signer.ask_ht 3 0 (by decide) (by decide)
    (leafVals v 3 ⟨0,by decide⟩)
  obtain ⟨_,_,valid,_⟩ := Signer.okb_sound (Signer.ok_ht 3 (by decide)).1
  refine (Signer.search2_fail_modular _ (fun _ _ _ => rfl) (Signer.ok_ht 3 (by decide)).2
    inj fits valid (fun _ => rfl)).trans ?_
  unfold ofQ
  push_cast
  exact ENNReal.ofReal_le_ofReal Signer.err_ht3

theorem fresh_fail (v : CircuitVals) :
    pr (fun x : Draw => pairOf (Leak.refresh v x.1) x.2 topTree = none) ≤ ofQ (1/2^136) := by
  have he : Pr[fun x => x = none | do let g ← $ᵗ Leak.LeafDraw
                                        let f ← $ᵗ (TimeN → BitVec 256)
                                        pure (pairOf (Leak.refresh v g) f topTree)] ≤ ofQ (1/2^136) := by
    refine le_trans (le_of_eq (probEvent_congr' (fun _ _ => Iff.rfl) (pair_law v topTree (fun _ _ _ => rfl) top_room).symm)) ?_
    rw [StateT.run'_eq,probEvent_map]
    exact top_bound v
  rw [pr_prod]
  rw [probEvent_bind_eq_expectedValue, S2795.Red.Gen.ev_uniform, mul_comm, ← div_eq_mul_inv] at he
  refine le_trans (le_of_eq ?_) he
  refine congrArg (· / _) (Finset.sum_congr rfl fun g _ => ?_)
  rw [← CapU.pr_unif]
  let f := fun a : TimeN → BitVec 256 => pairOf (Leak.refresh v g) a topTree
  have hm := probEvent_map ($ᵗ (TimeN → BitVec 256)) f (fun x => x = none)
  rw [map_eq_bind_pure_comp] at hm
  exact hm.symm

theorem trees_share [Fintype Plant] :
    pr (fun w : Plant => ¬ TreesOk w.vals w.sr) ≤ ofQ (1/2^136) := by
  let E := fun w : Plant => ¬ TreesOk w.vals w.sr
  have eq := CapU.pr_part (Equiv.refl (Plant × Draw)) E
  refine le_trans ((pr_equiv swap (fun x => E x.1)).trans eq).symm.le ?_
  rw [pr_prod]
  refine sum_div_card_le _ _ fun w => ?_
  exact le_trans (S2795.BudF.pr_congr (fun x => swap_top w x)).le (fresh_fail w.vals)
end

theorem trees_fail_tight :
    Pr[fun w : Plant => ¬ TreesOk w.vals w.sr | $ᵗ Plant] ≤ ofQ (1/2^136) := by
  let _ : Finite Site := PkACD.finite_site
  let _ : Fintype Site := Fintype.ofFinite _
  let _ : Fintype Plant := Fintype.ofFinite _
  exact (CapU.pr_unif _).trans_le trees_share

theorem trees_fail :
    Pr[fun w : Plant => ¬ TreesOk w.vals w.sr | $ᵗ Plant] ≤ ofQ (33/10/2^130) := by
  refine trees_fail_tight.trans ?_
  unfold ofQ
  exact ENNReal.ofReal_le_ofReal (by norm_num)

end ShrincsGolfCandidate.S2769.Red.PkI
