import ShrincsGolfCandidate.F139_2846.Machine.SignHtLeaves
import ShrincsGolfCandidate.F139_2846.Machine.SignCosts
import ShrincsGolfCandidate.F139_2846.Machine.SignWotsSearch

namespace ShrincsGolfCandidate.F139_2846.Machine.SignHtLower

open ShrincsGolf OracleComp
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.DigitsCarry
open ShrincsGolfCandidate.F139_2846.Simplex
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.SignHtLeaves
open ShrincsGolfCandidate.F139_2846.Machine.SignTreeIdeal

private theorem leaf_lt (pos : Nat) (l : Fin 4) : htLeafIdx pos l < 2 ^ htH l :=
  Nat.mod_lt _ (by positivity)

private def leafIndex (pos : Nat) (l : Fin 4) : Fin (2 ^ htH l) := ⟨htLeafIdx pos l, leaf_lt pos l⟩

private theorem sibling_lt (pos : Nat) (l : Fin 4) (k : Nat) (hk : k < htH l) :
    (htLeafIdx pos l / 2 ^ k) ^^^ 1 < 2 ^ (htH l - k) := by
  apply Nat.xor_lt_two_pow
  · apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ k)).2
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
    exact leaf_lt pos l
  · exact Nat.one_lt_two_pow (by omega)

private theorem auth_height (l : Fin 4) (j : Fin (authCount l)) : j.val + 1 < htH l := by
  have := j.isLt
  unfold authCount at this
  omega

/-- After digest acceptance, complete the selected leaf and sweep the layer.
    Subsequent layers use the raw 256-bit answer of the final merge. -/
def complete (seed : Node) (pos : Nat) (l : Fin 4) (auth₀ : NodeM)
    (counter : Nat) (digest : BitVec 256) : OracleComp HashSpec (HtLayerSig l × BitVec 256) := do
  let lf := leafIndex pos l
  let tree := htTreeAddr pos l
  let ls ← leaves seed l tree lf.val auth₀ (wotsRank l digest)
  let parentRows ← SignHtRows.merge l tree (htH l) 0 (fun j => (ls j).node)
  return (⟨(ls lf).prefixes.getD (fun _ => zeroNodeC),
    fun j => loNodeM (parentRows j.val ((lf.val / 2 ^ (j.val + 1)) ^^^ 1)),
    carryQuot l auth₀, counter⟩, parentRows (htH l - 1) 0)

section
attribute [local irreducible] reqXmssNode WotsSignIdeal.leaf SignHtRows.merge SignHtLeaves.leaves

theorem eval_complete (h : Hash) (seed : Node) (pos : Nat) (l : Fin 4)
    (auth₀ : NodeM) (counter : Nat) (child : BitVec 256)
    (ha : auth₀ = wotsLeafF h seed l (htTreeAddr pos l) (htLeafIdx pos l ^^^ 1)) :
    evalWithAnswerFn h (complete seed pos l auth₀ counter
      (h (reqWotsDigest l.val (htLeafIdx pos l) counter (htTreeAddr pos l) child))) =
      (signHtAtF h seed pos l child counter, xmssRoot256F h seed l (htTreeAddr pos l)) := by
  let lf := leafIndex pos l
  let ta := htTreeAddr pos l
  let rank := wotsRank l (h (reqWotsDigest l.val lf.val counter ta child))
  let ls := evalWithAnswerFn h (leaves seed l ta lf.val auth₀ rank)
  let ys := evalWithAnswerFn h (SignHtRows.merge l ta (htH l) 0 (fun j => (ls j).node))
  have hl (j : Fin (2 ^ htH l)) : (ls j).node = xmssNodeMF h seed l ta 0 j.val :=
    eval_leaf_node h seed l ta lf.val auth₀ rank ha j
  have hr (k j : Nat) (hk : k < htH l) (hj : j < 2 ^ (htH l - 1 - k)) :
      ys k j = h (reqXmssNode l.val (k + 1) j ta
        (xmssNodeMF h seed l ta k (2 * j)) (xmssNodeMF h seed l ta k (2 * j + 1))) := by
    change evalWithAnswerFn h (SignHtRows.merge l ta (htH l) 0 (fun j => (ls j).node)) k j = _
    have he := SignHtRows.eval_merge h seed l ta (htH l) 0 _ hl k j hk hj
    rw [Nat.zero_add] at he
    exact he
  have hat : ∀ j : Fin (authCount l),
      loNodeM (ys j.val ((lf.val / 2 ^ (j.val + 1)) ^^^ 1)) =
        xmssAuthF h seed l ta lf.val ⟨j.val + 1, auth_height l j⟩ := by
    intro j
    have hj := auth_height l j
    have hbound : (lf.val / 2 ^ (j.val + 1)) ^^^ 1 < 2 ^ (htH l - 1 - j.val) := by
      rw [show htH l - 1 - j.val = htH l - (j.val + 1) by omega]
      exact sibling_lt pos l (j.val + 1) hj
    rw [hr j.val _ (by omega) hbound]
    rfl
  have hroot : ys (htH l - 1) 0 = xmssRoot256F h seed l ta := by
    have hh := htH_pos l
    rw [hr _ 0 (by omega) (by positivity)]
    rw [Nat.sub_add_cancel hh]
    rfl
  have hp := eval_leaf_prefixes h seed l ta lf auth₀ rank
  have hq : auth₀ = xmssAuthF h seed l ta lf.val (authZero l) := by
    have he : xmssAuthF h seed l ta lf.val (authZero l) = wotsLeafF h seed l ta (lf.val ^^^ 1) := by
      simp only [xmssAuthF, authZero, pow_zero, Nat.div_one, xmssNodeMF]
    exact ha.trans he.symm
  change evalWithAnswerFn h (complete seed pos l auth₀ counter _) = _
  simp only [complete, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  change ((⟨(ls lf).prefixes.getD _, _, carryQuot l auth₀, counter⟩ : HtLayerSig l),
    ys (htH l - 1) 0) = _
  rw [hroot, hp, congrArg (carryQuot l) hq]
  simp only [signHtAtF, Option.getD_some, wotsSeedAt_pairs]
  congr 2
  funext j
  exact hat j

end

theorem complete_blocks (h : Hash) (seed : Node) (pos : Nat) (l : Fin 4)
    (auth₀ : NodeM) (counter : Nat) (digest : BitVec 256) :
    qBlocks h (complete seed pos l auth₀ counter digest) + leafBlocks l =
      SignCosts.layerBlocks l := by
  have hN : htN l = 2 ^ htH l := by fin_cases l <;> decide
  have hpos : 1 ≤ 2 ^ htH l := Nat.pow_pos (by decide)
  have hm := Nat.sub_add_cancel hpos
  have hMul := congrArg (· * leafBlocks l) hm
  simp only [Nat.add_mul, Nat.one_mul] at hMul
  let lf := leafIndex pos l
  let ta := htTreeAddr pos l
  let rank := wotsRank l digest
  let ls := evalWithAnswerFn h (leaves seed l ta lf.val auth₀ rank)
  have hc := (SignHtRows.merge_cost h l ta (htH l) 0 (fun j => (ls j).node)).1
  simp only [complete, qBlocks_bind, leaves_blocks, qBlocks_pure, Nat.add_zero,
    SignCosts.layerBlocks, hN]
  rw [Nat.mul_succ]
  change (2 ^ htH l - 1) * leafBlocks l +
    qBlocks h (SignHtRows.merge l ta (htH l) 0 (fun j => (ls j).node)) + leafBlocks l =
      2 ^ htH l * leafBlocks l + 2 ^ htH l - 1
  omega

theorem complete_bounded (seed : Node) (pos : Nat) (l : Fin 4) (auth₀ : NodeM)
    (counter : Nat) (digest : BitVec 256) :
    AllQueriesBounded (complete seed pos l auth₀ counter digest) := by
  refine allQueriesBounded_bind (leaves_bounded seed l _ _ _ _) fun ls => ?_
  exact allQueriesBounded_bind (SignHtRows.merge_bounded l _ _ 0 (fun j => (ls j).node))
    fun _ => trivial

end ShrincsGolfCandidate.F139_2846.Machine.SignHtLower
