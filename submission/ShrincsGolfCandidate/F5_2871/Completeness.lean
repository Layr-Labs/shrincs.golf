import ShrincsGolfCandidate.F5_2871.CompletenessBase
import ShrincsGolfCandidate.F5_2871.JointCompleteness

/-!
# F5_2871 Completeness and Eager-Oracle Grinding Infrastructure (`S = 2,843 B`)

Proves `f5_completeness`: for every secret key, every one of the `2^256` messages signs and
verifies simultaneously under a single random oracle `H` with probability at least `1 - 2^-128`
(exact failure union bound `≤ 0.50 * 2^-128`):
- 6-block query bound (`q.1 < 6`, since `l ≤ 23` fits in 8B-header `qBlock6`),
- 97-bit counter-mode salt walk (`2^25` trials, `failExponent = 435`, margin `179` bits over `2^256` msgs),
- 4 pure power-of-2 hypertree layers (`ctrBits = [23, 23, 23, 22]`, `failExponent = [229, 247, 229, 139]`,
  margins `[185, 149, 163, 144]` bits over `[2^37, 2^27, 2^17, 2^8]` layer positions),
- Exact Radix-35 `merkleWords` lower bound (`layerCount l * (64 * QUINT_PAIR_NZ)`).

Exposes the eager-oracle, domain-split, and geometric-search helpers for `F5_2871.Budgets`.
-/

namespace ShrincsGolfCandidate.F5_2871.Completeness

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.F5_2871
open Requests Digits OccOwner BgsCode Spec Rates
open scoped ENNReal BigOperators

set_option maxRecDepth 8192
set_option linter.constructorNameAsVariable false
set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] tableSampler drawTable extend
attribute [local irreducible] bgsRoot256F xmssRoot256F

/-! ### Signing failure union bound (`≤ 2^-128`) and Completeness -/

def signingFailure (h : Hash) (sk : SecretKey) : Prop :=
  (∃ msg, (ftsFor h sk msg).ctr h = none) ∨ (∃ t : Position, JointFail (wotsFor h sk) h t)

private theorem dyadic_union (positions trials bits : Nat) (hle : positions + bits ≤ trials) :
    (2 : ENNReal) ^ positions * (1 / (2 : ENNReal) ^ trials) ≤ 1 / (2 : ENNReal) ^ bits := by
  rw [← mul_div_assoc, mul_one, ENNReal.div_le_iff (by positivity) (by finiteness),
    ← ENNReal.mul_div_right_comm,
    ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl (by finiteness)), one_mul, ← pow_add]
  exact pow_right_mono₀ (by norm_num) hle

private theorem finite_union {A : Type} [Fintype A] (event : A → FinHash → Prop)
    (bound : FinHash → Prop) (hbound : ∀ f, bound f ↔ ∃ a, event a f) (ε : ENNReal)
    (h : ∀ a, Pr[event a | drawTable] ≤ ε) :
    Pr[bound | drawTable] ≤ (Fintype.card A : ENNReal) * ε := by
  classical
  have he : bound = (fun f => ∃ a, a ∈ (Finset.univ : Finset A) ∧ event a f) := by
    funext f
    apply propext
    simpa only [Finset.mem_univ, true_and] using hbound f
  rw [he]
  refine (probEvent_exists_finset_le_sum Finset.univ drawTable event).trans ?_
  calc
    _ ≤ ∑ _a : A, ε := Finset.sum_le_sum (fun a _ => h a)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

private theorem fixed_search_union {A : Type} [Fintype A] {k : Option (Fin 4)}
    (s : A → Search k) (positionBits boundBits : Nat) (hc : Fintype.card A ≤ 2 ^ positionBits)
    (ht : positionBits + boundBits ≤ failExponent k) :
    Pr[fun f => ∃ a, (s a).ctr (extend ∅ f) = none | drawTable] ≤ 1 / (2 : ENNReal) ^ boundBits := by
  refine (finite_union (fun a f => (s a).ctr (extend ∅ f) = none) _ (fun _ => Iff.rfl) _
    (fun a => search_tail (s a))).trans ?_
  have hc' : (Fintype.card A : ENNReal) ≤ 2 ^ positionBits := by exact_mod_cast hc
  exact (mul_le_mul' hc' le_rfl).trans (dyadic_union _ _ _ ht)

private theorem conditional_failure (sk : SecretKey) (f : FinHash) :
    Pr[fun g => signingFailure (extend ∅ (merge nonGrind f g)) sk | drawTable] ≤
      1 / (2 : ENNReal) ^ (128 : Nat) := by
  let fts : FinHash → Prop := fun g => ∃ msg, (ftsFor (extend ∅ f) sk msg).ctr (extend ∅ g) = none
  let joint : FinHash → Prop := fun g => ∃ t : Position, JointFail (wotsFor (extend ∅ f) sk) (extend ∅ g) t
  have he : (fun g => signingFailure (extend ∅ (merge nonGrind f g)) sk) = fun g => fts g ∨ joint g := by
    funext g
    simp only [signingFailure, JointFail, fts, joint, ftsFor_merge, wotsFor_merge, Search.ctr,
      Search.pred_merge_nonGrind]
  rw [he]
  have hfts : Pr[fts | drawTable] ≤ 1 / (2 : ENNReal) ^ (179 : Nat) :=
    fixed_search_union (ftsFor (extend ∅ f) sk) 256 179 (card_bits 256).le (by decide)
  have hle : 1 / (2 : ENNReal) ^ (179 : Nat) ≤ 1 / (2 : ENNReal) ^ (128 : Nat) := by
    rw [one_div, one_div]
    exact ENNReal.inv_le_inv.2 (pow_le_pow_right₀ (by norm_num) (by norm_num))
  refine (probEvent_or_le drawTable _ _).trans ((add_le_add hfts (joint_failure_le sk f)).trans ?_)
  rw [add_tsub_cancel_of_le hle]

theorem any_signing_failure (sk : SecretKey) :
    Pr[fun f => signingFailure (extend ∅ f) sk | drawTable] ≤ FAILURE := by
  simpa only [FAILURE] using event_merge nonGrind _ _ (conditional_failure sk)

private theorem findWotsCtr_eq (h : Hash) (sk : SecretKey) (t : Position) (l : Fin 4) :
    findWotsCtrF h l (htLeafIdx t.val l) (htTreeAddr t.val l)
        (childRoot h (skSeedOf sk) l (layerIndex l t).val)
        (htTargetF h (skSeedOf sk) t.val l) =
      (wotsFor h sk l (layerIndex l t)).ctr h := by
  rw [layer_leaf_eq, layer_addr_eq, htTarget_layer_eq]
  rfl

private theorem sign_layer_succeeds (h : Hash) (sk : SecretKey) (t : Position) (l : Fin 4) (c : Nat)
    (ok : (wotsFor h sk l (layerIndex l t)).ctr h = some c) :
    ∃ sig : HtLayerSig l, signHtLayerF h (skSeedOf sk) t.val l
        (childRoot h (skSeedOf sk) l (layerIndex l t).val) =
      some (sig, xmssRoot256F h (skSeedOf sk) l (htTreeAddr t.val l)) ∧ sig.ctr.toNat = c := by
  unfold signHtLayerF
  dsimp only [Bind.bind, Option.bind, Pure.pure]
  cases hc : findWotsCtrF h l (htLeafIdx t.val l) (htTreeAddr t.val l)
      (childRoot h (skSeedOf sk) l (layerIndex l t).val)
      (htTargetF h (skSeedOf sk) t.val l) with
  | none => exact absurd ((hc.symm.trans (findWotsCtr_eq h sk t l)).trans ok) (by simp)
  | some ctr =>
    have e : ctr = c := Option.some.inj ((hc.symm.trans (findWotsCtr_eq h sk t l)).trans ok)
    have hlt : ctr < 2 ^ htCtrBits l := by
      have fo := (findCtrAux_spec _ _ _ _ hc).2.1
      have hcap : 0 + (htGm l + 1) ≤ 2 ^ htCtrBits l := by fin_cases l <;> decide
      omega
    refine ⟨_, rfl, ?_⟩
    show (BitVec.ofNat (htCtrBits l) ctr).toNat = c
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, e]

theorem sign_succeeds (h : Hash) (sk : SecretKey) (msg : Message)
    (ok : ¬signingFailure h sk) : ∃ s, signStructF h sk msg = some s := by
  let baseSalt := saltOf (h (reqPrfMsg (skPrfOf sk) msg))
  have hfts : findFtsCtrF h (gcTgtF h (skSeedOf sk)) baseSalt msg ≠ none := fun hn => ok (Or.inl ⟨msg, hn⟩)
  cases hc : findFtsCtrF h (gcTgtF h (skSeedOf sk)) baseSalt msg with
  | none => exact (hfts hc).elim
  | some walkIdx =>
    let d := decodeHMsg (h (reqHMsgFolded (foldSalt baseSalt walkIdx) msg))
    let t := d.pos
    have good : ¬ JointFail (wotsFor h sk) h t := fun hn => ok (Or.inr ⟨t, hn⟩)
    obtain ⟨c, hcs, hjoint⟩ := Classical.not_not.mp good
    obtain ⟨s0, h0, e0⟩ := sign_layer_succeeds h sk t ⟨0, by decide⟩ _ (hcs _)
    obtain ⟨s1, h1, e1⟩ := sign_layer_succeeds h sk t ⟨1, by decide⟩ _ (hcs _)
    obtain ⟨s2, h2, e2⟩ := sign_layer_succeeds h sk t ⟨2, by decide⟩ _ (hcs _)
    obtain ⟨s3, h3, e3⟩ := sign_layer_succeeds h sk t ⟨3, by decide⟩ _ (hcs _)
    have hcr0 : childRoot h (skSeedOf sk) ⟨0, by decide⟩ (layerIndex ⟨0, by decide⟩ t).val =
        bgsRoot256F h (skSeedOf sk) (BitVec.ofNat 64 t.val) := by
      dsimp only [childRoot, layerIndex]
      congr 1
      change BitVec.ofNat 64 (t.val / 1) = BitVec.ofNat 64 t.val
      rw [Nat.div_one]
    have hcr1 : childRoot h (skSeedOf sk) ⟨1, by decide⟩ (layerIndex ⟨1, by decide⟩ t).val =
        xmssRoot256F h (skSeedOf sk) ⟨0, by decide⟩ (htTreeAddr t.val ⟨0, by decide⟩) := rfl
    have hcr2 : childRoot h (skSeedOf sk) ⟨2, by decide⟩ (layerIndex ⟨2, by decide⟩ t).val =
        xmssRoot256F h (skSeedOf sk) ⟨1, by decide⟩ (htTreeAddr t.val ⟨1, by decide⟩) := rfl
    have hcr3 : childRoot h (skSeedOf sk) ⟨3, by decide⟩ (layerIndex ⟨3, by decide⟩ t).val =
        xmssRoot256F h (skSeedOf sk) ⟨2, by decide⟩ (htTreeAddr t.val ⟨2, by decide⟩) := rfl
    have h0' : signHtLayerF h (skSeedOf sk) t.val ⟨0, by decide⟩ (bgsRoot256F h (skSeedOf sk) (BitVec.ofNat 64 t.val)) =
        some (s0, xmssRoot256F h (skSeedOf sk) ⟨0, by decide⟩ (htTreeAddr t.val ⟨0, by decide⟩)) :=
      Eq.mp (congrArg (fun x => signHtLayerF h (skSeedOf sk) t.val ⟨0, by decide⟩ x =
        some (s0, xmssRoot256F h (skSeedOf sk) ⟨0, by decide⟩ (htTreeAddr t.val ⟨0, by decide⟩))) hcr0) h0
    have h1' : signHtLayerF h (skSeedOf sk) t.val ⟨1, by decide⟩ (xmssRoot256F h (skSeedOf sk) ⟨0, by decide⟩ (htTreeAddr t.val ⟨0, by decide⟩)) =
        some (s1, xmssRoot256F h (skSeedOf sk) ⟨1, by decide⟩ (htTreeAddr t.val ⟨1, by decide⟩)) :=
      Eq.mp (congrArg (fun x => signHtLayerF h (skSeedOf sk) t.val ⟨1, by decide⟩ x =
        some (s1, xmssRoot256F h (skSeedOf sk) ⟨1, by decide⟩ (htTreeAddr t.val ⟨1, by decide⟩))) hcr1) h1
    have h2' : signHtLayerF h (skSeedOf sk) t.val ⟨2, by decide⟩ (xmssRoot256F h (skSeedOf sk) ⟨1, by decide⟩ (htTreeAddr t.val ⟨1, by decide⟩)) =
        some (s2, xmssRoot256F h (skSeedOf sk) ⟨2, by decide⟩ (htTreeAddr t.val ⟨2, by decide⟩)) :=
      Eq.mp (congrArg (fun x => signHtLayerF h (skSeedOf sk) t.val ⟨2, by decide⟩ x =
        some (s2, xmssRoot256F h (skSeedOf sk) ⟨2, by decide⟩ (htTreeAddr t.val ⟨2, by decide⟩))) hcr2) h2
    have h3' : signHtLayerF h (skSeedOf sk) t.val ⟨3, by decide⟩ (xmssRoot256F h (skSeedOf sk) ⟨2, by decide⟩ (htTreeAddr t.val ⟨2, by decide⟩)) =
        some (s3, xmssRoot256F h (skSeedOf sk) ⟨3, by decide⟩ (htTreeAddr t.val ⟨3, by decide⟩)) :=
      Eq.mp (congrArg (fun x => signHtLayerF h (skSeedOf sk) t.val ⟨3, by decide⟩ x =
        some (s3, xmssRoot256F h (skSeedOf sk) ⟨3, by decide⟩ (htTreeAddr t.val ⟨3, by decide⟩))) hcr3) h3
    unfold signStructF
    dsimp only [Bind.bind, Option.bind, Pure.pure]
    rw [show findFtsCtrF h (gcTgtF h (skSeedOf sk)) (saltOf (h (reqPrfMsg (skPrfOf sk) msg))) msg = some walkIdx from hc]
    dsimp only
    rw [show signHtLayerF h (skSeedOf sk) t.val ⟨0, by decide⟩ (bgsRoot256F h (skSeedOf sk) (BitVec.ofNat 64 t.val)) =
      some (s0, xmssRoot256F h (skSeedOf sk) ⟨0, by decide⟩ (htTreeAddr t.val ⟨0, by decide⟩)) from h0']
    dsimp only
    rw [h1']
    dsimp only
    rw [h2']
    dsimp only
    rw [h3']
    dsimp only
    have hj : JointOK s0.ctr.toNat s1.ctr.toNat s2.ctr.toNat s3.ctr.toNat = true := by
      rw [e0, e1, e2, e3]; exact hjoint
    rw [if_pos hj]
    exact ⟨_, rfl⟩

/-- **F5_2871 Completeness:** every secret key succeeds on all `2^256` messages with probability `≥ 1 - 2^-128`. -/
theorem f5_completeness {layout : Layout} {image : Program → Riscv.Image}
    (href : F5OutputRefines layout image) (hbnd : F5QueriesBounded layout image) :
    (f5Sub layout image).Completeness := by
  intro sk
  let run := (f5Sub layout image).everyMessageSucceeds sk
  let check : FinHash → Bool := fun f => evalWithAnswerFn (extend ∅ f) run
  have hlaw : 𝒮[withRandomOracle run] = 𝒮[check <$> drawTable] := by
    rw [withRandomOracle, map_eq_bind_pure_comp]
    exact eager run (every_message_bounded hbnd sk) ∅
  change 1 - FAILURE ≤ Pr[= true | withRandomOracle run]
  rw [← probEvent_eq_eq_probOutput, event_eq_of_law hlaw, probEvent_map]
  apply probEvent_one_sub_le_of_compl_le drawTable_no_failure
  refine (probEvent_mono (q := fun f => signingFailure (extend ∅ f) sk) ?_).trans (any_signing_failure sk)
  intro f _ hfail
  by_contra hn
  apply hfail
  apply all_messages_success sk
  intro msg
  obtain ⟨s, hs⟩ := sign_succeeds (extend ∅ f) sk msg hn
  exact honest_success href _ sk msg s hs

end ShrincsGolfCandidate.F5_2871.Completeness
