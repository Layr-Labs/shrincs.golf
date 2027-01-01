-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.HalfLawBinom
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.HazardReserveHalf
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.GuessResample
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.G2Adaptive
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.G2SupplyTopError
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.DetachedPrices
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
set_option exponentiation.threshold 512
set_option maxHeartbeats 1200000
set_option maxRecDepth 16384
section
noncomputable section
namespace A156.HalfLaw
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899 ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.S2795.Eager ShrincsGolfCandidate.S2795.Cost
open A156.Trace A156.Flow A156.Frozen A156.Detach A156.Sampling A156.Paid A156.Window
open A156.Support A156.Supply A156.Frequency A156.Accepted A156.Partition A156.Tail A156.C4
open A156.Early.KeyHiding A156.Early.FlowBridge A156.Early.StoppedPrefix A156.Early.LoggedForgery
open A156.G2.Thinning A156.G2.Thinning.B1 A156.G2.Lift A156.G2.Adaptive A156.G2.Schedule
open A156.G2.Supply A156.G2.Consumer
open A156.R97Bridge A156.R97Proj A156.DetachedPrices A156.Guess A156.R97Prob A156.Hazard
open A156.C4Gates
open scoped BigOperators ENNReal Classical
local notation "W" => A156.Window.World
local notation "Msg" => A156.Paid.Message
local notation "rInd" => ShrincsGolfCandidate.Bgs4.Ext2899.R97.ind
attribute [-instance] OracleSpec.instDecidableEqDomainOfDecidableEq
 OracleSpec.instDecidableEqRangeOfDecidableEq
attribute [local irreducible] A156.Frozen.Wire.pack A156.Frozen.verifier
 A156.Frozen.generate A156.Frozen.signFull A156.Flow.verify A156.Trace.play
 A156.Flow.keygen A156.Flow.sign A156.Flow.table A156.Flow.after A156.Flow.scan
 A156.Flow.attempt A156.Flow.stage A156.Flow.search A156.Frozen.retained
 loggedGameJob A156.Detach.background A156.Detach.HasSheet
 A156.R97Proj.honestSigOf A156.R97Proj.bgPk Frozen.gates A156.Frozen.signer
 A156.Frozen.forest A156.G2.Schedule.sheetBg0 A156.G2.Schedule.sheetTarget
 A156.G2.Schedule.sheetMaskList
 A156.Frozen.foreignHalf A156.Frozen.foreignRoot A156.Frozen.strike A156.Frozen.hit
 A156.HalfLaw.binsRle A156.HalfLaw.outs16 A156.HalfLaw.outs32 A156.HalfLaw.outs64
 A156.HalfLaw.pmfW16 A156.HalfLaw.pmfW32 A156.HalfLaw.pmfW64
 A156.HalfLaw.classScaledSum A156.HalfLaw.totalScaledHalf
def classOfOwner : C4.Owner→ Fin 3
 | .u16=>0
 | .u32=>1
 | .u64=>2
def classOfPos (p : Position) : Fin 3 :=
 classOfOwner (Tail.stratum p)
theorem ownerVal_classOfPos (p : Position) : ownerVal (classOfPos p)=owners p:=by
 have h:=(Tail.shape_slot p).2
 unfold classOfPos classOfOwner
 cases hst : Tail.stratum p <;> simp [hst,ownerVal] at h ⊢ <;> exact h.symm
theorem slotVal_classOfPos (p : Position) : slotVal (classOfPos p)=(Tail.stratum p).slot:=by
 unfold classOfPos classOfOwner
 cases Tail.stratum p <;> rfl
theorem owners_pos (p : Position) : 0 < owners p:=by
 rw [← ownerVal_classOfPos p]
 generalize classOfPos p=k
 fin_cases k <;> decide
def markIdx (m : Mark) : Nat :=
 64 * m.owner + m.leaf.val
theorem markIdx_emit (β : Books) (p : Position) (i : Fin (span p)) (a : BitEnd) (u : Tail.Word) :
   markIdx (emit β p i a u)=(i.val % width p) / 2 ^ 27:=by
 set d : Draw:=Tail.record ((heads p).read i) a u
 have hwalk : Accepted.walk d 6=markIdx (Accepted.mark β d):=by
   unfold markIdx Accepted.mark
   exact at_root d
 have hhigh : Accepted.walk d 44 / 2 ^ 38=Accepted.walk d 6:=walk_high d 44 6 (by decide)
 have hcode : Accepted.walk d 44=((heads p).read i).1.val * 2048 + a.val:=final_code _ a u
 have hhead : ((heads p).read i).1.val=i.val % width p:=by
   simp [heads,together,Sampling.base,splitPair]
 change markIdx (Accepted.mark β d)=_
 rw [← hwalk,← hhigh,hcode,hhead]
 have ha : a.val < 2048:=a.isLt
 have hpow : (2 ^ 38 : Nat)=2048 * 2 ^ 27:=by decide
 rw [hpow,Nat.mul_comm (i.val % width p) 2048]
 rw [Nat.add_div_eq_of_add_mod_lt (a:=2048 * (i.val % width p)) (b:=a.val) (c:=2048 * 2 ^ 27)]
 · rw [Nat.mul_div_mul_left _ _ (by decide : 0 < 2048),
     Nat.div_eq_of_lt (show a.val < 2048 * 2 ^ 27 by omega),Nat.add_zero]
 · have hmod : 2048 * (i.val % width p) % (2048 * 2 ^ 27)=2048 * ((i.val % width p) % 2 ^ 27) :=
     Nat.mul_mod_mul_left 2048 (i.val % width p) (2 ^ 27)
   rw [hmod]
   have hlt : (i.val % width p) % 2 ^ 27 < 2 ^ 27:=Nat.mod_lt _ (by decide)
   omega
private theorem ratSum_finRange_eq_finset {n : Nat} (f : Fin n→ ℚ) :
    C4.ratSum ((List.finRange n).map f) = ∑ i : Fin n,f i:=by
  rw [DetachedPrices.ratSum_eq_sum,← List.ofFn_eq_map,List.sum_ofFn]
private theorem uniform_run_eq_sum {n : Nat} (hn : 0 < n) (f : Fin n→ ℚ) :
    (Tail.uniform n hn).run f=(n : ℚ)⁻¹ * ∑ i : Fin n,f i:=by
  change (n : ℚ)⁻¹ * C4.ratSum ((List.finRange n).map f)=_
  rw [ratSum_finRange_eq_finset]
private def modDivEquiv {M K R : Nat} (hM : 0 < M) (hK : 0 < K) (_hR : 0 < R) :
    (Fin R × Fin M) × Fin K ≃ Fin ((M * K) * R) where
  toFun p :=
    ⟨p.1.1.val * (M * K) + (p.1.2.val * K + p.2.val),by
      have h1 : p.1.2.val * K + p.2.val < M * K:=by
        have hm:=p.1.2.isLt; have hk:=p.2.isLt
        have : (p.1.2.val + 1) * K ≤ M * K:=Nat.mul_le_mul_right K hm
        rw [Nat.add_mul,Nat.one_mul] at this
        omega
      have hr:=p.1.1.isLt
      have h2 : (p.1.1.val + 1) * (M * K) ≤ R * (M * K):=Nat.mul_le_mul_right _ hr
      rw [Nat.add_mul,Nat.one_mul] at h2
      rw [Nat.mul_comm (M * K) R]
      omega⟩
  invFun i :=
    ((⟨i.val / (M * K),by
        rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos hM hK),Nat.mul_comm R (M * K)]; exact i.isLt⟩,
      ⟨(i.val % (M * K)) / K,by
        rw [Nat.div_lt_iff_lt_mul hK]; exact Nat.mod_lt _ (Nat.mul_pos hM hK)⟩),
     ⟨(i.val % (M * K)) % K,Nat.mod_lt _ hK⟩)
  left_inv p:=by
    have h1 : p.1.2.val * K + p.2.val < M * K:=by
      have hm:=p.1.2.isLt; have hk:=p.2.isLt
      have : (p.1.2.val + 1) * K ≤ M * K:=Nat.mul_le_mul_right K hm
      rw [Nat.add_mul,Nat.one_mul] at this
      omega
    have hdiv : (p.1.1.val * (M * K) + (p.1.2.val * K + p.2.val)) / (M * K)=p.1.1.val:=by
      rw [Nat.add_comm,Nat.add_mul_div_right _ _ (Nat.mul_pos hM hK),Nat.div_eq_of_lt h1,Nat.zero_add]
    have hmod : (p.1.1.val * (M * K) + (p.1.2.val * K + p.2.val)) % (M * K)=p.1.2.val * K + p.2.val:=by
      rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h1]
    have hq : (p.1.2.val * K + p.2.val) / K=p.1.2.val:=by
      rw [Nat.add_comm,Nat.add_mul_div_right _ _ hK,Nat.div_eq_of_lt p.2.isLt,Nat.zero_add]
    have hr' : (p.1.2.val * K + p.2.val) % K = p.2.val := by
      rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt p.2.isLt]
    rcases p with ⟨⟨r,j⟩,t⟩
    exact Prod.ext (Prod.ext (Fin.ext (by dsimp only; exact hdiv))
      (Fin.ext (by dsimp only; rw [hmod,hq])))
      (Fin.ext (by dsimp only; rw [hmod,hr']))
  right_inv i:=by
    apply Fin.ext
    dsimp only
    have h1 : (i.val % (M * K)) / K * K + (i.val % (M * K)) % K=i.val % (M * K):=by
      rw [Nat.mul_comm]; exact Nat.div_add_mod (i.val % (M * K)) K
    rw [h1,Nat.mul_comm (i.val / (M * K)) (M * K)]
    exact Nat.div_add_mod i.val (M * K)
private theorem uniform_mod_div_eq {M K R : Nat} (hM : 0 < M) (hK : 0 < K) (hR : 0 < R)
    (f : Nat→ ℚ) :
    (Tail.uniform ((M * K) * R) (Nat.mul_pos (Nat.mul_pos hM hK) hR)).run
      (fun i=>f ((i.val % (M * K)) / K)) =
      (Tail.uniform M hM).run (fun j=>f j.val):=by
  rw [uniform_run_eq_sum,uniform_run_eq_sum]
  have hsum : ∑ i : Fin ((M * K) * R),f ((i.val % (M * K)) / K) =
      ∑ p : (Fin R × Fin M) × Fin K,f p.1.2.val:=by
    refine (Fintype.sum_equiv (modDivEquiv hM hK hR)
      (fun p=>f p.1.2.val)
      (fun i=>f ((i.val % (M * K)) / K)) (fun p => ?_)).symm
    congr 1
    have h1 : p.1.2.val * K + p.2.val < M * K:=by
      have hm:=p.1.2.isLt; have hk:=p.2.isLt
      have : (p.1.2.val + 1) * K ≤ M * K:=Nat.mul_le_mul_right K hm
      rw [Nat.add_mul,Nat.one_mul] at this
      omega
    change p.1.2.val=(p.1.1.val * (M * K) + (p.1.2.val * K + p.2.val)) % (M * K) / K
    rw [Nat.add_comm (p.1.1.val * (M * K)),Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h1,
      Nat.add_comm (p.1.2.val * K),Nat.add_mul_div_right _ _ hK,
      Nat.div_eq_of_lt p.2.isLt,Nat.zero_add]
  rw [hsum,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← Finset.mul_sum]
  have hK0 : (K : ℚ) ≠ 0:=by exact_mod_cast hK.ne'
  have hR0 : (R : ℚ) ≠ 0:=by exact_mod_cast hR.ne'
  have hM0 : (M : ℚ) ≠ 0:=by exact_mod_cast hM.ne'
  push_cast
  field_simp [hM0,hK0,hR0]
theorem law_markIdx_uniform (β : Books) (y : Target) (p : Position) (f : Nat→ ℚ) :
   (law β y p).run (fun m=>f (markIdx m)) =
     (Tail.uniform (64 * owners p) (Nat.mul_pos (by decide) (owners_pos p))).run (fun j=>f j.val):=by
 rw [law,Tail.source_eq]
 change (starts p).run (fun i=>tails.run (fun a=>Tail.words.run (fun u=>f (markIdx (emit (pinned β) p i a u)))))=_
 have hinner : ∀ i : Fin (span p),
     tails.run (fun a=>Tail.words.run (fun u=>f (markIdx (emit (pinned β) p i a u)))) =
       f ((i.val % width p) / 2 ^ 27):=by
   intro i
   have hu : ∀ a : BitEnd,Tail.words.run (fun u=>f (markIdx (emit (pinned β) p i a u))) =
       f ((i.val % width p) / 2 ^ 27):=by
     intro a
     calc Tail.words.run (fun u => f (markIdx (emit (pinned β) p i a u)))
         = Tail.words.run (fun _=>f ((i.val % width p) / 2 ^ 27)) :=
             Tail.words.cong (fun u=>congrArg f (markIdx_emit (pinned β) p i a u))
       _=f ((i.val % width p) / 2 ^ 27):=Tail.words.const _
   calc tails.run (fun a => Tail.words.run (fun u => f (markIdx (emit (pinned β) p i a u))))
       = tails.run (fun _=>f ((i.val % width p) / 2 ^ 27)):=tails.cong hu
     _=f ((i.val % width p) / 2 ^ 27):=tails.const _
 rw [(starts p).cong hinner]
 have hw : width p=(64 * owners p) * 2 ^ 27:=by
   unfold width; rw [show (2 ^ 33 : Nat)=64 * 2 ^ 27 by decide]; ac_rfl
 have hR : 0 < 8112 * (52 ^ 12 * count p):=by
   have hs:=(Tail.shape p).2
   unfold span at hs
   exact Nat.pos_of_mul_pos_left hs
 have hsp : span p=((64 * owners p) * 2 ^ 27) * (8112 * (52 ^ 12 * count p)):=by
   unfold span; rw [hw]
 have hM : 0 < 64 * owners p:=Nat.mul_pos (by decide) (owners_pos p)
 have hK : 0 < 2 ^ 27:=by decide
 have hunif_eq : ∀ {a b : Nat} (ha : 0 < a) (hb : 0 < b) (_ : a=b) (g : Nat→ ℚ),
     (Tail.uniform a ha).run (fun i=>g i.val)=(Tail.uniform b hb).run (fun i=>g i.val):=by
   rintro a _ ha hb rfl g; rfl
 have hcongr : (Tail.starts p).run (fun i=>f ((i.val % width p) / 2 ^ 27)) =
     (Tail.uniform (((64 * owners p) * 2 ^ 27) * (8112 * (52 ^ 12 * count p)))
       (Nat.mul_pos (Nat.mul_pos hM hK) hR)).run
       (fun i=>f ((i.val % ((64 * owners p) * 2 ^ 27)) / 2 ^ 27)):=by
   rw [hw]
   exact hunif_eq (Tail.shape p).2 (Nat.mul_pos (Nat.mul_pos hM hK) hR) hsp
     (fun x=>f ((x % ((64 * owners p) * 2 ^ 27)) / 2 ^ 27))
 rw [hcongr]
 exact uniform_mod_div_eq hM hK hR f
theorem listMean_law_markIdx_uniform (β : Books) (y : Target) (p : Position) :
   ∀ (q : Nat) (F : List Nat→ ℚ),
     (listMean (law β y p) q).run (fun ms=>F (ms.map markIdx)) =
       (listMean (Tail.uniform (64 * owners p) (Nat.mul_pos (by decide) (owners_pos p))) q).run
         (fun js=>F (js.map Fin.val))
 | 0,_=>rfl
 | q + 1,F=>by
   change (law β y p).run (fun m=>(listMean (law β y p) q).run (fun ms=>F (markIdx m :: ms.map markIdx))) =
     (Tail.uniform (64 * owners p) (Nat.mul_pos (by decide) (owners_pos p))).run
       (fun j => (listMean (Tail.uniform (64 * owners p) (Nat.mul_pos (by decide) (owners_pos p))) q).run
         (fun js=>F (j.val :: js.map Fin.val)))
   have hstep : ∀ m : Mark,
       (listMean (law β y p) q).run (fun ms=>F (markIdx m :: ms.map markIdx)) =
         (listMean (Tail.uniform (64 * owners p) (Nat.mul_pos (by decide) (owners_pos p))) q).run
           (fun js=>F (markIdx m :: js.map Fin.val)) :=
     fun m=>listMean_law_markIdx_uniform β y p q (fun ns=>F (markIdx m :: ns))
   rw [(law β y p).cong hstep]
   exact law_markIdx_uniform β y p
     (fun a => (listMean (Tail.uniform (64 * owners p) (Nat.mul_pos (by decide) (owners_pos p))) q).run
       (fun js=>F (a :: js.map Fin.val)))
private theorem listMean_uniform_eq_finset_sum {M : Nat} (hM : 0 < M) :
    ∀ (q : Nat) (F : (Fin q→ Fin M)→ ℚ),
      (listMean (Tail.uniform M hM) q).run (fun js=>F (fun t=>js.getD t.val ⟨0,hM⟩)) =
        ((M : ℚ) ^ q)⁻¹ * ∑ tup : Fin q→ Fin M,F tup
  | 0,F=>by
    simp only [listMean,Mean.point,pow_zero,inv_one,one_mul]
    rw [Fintype.sum_unique]
    congr 1; funext t; exact Fin.elim0 t
  | q + 1,F=>by
    change (Tail.uniform M hM).run (fun x =>
      (listMean (Tail.uniform M hM) q).run (fun js =>
        F (fun t=>(x :: js).getD t.val ⟨0,hM⟩)))=_
    have hinner : ∀ x : Fin M,
        (listMean (Tail.uniform M hM) q).run (fun js =>
          F (fun t=>(x :: js).getD t.val ⟨0,hM⟩)) =
        ((M : ℚ) ^ q)⁻¹ * ∑ rest : Fin q→ Fin M,F (Fin.cons x rest):=by
      intro x
      have hcongr : ∀ js : List (Fin M),
          F (fun t=>(x :: js).getD t.val ⟨0,hM⟩) =
            F (Fin.cons x (fun s : Fin q=>js.getD s.val ⟨0,hM⟩)):=by
        intro js; congr 1; funext t
        cases t using Fin.cases <;> rfl
      rw [(listMean (Tail.uniform M hM) q).cong hcongr]
      exact listMean_uniform_eq_finset_sum hM q (fun rest=>F (Fin.cons x rest))
    rw [(Tail.uniform M hM).cong hinner,uniform_run_eq_sum]
    rw [← Finset.mul_sum,← mul_assoc,← mul_inv,pow_succ']
    congr 1
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (q + 1)=>Fin M))
      (fun p=>F (Fin.cons p.1 p.2)) F (fun _=>rfl)
private theorem list_sum_map_eq_finset {α : Type} (xs : List α) {q : Nat} (hq : xs.length=q)
    (dflt : α) (g : α → Nat) :
    (xs.map g).sum = ∑ t : Fin q,g (xs.getD t.val dflt):=by
  subst hq
  induction xs with
  | nil=>simp
  | cons a rest ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    change g a + ∑ t : Fin rest.length,g (rest.getD t.val dflt) =
      ∑ t : Fin (rest.length + 1),g ((a :: rest).getD t.val dflt)
    rw [Fin.sum_univ_succ]
    rfl
private theorem listMean_ind_le_one {α : Type} (a : Mean α) (q : Nat) (P : List α → Prop) :
    (listMean a q).run (fun xs=>Tail.ind (P xs)) ≤ 1:=by
  rw [← (listMean a q).const 1]
  exact (listMean a q).mono fun xs=>by
    unfold Tail.ind; split <;> decide
theorem listMean_law_foreignHalfAt_le (β : Books) (y : Target) (p : Position) (q : Nat) :
   let k:=classOfPos p
   (((listMean (law β y p) q).run (fun ms=>Tail.ind (ForeignHalfAt (owners p) ms)) : ℚ) : ℝ) ≤
     if q < 22 then 0
     else if q ≤ QMax then
       ((min BScale (2 * ownerVal k * (outsFor k).getD q 0) : Nat) : ℝ) / (BScale : ℝ)
     else 1:=by
 intro k
 by_cases h22 : q < 22
 · rw [if_pos h22]
   have h0 : (listMean (law β y p) q).run (fun ms=>Tail.ind (ForeignHalfAt (owners p) ms))=0:=by
     rw [← (listMean (law β y p) q).const 0]
     exact listMean_length_congr (law β y p) q fun ms hlen=>by
       have hnot : ¬ ForeignHalfAt (owners p) ms:=by
         rintro ⟨own,_,b,hfw⟩
         have hge:=(foreignHalfWindow_min_len hfw).2
         omega
       simp [Tail.ind,hnot]
   rw [h0,Rat.cast_zero]
 · rw [if_neg h22]
   by_cases hq : q ≤ QMax
   · rw [if_pos hq]
     set M:=64 * owners p
     have hM : 0 < M:=Nat.mul_pos (by decide) (owners_pos p)
     let scoreBad : List Nat → Prop := fun ns =>
       ∃ own < owners p,∃ b : Fin 2,512 ≤ (ns.map (winScoreIdx own b)).sum
     have hpt : (listMean (law β y p) q).run (fun ms=>Tail.ind (ForeignHalfAt (owners p) ms)) ≤
         (listMean (law β y p) q).run (fun ms=>Tail.ind (scoreBad (ms.map markIdx))):=by
       apply (listMean (law β y p) q).mono
       intro ms
       by_cases h : ForeignHalfAt (owners p) ms
       · rcases h with ⟨own,hown,b,hfw⟩
         have hsc : scoreBad (ms.map markIdx):=by
           refine ⟨own,hown,b,?_⟩
           rw [List.map_map]
           exact foreignHalfWindow_score_ge_512 hfw
         unfold Tail.ind
         rw [if_pos hsc]
         split <;> decide
       · unfold Tail.ind; rw [if_neg h]; split <;> decide
     have hpt_r : (((listMean (law β y p) q).run (fun ms=>Tail.ind (ForeignHalfAt (owners p) ms)) : ℚ) : ℝ) ≤
         (((listMean (law β y p) q).run (fun ms=>Tail.ind (scoreBad (ms.map markIdx))) : ℚ) : ℝ):=by
       exact_mod_cast hpt
     refine hpt_r.trans ?_
     rw [listMean_law_markIdx_uniform β y p q (fun ns=>Tail.ind (scoreBad ns))]
     let badTup : (Fin q → Fin M) → Prop := fun tup =>
       ∃ own < owners p,∃ b : Fin 2,512 ≤ ∑ t : Fin q,winScoreIdx own b (tup t).val
     have hlen_congr : (listMean (Tail.uniform M hM) q).run (fun js=>Tail.ind (scoreBad (js.map Fin.val))) =
         (listMean (Tail.uniform M hM) q).run (fun js=>Tail.ind (badTup (fun t=>js.getD t.val ⟨0,hM⟩))):=by
       refine listMean_length_congr (Tail.uniform M hM) q fun js hlen => ?_
       congr 1
       apply propext
       constructor <;> rintro ⟨own,hown,b,hs⟩ <;> refine ⟨own,hown,b,?_⟩
       · rw [List.map_map] at hs
         rwa [list_sum_map_eq_finset js hlen ⟨0,hM⟩ (winScoreIdx own b ∘ Fin.val)] at hs
       · rw [List.map_map,list_sum_map_eq_finset js hlen ⟨0,hM⟩ (winScoreIdx own b ∘ Fin.val)]
         exact hs
     rw [hlen_congr,listMean_uniform_eq_finset_sum hM q (fun tup=>Tail.ind (badTup tup))]
     have hsum_card : ∑ tup : Fin q→ Fin M,Tail.ind (badTup tup) =
         (((Finset.univ : Finset (Fin q→ Fin M)).filter badTup).card : ℚ):=by
       rw [Finset.card_filter,Nat.cast_sum]
       refine Finset.sum_congr rfl fun tup _ => ?_
       unfold Tail.ind; split_ifs <;> simp
     rw [hsum_card,Rat.cast_mul,Rat.cast_inv,Rat.cast_pow,Rat.cast_natCast,Rat.cast_natCast,
       inv_mul_eq_div]
     have hU:=uniform_tuple_foreignHalfAt_le k hq
     dsimp only at hU
     rw [if_pos (Nat.le_of_not_lt h22)] at hU
     have htr : (((Finset.univ : Finset (Fin q→ Fin M)).filter badTup).card : ℝ) / ((M : ℝ) ^ q) =
         (((Finset.univ : Finset (Fin q→ Fin (64 * ownerVal k))).filter
           (fun tup => ∃ own < ownerVal k,∃ b : Fin 2,512 ≤ ∑ t : Fin q,winScoreIdx own b (tup t).val)).card : ℝ) /
           (((64 * ownerVal k : Nat) : ℝ) ^ q):=by
       have hown_eq : owners p=ownerVal k:=(ownerVal_classOfPos p).symm
       change (((Finset.univ : Finset (Fin q→ Fin (64 * owners p))).filter
         (fun tup => ∃ own < owners p,∃ b : Fin 2,512 ≤ ∑ t : Fin q,winScoreIdx own b (tup t).val)).card : ℝ) /
         (((64 * owners p : Nat) : ℝ) ^ q)=_
       generalize owners p=u0 at hown_eq ⊢
       subst hown_eq
       rfl
     rw [htr]
     exact hU
   · rw [if_neg hq]
     exact_mod_cast listMean_ind_le_one (law β y p) q (ForeignHalfAt (owners p))
def ForeignHalfGlobal (β : Books) (E : List Position) (hpos : 0 < Tail.retained E)
  (L : List Answer) : Prop :=
 ∃ i : Fin E.length,
  ForeignHalfAt (owners E[i]) (extractAtList i (toStepTape β E hpos L))
theorem foreignHalfGlobal_mono {β : Books} {E : List Position} {hpos : 0 < Tail.retained E}
    {L₁ L₂ : List Answer} (hsub : ∀ a ∈ L₁,a ∈ L₂)
    (h : ForeignHalfGlobal β E hpos L₁) :
    ForeignHalfGlobal β E hpos L₂ := by
  obtain ⟨i,hi⟩:=h
  refine ⟨i,foreignHalfAt_mono (fun m hm => ?_) hi⟩
  rw [DetachedPrices.mem_at_iff] at hm ⊢
  obtain ⟨a,ha,heq⟩:=List.mem_map.mp hm
  exact List.mem_map.mpr ⟨a,hsub a ha,heq⟩
private theorem extractAtList_length_le {k : Nat} (p : Fin k) (xs : List (Fin k × Mark)) :
    (extractAtList p xs).length ≤ xs.length:=by
  induction xs with
  | nil=>exact Nat.zero_le _
  | cons s rest ih =>
    rcases s with ⟨i,m⟩
    simp only [extractAtList,List.length_cons]
    split_ifs
    · exact Nat.succ_le_succ ih
    · exact ih.trans (Nat.le_succ _)
theorem foreignHalfGlobal_min_len {β : Books} {E : List Position} {hpos : 0 < Tail.retained E}
    {L : List Answer} (h : ForeignHalfGlobal β E hpos L) :
    22 ≤ L.length:=by
  obtain ⟨i,_,_,_,hfw⟩:=h
  have h1:=(foreignHalfWindow_min_len hfw).2
  have h2:=extractAtList_length_le i (toStepTape β E hpos L)
  have h3 : (toStepTape β E hpos L).length=L.length:=List.length_map _
  omega
private theorem natChoose_eq_choose : ∀ (n k : Nat),C4.natChoose n k=Nat.choose n k
 | n,0=>by cases n <;> rfl
 | 0,_ + 1=>rfl
 | n + 1,k + 1=>by
  change C4.natChoose n k + C4.natChoose n (k + 1)=Nat.choose n k + Nat.choose n (k + 1)
  rw [natChoose_eq_choose n k,natChoose_eq_choose n (k + 1)]
private theorem c4_binomPMF_cast (N q : Nat) (l : ℚ) :
  ((C4.binomPMF N l q : ℚ) : ℝ)=A156.HalfLaw.binomPMF N (l : ℝ) q:=by
 unfold C4.binomPMF A156.HalfLaw.binomPMF
 rw [natChoose_eq_choose N q]
 simp only [Rat.cast_mul,Rat.cast_natCast,Rat.cast_pow,Rat.cast_sub,Rat.cast_one]
private theorem c4_sumRange_eq_finset (f : Nat→ ℚ) :
  ∀ n : Nat,C4.sumRange f n = ∑ q ∈ Finset.range n,f q
 | 0=>rfl
 | n + 1=>by rw [C4.sumRange_succ,c4_sumRange_eq_finset f n,Finset.sum_range_succ]
private theorem sumFinQ_eq_finset :
  ∀ {k : Nat} (f : Fin k→ ℚ),sumFinQ k f = ∑ i : Fin k,f i
 | 0,_=>by simp [sumFinQ]
 | k + 1,f=>by rw [sumFinQ,sumFinQ_eq_finset (fun i=>f i.castSucc),Fin.sum_univ_castSucc]
private theorem mean_sumFinQ {α : Type} (a : Mean α) :
    ∀ {k : Nat} (F : Fin k→ α → ℚ),
      a.run (fun x=>sumFinQ k (fun i=>F i x))=sumFinQ k (fun i=>a.run (F i))
  | 0,_=>a.const 0
  | k + 1,F=>by
    change a.run (fun x=>sumFinQ k (fun i=>F i.castSucc x) + F (Fin.last k) x) =
      sumFinQ k (fun i=>a.run (F i.castSucc)) + a.run (F (Fin.last k))
    rw [a.add,mean_sumFinQ a (fun i=>F i.castSucc)]
private theorem ind_exists_le_sumFinQ {k : Nat} (P : Fin k→ Prop) :
    Tail.ind (∃ i : Fin k,P i) ≤ sumFinQ k (fun i=>Tail.ind (P i)):=by
  rw [sumFinQ_eq_finset]
  by_cases h : ∃ i : Fin k,P i
  · obtain ⟨i₀,hi₀⟩:=h
    have hnn : ∀ i : Fin k,(0 : ℚ) ≤ Tail.ind (P i):=fun i=>by
      unfold Tail.ind; split <;> decide
    have h1 : Tail.ind (P i₀) ≤ ∑ i : Fin k,Tail.ind (P i) :=
      Finset.single_le_sum (fun i _=>hnn i) (Finset.mem_univ i₀)
    have hlhs : Tail.ind (∃ i : Fin k,P i)=1:=if_pos ⟨i₀,hi₀⟩
    have hrhs : Tail.ind (P i₀)=1:=if_pos hi₀
    rw [hlhs,← hrhs]
    exact h1
  · rw [Tail.ind,if_neg h]
    exact Finset.sum_nonneg fun i _=>by unfold Tail.ind; split <;> decide
private theorem count_fin_stratum_eq (E : List Position) (u : C4.Owner) :
   ((Finset.univ : Finset (Fin E.length)).filter (fun i=>Tail.stratum E[i]=u)).card =
     (E.filter (fun p=>Tail.stratum p == u)).length:=by
 induction E with
 | nil=>simp
 | cons p ps ih =>
   rw [List.filter_cons]
   have hcard : ((Finset.univ : Finset (Fin (p :: ps).length)).filter
       (fun i=>Tail.stratum (p :: ps)[i]=u)).card =
       (if Tail.stratum p=u then 1 else 0) +
       ((Finset.univ : Finset (Fin ps.length)).filter (fun i=>Tail.stratum ps[i]=u)).card:=by
     rw [Finset.card_filter,Finset.card_filter]
     change (∑ i : Fin (ps.length + 1),if Tail.stratum (p :: ps)[i]=u then 1 else 0)=_
     rw [Fin.sum_univ_succ]
     rfl
   rw [hcard,ih]
   by_cases h : Tail.stratum p=u
   · simp [h,Nat.add_comm]
   · have hb : (Tail.stratum p == u)=false:=beq_false_of_ne h
     simp [h,hb]
theorem multiTapeMean_foreignHalfGlobal_le (β : Books) (y : Target) (E : List Position)
   (nd : E.Nodup) (hY1 : B1.Y1 ≤ Tail.retained E) (hpos : 0 < Tail.retained E) :
   ((multiTapeMean β y E hpos NPad).run
     (fun τ => Tail.ind (∃ i : Fin E.length,ForeignHalfAt (owners E[i]) (extractAt i τ))) : ℚ) ≤
     A156.Frozen.foreignHalf:=by
 suffices H : ∀ (N : Nat),N=NPad→
     ((multiTapeMean β y E hpos N).run
       (fun τ => Tail.ind (∃ i : Fin E.length,ForeignHalfAt (owners E[i]) (extractAt i τ))) : ℚ) ≤
       A156.Frozen.foreignHalf from H NPad rfl
 intro N hN
 have hunion : (multiTapeMean β y E hpos N).run
     (fun τ => Tail.ind (∃ i : Fin E.length,ForeignHalfAt (owners E[i]) (extractAt i τ))) ≤
     sumFinQ E.length (fun i =>
       (multiTapeMean β y E hpos N).run
         (fun τ => Tail.ind (ForeignHalfAt (owners E[i]) (extractAt i τ)))):=by
   rw [← mean_sumFinQ (multiTapeMean β y E hpos N)]
   exact (multiTapeMean β y E hpos N).mono fun τ => ind_exists_le_sumFinQ _
 suffices hr : (((sumFinQ E.length (fun i =>
     (multiTapeMean β y E hpos N).run
       (fun τ => Tail.ind (ForeignHalfAt (owners E[i]) (extractAt i τ))))) : ℚ) : ℝ) ≤
     (A156.Frozen.foreignHalf : ℝ) by
   exact_mod_cast (show (((multiTapeMean β y E hpos N).run _ : ℚ) : ℝ) ≤ _ from
     (by exact_mod_cast hunion : _ ≤ _).trans hr)
 rw [sumFinQ_eq_finset,Rat.cast_sum]
 have hterm : ∀ i : Fin E.length,
     (((multiTapeMean β y E hpos N).run
       (fun τ => Tail.ind (ForeignHalfAt (owners E[i]) (extractAt i τ))) : ℚ) : ℝ) ≤
       (classScaledSum (classOfPos E[i]) : ℝ) / ((2 ^ 120 * BScale : Nat) : ℝ):=by
   intro i
   rw [multiTapeMean_single_eq_multiExpQ β y E hpos N i (fun L=>Tail.ind (ForeignHalfAt (owners E[i]) L)),
     multiExpQ_single_div_eq_binomPMF E hpos N i (fun q=>(listMean (law β y E[i]) q).run (fun L=>Tail.ind (ForeignHalfAt (owners E[i]) L))),
     c4_sumRange_eq_finset,Rat.cast_sum]
   have hrew : ∀ q ∈ Finset.range (N + 1),
       ((C4.binomPMF N (((Tail.stratum E[i]).slot : ℚ) / (Tail.retained E : ℚ)) q *
         (listMean (law β y E[i]) q).run (fun ms=>Tail.ind (ForeignHalfAt (owners E[i]) ms)) : ℚ) : ℝ) =
       A156.HalfLaw.binomPMF N ((slotVal (classOfPos E[i]) : ℝ) / (Tail.retained E : ℝ)) q *
         (((listMean (law β y E[i]) q).run (fun ms=>Tail.ind (ForeignHalfAt (owners E[i]) ms)) : ℚ) : ℝ):=by
     intro q _
     rw [Rat.cast_mul,c4_binomPMF_cast,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,
       slotVal_classOfPos E[i]]
   rw [Finset.sum_congr rfl hrew,hN]
   refine class_binom_expectation_le (classOfPos E[i]) hY1
     (fun q=>(((listMean (law β y E[i]) q).run (fun ms=>Tail.ind (ForeignHalfAt (owners E[i]) ms)) : ℚ) : ℝ))
     (fun q hq => ?_) (fun q h22 hq => ?_) (fun q => ?_)
   · have hle:=listMean_law_foreignHalfAt_le β y E[i] q
     dsimp only at hle
     rw [if_pos hq] at hle
     have hnn : (0 : ℝ) ≤ (((listMean (law β y E[i]) q).run (fun ms=>Tail.ind (ForeignHalfAt (owners E[i]) ms)) : ℚ) : ℝ):=by
       exact_mod_cast DetachedPrices.q_nonneg (listMean (law β y E[i]) q) (fun ms=>by unfold Tail.ind; split <;> decide)
     exact le_antisymm hle hnn
   · have hle:=listMean_law_foreignHalfAt_le β y E[i] q
     dsimp only at hle
     rw [if_neg (Nat.not_lt.mpr h22),if_pos hq] at hle
     exact hle
   · exact_mod_cast listMean_ind_le_one (law β y E[i]) q (ForeignHalfAt (owners E[i]))
 have hsum_le : ∑ i : Fin E.length,
     (((multiTapeMean β y E hpos N).run
       (fun τ => Tail.ind (ForeignHalfAt (owners E[i]) (extractAt i τ))) : ℚ) : ℝ) ≤
     ∑ i : Fin E.length,(classScaledSum (classOfPos E[i]) : ℝ) / ((2 ^ 120 * BScale : Nat) : ℝ) :=
   Finset.sum_le_sum fun i _=>hterm i
 refine hsum_le.trans ?_
 have hgroup : ∑ i : Fin E.length,
     (classScaledSum (classOfPos E[i]) : ℝ) / ((2 ^ 120 * BScale : Nat) : ℝ) =
     (((Finset.univ.filter (fun i : Fin E.length=>Tail.stratum E[i] = .u16)).card : ℝ) *
         (classScaledSum 0 : ℝ) +
      ((Finset.univ.filter (fun i : Fin E.length=>Tail.stratum E[i] = .u32)).card : ℝ) *
         (classScaledSum 1 : ℝ) +
      ((Finset.univ.filter (fun i : Fin E.length=>Tail.stratum E[i] = .u64)).card : ℝ) *
         (classScaledSum 2 : ℝ)) / ((2 ^ 120 * BScale : Nat) : ℝ):=by
   rw [← Finset.sum_div]
   congr 1
   have hpt_split : ∀ i : Fin E.length,
       (classScaledSum (classOfPos E[i]) : ℝ) =
         (if Tail.stratum E[i] = .u16 then (classScaledSum 0 : ℝ) else 0) +
         (if Tail.stratum E[i] = .u32 then (classScaledSum 1 : ℝ) else 0) +
         (if Tail.stratum E[i] = .u64 then (classScaledSum 2 : ℝ) else 0):=by
     intro i; unfold classOfPos classOfOwner
     cases Tail.stratum E[i] <;> simp
   rw [Finset.sum_congr rfl (fun i _=>hpt_split i),Finset.sum_add_distrib,Finset.sum_add_distrib,
     ← Finset.sum_filter,← Finset.sum_filter,← Finset.sum_filter,
     Finset.sum_const,Finset.sum_const,Finset.sum_const,
     nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul]
 rw [hgroup]
 have hc0 : (Finset.univ.filter (fun i : Fin E.length=>Tail.stratum E[i] = .u16)).card ≤ posCount 0:=by
   rw [count_fin_stratum_eq E .u16]; change _ ≤ C4.Owner.u16.fullPos; exact Tail.class_bound E nd .u16
 have hc1 : (Finset.univ.filter (fun i : Fin E.length=>Tail.stratum E[i] = .u32)).card ≤ posCount 1:=by
   rw [count_fin_stratum_eq E .u32]; change _ ≤ C4.Owner.u32.fullPos; exact Tail.class_bound E nd .u32
 have hc2 : (Finset.univ.filter (fun i : Fin E.length=>Tail.stratum E[i] = .u64)).card ≤ posCount 2:=by
   rw [count_fin_stratum_eq E .u64]; change _ ≤ C4.Owner.u64.fullPos; exact Tail.class_bound E nd .u64
 have hnum_le : ((Finset.univ.filter (fun i : Fin E.length=>Tail.stratum E[i] = .u16)).card : ℝ) * (classScaledSum 0 : ℝ) +
     ((Finset.univ.filter (fun i : Fin E.length=>Tail.stratum E[i] = .u32)).card : ℝ) * (classScaledSum 1 : ℝ) +
     ((Finset.univ.filter (fun i : Fin E.length=>Tail.stratum E[i] = .u64)).card : ℝ) * (classScaledSum 2 : ℝ) ≤
     (totalScaledHalf : ℝ):=by
   have hdef : totalScaledHalf=posCount 0 * classScaledSum 0 + posCount 1 * classScaledSum 1 +
       posCount 2 * classScaledSum 2:=by unfold totalScaledHalf; rfl
   rw [hdef,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
   exact add_le_add
     (add_le_add
       (mul_le_mul_of_nonneg_right (by exact_mod_cast hc0) (Nat.cast_nonneg _))
       (mul_le_mul_of_nonneg_right (by exact_mod_cast hc1) (Nat.cast_nonneg _)))
     (mul_le_mul_of_nonneg_right (by exact_mod_cast hc2) (Nat.cast_nonneg _))
 have hden_pos : (0 : ℝ) < ((2 ^ 120 * BScale : Nat) : ℝ):=by
   have h0 : 0 < 2 ^ 120 * BScale:=Nat.mul_pos (by positivity) (by decide)
   exact_mod_cast h0
 have hq_le : (totalScaledHalf : ℝ) / ((2 ^ 120 * BScale : Nat) : ℝ) ≤ (A156.Frozen.foreignHalf : ℝ):=by
   have hQ:=totalScaledHalf_le_foreignHalf
   have hQ' : (((totalScaledHalf : ℚ) / ((2 : ℚ) ^ 120 * (BScale : ℚ)) : ℚ) : ℝ) ≤ (A156.Frozen.foreignHalf : ℝ) := by
     exact_mod_cast hQ
   refine le_of_eq ?_ |>.trans hQ'
   rw [Rat.cast_div,Rat.cast_natCast,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_natCast,
     Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
 exact (div_le_div_of_nonneg_right hnum_le hden_pos.le).trans hq_le
private theorem sampleList_add_ev {D : Type} (dist : ProbComp D) :
    ∀ (n k : ℕ) (F : List D→ ℝ≥0∞),
      expectedValue (sampleList dist (n + k)) F =
        expectedValue (sampleList dist n) (fun a=>expectedValue (sampleList dist k) (fun b=>F (a ++ b)))
  | 0,k,F=>by simp [sampleList]
  | n + 1,k,F=>by
    rw [Nat.succ_add]
    simp only [sampleList,expectedValue_bind,expectedValue_pure]
    congr 1; funext x
    exact sampleList_add_ev dist n k (fun xs=>F (x :: xs))
private theorem sampleList_mono_le {D : Type} (dist : ProbComp D)
    {B : List D→ Prop} (hB : ∀ a b,(∀ x ∈ a,x ∈ b)→ B a→ B b)
    {n m : ℕ} (hnm : n ≤ m) :
    Pr[B | sampleList dist n] ≤ Pr[B | sampleList dist m]:=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hnm
  rw [probEvent_eq_ev_ind,probEvent_eq_ev_ind,sampleList_add_ev dist n k (fun xs=>rInd (B xs))]
  refine expectedValue_mono _ fun a => ?_
  rw [← ev_const (sampleList dist k) (rInd (B a))]
  refine expectedValue_mono _ fun b => ?_
  exact flag_le (hB a (a ++ b) fun x hx=>List.mem_append_left b hx)
theorem sampleList_foreignHalfGlobal_le (β : Books) (y : Target) (E : List Position)
   (nd : E.Nodup) (hY1 : B1.Y1 ≤ Tail.retained E) (hpos : 0 < Tail.retained E)
   {n : ℕ} (hn : n ≤ NPad) :
   Pr[ForeignHalfGlobal β E hpos | sampleList (DetachedPrices.game y E hpos).dist n] ≤
     ofQ A156.Frozen.foreignHalf:=by
 refine (sampleList_mono_le (DetachedPrices.game y E hpos).dist
   (fun _ _ hsub=>foreignHalfGlobal_mono hsub) hn).trans ?_
 suffices H : ∀ (N : Nat),N=NPad→
     Pr[ForeignHalfGlobal β E hpos | sampleList (DetachedPrices.game y E hpos).dist N] ≤
       ofQ A156.Frozen.foreignHalf from H NPad rfl
 intro N hN
 rw [probEvent_eq_ev_ind]
 have hrew : (fun xs=>rInd (ForeignHalfGlobal β E hpos xs)) =
     (fun xs=>ofQ (Tail.ind (ForeignHalfGlobal β E hpos xs))) :=
   funext fun xs=>(DetachedPrices.ofQ_ind _).symm
 rw [hrew]
 change expectedValue (sampleList (digits y E hpos) N)
     (fun xs=>ofQ (Tail.ind (ForeignHalfGlobal β E hpos xs))) ≤ _
 rw [DetachedPrices.sample_ev y E hpos N _ (fun xs=>by unfold Tail.ind; split <;> decide)]
 apply ofQ_mono
 have hpad : (answerPadMean y E (totalPass_pos hpos) N).run
     (fun L=>Tail.ind (ForeignHalfGlobal β E hpos L)) =
     (multiTapeMean β y E hpos N).run
       (fun τ => Tail.ind (∃ i : Fin E.length,ForeignHalfAt (owners E[i]) (extractAt i τ))):=by
   have h1:=answerPadMean_eq_multiTapeMean β y E nd hpos N
     (fun steps=>Tail.ind (∃ i : Fin E.length,ForeignHalfAt (owners E[i]) (extractAtList i steps)))
   refine h1.trans ?_
   exact (multiTapeMean β y E hpos N).cong fun τ => by
     congr 1; apply propext
     constructor <;> rintro ⟨i,hi⟩ <;> refine ⟨i,?_⟩
     · rwa [extractAtList_toList] at hi
     · rwa [extractAtList_toList]
 rw [hpad]
 have hmt:=multiTapeMean_foreignHalfGlobal_le β y E nd hY1 hpos
 rwa [← hN] at hmt
private theorem ev_le_support {α : Type} (mx : ProbComp α) {f g : α → ℝ≥0∞}
    (h : ∀ x ∈ support mx,f x ≤ g x) : expectedValue mx f ≤ expectedValue mx g:=by
  simp only [expectedValue_def]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases hx : x ∈ support mx
  · exact mul_le_mul' le_rfl (h x hx)
  · rw [probOutput_eq_zero mx x hx,zero_mul,zero_mul]
private theorem expectedValue_eq_of_evalSPMF' {α : Type} {mx my : ProbComp α}
    (h : 𝒮[mx] = 𝒮[my]) (f : α → ℝ≥0∞) :
    expectedValue mx f=expectedValue my f :=
  expectedValue_congr (fun x=>by rw [← probOutput_evalSPMF,h,probOutput_evalSPMF]) f
theorem detGame_signed_le_sampleList {G M D : Type} [DecidableEq G] [DecidableEq M]
    (P : Prm G D) (B : List D→ Prop) (hB : ∀ a b,(∀ x ∈ a,x ∈ b)→ B a→ B b)
    (A : Adv G M D) (Q L K : ℕ) :
    Pr[fun c=>B c.sd | detGame P A Q L] ≤
      Pr[B | sampleList P.dist (L + K)] + Pr[fun c=>K < c.early.length | detGame P A Q L]:=by
  have hJ:=detGame_eq_blind P A Q L K
  have hPr : ∀ q : Core G M D→ Prop,Pr[q | detGame P A Q L] =
      expectedValue (sampleList P.dist L) fun b=>expectedValue (sampleList P.dist K) fun e =>
        expectedValue (run P A Q L (initSt b e)) fun s=>rInd (q s.core):=fun q=>by
    rw [probEvent_eq_ev_ind, expectedValue_eq_of_evalSPMF' hJ]
    simp only [expectedValue_bind,expectedValue_pure]
  rw [hPr,hPr,probEvent_eq_ev_ind,← ev_cat P L K,← expectedValue_add]
  refine ev_le_support _ fun b hb => ?_
  rw [← expectedValue_add]
  refine ev_le_support _ fun e he => ?_
  have hbl : b.length=L:=sampleList_length_of_mem _ _ b hb
  have hel : e.length=K:=sampleList_length_of_mem _ _ e he
  rw [← ev_const (run P A Q L (initSt b e)) (rInd (B (b ++ e))),← expectedValue_add]
  refine ev_le_support _ fun s hs => ?_
  by_cases h1 : B s.core.sd
  · by_cases hK : K < s.core.early.length
    · rw [ind_of hK]; exact (ind_le_one _).trans le_add_self
    · obtain ⟨_,hI⟩:=run_inv P b e A Q L (initSt b e) (inv_init b e L hbl.ge) s hs
      refine le_trans (le_of_eq ?_) le_self_add
      rw [ind_of h1,ind_of (hB _ _ (fun g hg => ?_) h1)]
      rcases hI.core.hsd g hg with hbp | ⟨k,x,m,hek,_⟩
      · refine List.mem_append_left _ ?_
        rw [← hI.hbase]; exact List.mem_append_left _ (List.mem_reverse.mpr hbp)
      · refine List.mem_append_right _ (List.mem_of_getElem? (hI.hval k x m g hek ?_))
        have hk : k < s.core.early.length:=(List.getElem?_eq_some_iff.1 hek).1
        rw [hel]; exact lt_of_lt_of_le hk (Nat.le_of_not_lt hK)
  · rw [ind_of_not h1]; exact bot_le
theorem detGame_foreignHalfGlobal_le (β : Books) (y : Target) (E : List Position)
   (nd : E.Nodup) (hY1 : B1.Y1 ≤ Tail.retained E) (hpos : 0 < Tail.retained E)
   (adv : Strategy) {Q : ℕ} (hQ : Q ≤ 2 ^ 127) :
   Pr[fun c=>ForeignHalfGlobal β E hpos c.sd |
       detGame (DetachedPrices.game y E hpos) adv Q (a156SignCap Q)] ≤
     ofQ A156.Frozen.foreignHalf + ofQ (1 / 2 ^ 367):=by
 have h1:=detGame_signed_le_sampleList (DetachedPrices.game y E hpos)
   (ForeignHalfGlobal β E hpos) (fun _ _=>foreignHalfGlobal_mono)
   adv Q (a156SignCap Q) (a156EarlyCap Q)
 refine h1.trans (add_le_add ?_ ?_)
 · exact sampleList_foreignHalfGlobal_le β y E nd hY1 hpos (a156PadLen_le_full Q)
 · rw [ofQ_pow_inv 367]
   exact a156_early_tail_le (DetachedPrices.game y E hpos) (fun _ _=>rfl)
     (fun m=>by
       change Pr[= m | ($ᵗ ZMod (2 ^ 97))]=((2 : ℝ≥0∞) ^ 97)⁻¹
       rw [probOutput_uniformSample,ZMod.card,Nat.cast_pow,Nat.cast_ofNat])
     adv hQ (a156SignCap Q)
private theorem etouch_sd_eq {G M D : Type} [DecidableEq G] [DecidableEq M]
    (P : Prm G D) (m : M) (r0t : M→ G) (V : G × M→ Option D) (c : Core G M D) :
    (etouch P m r0t V c).sd=c.sd:=by
  unfold etouch
  cases c.mst m <;> rfl
private theorem ehqFresh_sd_eq {G M D : Type} [DecidableEq G] [DecidableEq M]
    (V : G × M→ Option D) (r : G) (m : M) (c : Core G M D) :
    (ehqFresh V r m c).2.sd=c.sd:=by
  unfold ehqFresh
  cases c.cache (r,m) with
  | some _=>rfl
  | none=>cases V (r,m) <;> rfl
private theorem ehqLookup_sd_eq {G M D : Type} [DecidableEq G] [DecidableEq M]
    (V : G × M→ Option D) (r : G) (m : M) (c : Core G M D) :
    (ehqLookup V r m c).2.sd=c.sd:=by
  unfold ehqLookup
  cases c.mst m with
  | untouched=>exact ehqFresh_sd_eq V r m c
  | noHon=>exact ehqFresh_sd_eq V r m c
  | hidden x =>
    dsimp only
    split_ifs
    · cases V (x,m) <;> rfl
    · exact ehqFresh_sd_eq V r m c
  | earlyHit x g k =>
    dsimp only
    split_ifs
    · rfl
    · exact ehqFresh_sd_eq V r m c
  | signedFresh x g =>
    dsimp only
    split_ifs
    · rfl
    · exact ehqFresh_sd_eq V r m c
  | signedEarly x g k =>
    dsimp only
    split_ifs
    · rfl
    · exact ehqFresh_sd_eq V r m c
private theorem esignLookup_sd_length_le {G M D : Type} [DecidableEq G] [DecidableEq M]
    (V : G × M→ Option D) (m : M) (c : Core G M D) :
    (esignLookup V m c).2.sd.length ≤ c.sd.length + 1:=by
  unfold esignLookup
  cases c.mst m with
  | untouched=>exact Nat.le_succ _
  | noHon=>exact Nat.le_succ _
  | hidden x =>
    dsimp only
    cases V (x,m) with
    | none=>exact Nat.le_succ _
    | some _=>simp only [freshUpd,List.length_cons]; exact le_rfl
  | earlyHit x g k=>simp only [List.length_cons]; exact le_rfl
  | signedFresh x g=>exact Nat.le_succ _
  | signedEarly x g k=>exact Nat.le_succ _
theorem erun_sd_length_le {G M D : Type} [DecidableEq G] [DecidableEq M]
    (P : Prm G D) (r0t : M→ G) (V : G × M→ Option D) :
    ∀ (adv : Adv G M D) (rem srem : ℕ) (c : Core G M D),
      (erun P r0t V adv rem srem c).1.sd.length ≤ c.sd.length + srem
  | .done,_,_,_=>Nat.le_add_right _ _
  | .other k,0,_,_=>Nat.le_add_right _ _
  | .other k,_ + 1,srem,c=>erun_sd_length_le P r0t V k _ srem c
  | .hq r m k,0,_,_=>Nat.le_add_right _ _
  | .hq r m k,_ + 1,srem,c=>by
    dsimp only [erun]
    refine (erun_sd_length_le P r0t V _ _ srem _).trans ?_
    rw [ehqLookup_sd_eq,etouch_sd_eq]
  | .sign m k,0,_,_=>Nat.le_add_right _ _
  | .sign m k,_ + 1,0,_=>Nat.le_add_right _ _
  | .sign m k,_ + 1,srem + 1,c=>by
    dsimp only [erun]
    refine (erun_sd_length_le P r0t V _ _ srem _).trans ?_
    have h1:=esignLookup_sd_length_le V m (etouch P m r0t V c)
    rw [etouch_sd_eq] at h1
    omega
theorem erunPair_foreignHalfGlobal_false_of_lt_8755824 (β : Books) (seed : Key) (x : PairWorld)
  (y : Target) (E : List Position) (hpos : 0 < Tail.retained E)
  (A : Key→ SignAdv) {Q : ℕ} (hQ : Q < 8755824) :
  ¬ ForeignHalfGlobal β E hpos (erunPair seed x y E hpos A Q (a156SignCap Q)).1.sd:=by
 intro hf
 have hge:=foreignHalfGlobal_min_len hf
 have hle : (erunPair seed x y E hpos A Q (a156SignCap Q)).1.sd.length ≤ a156SignCap Q:=by
  have h0:=erun_sd_length_le (DetachedPrices.game y E hpos) (r0tOfRow x.2) (VOf y E x.1)
   (projAdv x.1 seed (rejOf x.1) A) Q (a156SignCap Q) emptyCore
  simpa [erunPair,emptyCore] using h0
 have hcap : a156SignCap Q ≤ 21:=by
  unfold a156SignCap A156_S A156_LIFETIME
  omega
 omega
theorem eager_foreignHalfGlobal_eq (β : Books) (y : Target) (E : List Position)
   (hpos : 0 < Tail.retained E) (adv : Strategy) (Q L : ℕ) :
   expectedValue (prfTab >>= fun pm=>passTab y E hpos >>= fun V =>
       pure (erun (DetachedPrices.game y E hpos) (r0tOfPm pm) V adv Q L emptyCore))
     (fun res=>rInd (ForeignHalfGlobal β E hpos res.1.sd)) =
     Pr[fun c=>ForeignHalfGlobal β E hpos c.sd | detGame (DetachedPrices.game y E hpos) adv Q L]:=by
 let OUT : Core (ZMod (2 ^ 97)) Msg Answer × ℕ → Bool :=
   fun p=>decide (ForeignHalfGlobal β E hpos p.1.sd)
 have hOUT : ∀ c b n,OUT ({ c with otherBad:=b },n)=OUT (c,n):=fun _ _ _=>rfl
 have hlaw:=eager_detGameO_eq y E hpos adv Q L OUT hOUT
 let f : Bool→ ℝ≥0∞ := fun b=>if b then 1 else 0
 have hfeq : ∀ p : Core (ZMod (2 ^ 97)) Msg Answer × ℕ,
     f (OUT p)=rInd (ForeignHalfGlobal β E hpos p.1.sd):=fun p=>by
   dsimp only [f,OUT]
   by_cases h : ForeignHalfGlobal β E hpos p.1.sd
   · rw [decide_eq_true h,if_pos rfl,ind_of h]
   · rw [decide_eq_false h,if_neg Bool.false_ne_true,ind_of_not h]
 have hEV : expectedValue (detGameO (DetachedPrices.game y E hpos) adv Q L >>= fun p=>pure (OUT p)) f =
     expectedValue (prfTab >>= fun pm=>passTab y E hpos >>= fun V =>
       pure (OUT (erun (DetachedPrices.game y E hpos) (r0tOfPm pm) V adv Q L emptyCore))) f :=
   expectedValue_congr (fun x=>by rw [← probOutput_evalSPMF,hlaw,probOutput_evalSPMF]) f
 simp only [expectedValue_bind,expectedValue_pure] at hEV
 simp_rw [hfeq] at hEV
 rw [show expectedValue (prfTab >>= fun pm=>passTab y E hpos >>= fun V =>
       pure (erun (DetachedPrices.game y E hpos) (r0tOfPm pm) V adv Q L emptyCore))
     (fun res=>rInd (ForeignHalfGlobal β E hpos res.1.sd)) =
     expectedValue (detGameO (DetachedPrices.game y E hpos) adv Q L)
       (fun p=>rInd (ForeignHalfGlobal β E hpos p.1.sd)) from by
   simp only [expectedValue_bind,expectedValue_pure]
   exact hEV.symm]
 rw [detGame_eq_detGameO,probEvent_eq_ev_ind,expectedValue_bind]
 simp only [expectedValue_pure]
theorem eagerPair_foreignHalfGlobal_eq_avg_rej (β : Books) (seed : Key) (z bg : W)
  (A : Key→ SignAdv) (Q L : ℕ)
  (hpos : 0 < Tail.retained (sheetMaskList seed bg)) :
  let y:=sheetTarget seed bg
  let E:=sheetMaskList seed bg
  expectedValue (eagerPair z bg) (fun x =>
    rInd (ForeignHalfGlobal β E hpos (erunPair seed x y E hpos A Q L).1.sd)) =
   expectedValue (rejTab y E) (fun rej =>
    Pr[fun c=>ForeignHalfGlobal β E hpos c.sd |
      detGame (DetachedPrices.game y E hpos) (projAdv bg seed rej A) Q L]):=by
 intro y E
 have hnd : E.Nodup:=sheetMaskList_nodup seed bg
 unfold eagerPair
 have hlaw : 𝒮[hashTab >>= fun hm=>prfTab >>= fun pm=>pure (mergeWorld bg hm,prfRowOf z pm)] =
   𝒮[rejTab y E >>= fun rej=>prfTab >>= fun pm=>passTab y E hpos >>= fun V =>
     pure (mergeWorld bg (mergePassRej V rej),prfRowOf z pm)]:=by
  rw [R97ProbBase.evalSPMF_bind_left (hashTab_split y E hnd hpos)]
  simp only [bind_assoc,pure_bind]
  apply evalSPMF_bind_congr' _; intro rej
  rw [evalSPMF_bind_bind_swap]
 rw [expectedValue_eq_of_evalSPMF' hlaw, expectedValue_bind]
 refine expectedValue_congr_of_support ?_
 intro rej hrej
 rw [← eager_foreignHalfGlobal_eq β y E hpos (projAdv bg seed rej A) Q L]
 rw [expectedValue_bind,expectedValue_bind]
 refine expectedValue_congr_of_support ?_
 intro pm _
 rw [expectedValue_bind,expectedValue_bind]
 refine expectedValue_congr_of_support ?_
 intro V hV
 rw [expectedValue_pure,expectedValue_pure]
 have hres_eq : erunPair seed (mergeWorld bg (mergePassRej V rej),prfRowOf z pm) y E hpos A Q L =
   erun (DetachedPrices.game y E hpos) (r0tOfPm pm) V (projAdv bg seed rej A) Q L emptyCore:=by
  unfold erunPair projAdv
  dsimp only
  have hr0 : r0tOfRow (prfRowOf z pm)=r0tOfPm pm:=by
   funext m; unfold r0tOfRow r0tOfPm; rw [prfRowOf_secret0]
  have hVeq : VOf y E (mergeWorld bg (mergePassRej V rej))=V :=
   VOf_mergeWorld_mergePassRej y E hnd hpos bg hrej hV
  have hpk : bgPk (mergeWorld bg (mergePassRej V rej)) seed=bgPk bg seed:=by
   rw [bgPk_eq,bgPk_eq]
   exact drop_result_bg (reads_bg_generate _) (mergeWorld_sameBg bg _)
  rw [hr0,hVeq,hpk]
  exact erun_projInteract_congr (DetachedPrices.game y E hpos) seed (r0tOfPm pm) V
   (bg₁ := mergeWorld bg (mergePassRej V rej)) (bg₂ := bg) (mergeWorld_same bg _)
   (rej₁ := rejOf (mergeWorld bg (mergePassRej V rej))) (rej₂ := rej)
   (fun r m hVn=>by
    unfold rejOf
    rw [mergeWorld_hashMsg]
    unfold mergePassRej
    rw [hVn,Option.getD_none])
   (A (bgPk bg seed)) Q L emptyCore (tinv_empty _ _ _)
 rw [hres_eq]
theorem eagerPair_foreignHalfGlobal_le (β : Books) (seed : Key) (z bg : W)
   (A : Key→ SignAdv) {Q : ℕ} (hQ : Q ≤ 2 ^ 127)
   (hY1 : B1.Y1 ≤ Tail.retained (sheetMaskList seed bg)) :
   let hpos : 0 < Tail.retained (sheetMaskList seed bg) :=
     Nat.lt_of_lt_of_le (by unfold B1.Y1; decide) hY1
   expectedValue (eagerPair z bg) (fun x =>
       rInd (ForeignHalfGlobal β (sheetMaskList seed bg) hpos
         (erunPair seed x (sheetTarget seed bg) (sheetMaskList seed bg) hpos A Q (a156SignCap Q)).1.sd)) ≤
     if 8755824 ≤ Q then ofQ A156.Frozen.foreignHalf + ofQ (1 / 2 ^ 367) else 0:=by
 intro hpos
 by_cases hbig : 8755824 ≤ Q
 · rw [if_pos hbig,eagerPair_foreignHalfGlobal_eq_avg_rej β seed z bg A Q (a156SignCap Q) hpos]
   refine (expectedValue_mono _ (fun rej =>
     detGame_foreignHalfGlobal_le β (sheetTarget seed bg) (sheetMaskList seed bg)
       (sheetMaskList_nodup seed bg) hY1 hpos (projAdv bg seed rej A) hQ)).trans ?_
   rw [ev_const]
 · rw [if_neg hbig]
   have h0 : ∀ x,rInd (ForeignHalfGlobal β (sheetMaskList seed bg) hpos
       (erunPair seed x (sheetTarget seed bg) (sheetMaskList seed bg) hpos A Q (a156SignCap Q)).1.sd)=0 :=
     fun x=>ind_of_not (erunPair_foreignHalfGlobal_false_of_lt_8755824 β seed x
       (sheetTarget seed bg) (sheetMaskList seed bg) hpos A (Nat.lt_of_not_ge hbig))
   simp_rw [h0,ev_const]
   exact le_rfl
def halfEvent (β : Books) (A : Key→ SignAdv) (Q : ℕ) (sx : Trial) : Prop :=
 HasSheet (sheetBg0 sx.1 sx.2.1) ∧
 ∃ hp : 0 < Tail.retained (sheetMaskList sx.1 sx.2.1),
  ForeignHalfGlobal β (sheetMaskList sx.1 sx.2.1) hp
   (erunPair sx.1 sx.2 (sheetTarget sx.1 sx.2.1) (sheetMaskList sx.1 sx.2.1) hp A Q (a156SignCap Q)).1.sd
theorem halfEvent_imp_ge_8755824 {β : Books} {A : Key→ SignAdv} {Q : ℕ} {sx : Trial}
    (h : halfEvent β A Q sx) : 8755824 ≤ Q:=by
  by_contra hlt
  obtain ⟨_,hp,hfg⟩:=h
  exact erunPair_foreignHalfGlobal_false_of_lt_8755824 β sx.1 sx.2
    (sheetTarget sx.1 sx.2.1) (sheetMaskList sx.1 sx.2.1) hp A (Nat.lt_of_not_ge hlt) hfg
def halfExcess (β : Books) (A : Key→ SignAdv) (Q : ℕ) (sx : Trial) : ℝ≥0∞ :=
 if worksAt sx.1 sx.2 then (Q : ℝ≥0∞) * (a156Strike / 2) * rInd (halfEvent β A Q sx) else 0
def halfRateWithWeak : ℚ :=
 halfRate + A156.Frozen.strike / (2 : ℚ) ^ 24
def PositiveSheet (b : Base) : Prop :=
 HasSheet (sheetBg0 b.1 b.2)∧0 < Tail.retained (sheetMaskList b.1 b.2)
def sheetHalf (Q : ℕ) (b : Base) : ℝ≥0∞ :=
 if PositiveSheet b then (if canHalf Q then charge Q halfRateWithWeak else 0) else 0
theorem halfRateWithWeak_nonneg : 0 ≤ halfRateWithWeak:=by
 unfold halfRateWithWeak
 have h1:=rate_facts.1
 have h2:=parts_positive.1
 positivity
theorem paid_after_switch_sheetHalf {Q : ℕ} (h : canHalf Q) :
    a156Strike * 3374 + charge Q halfRateWithWeak ≤ charge Q Frozen.hit:=by
  obtain ⟨hh,hr,e⟩:=rate_facts
  have hpos_s : (0 : ℚ) ≤ A156.Frozen.strike:=parts_positive.1.le
  have hrem_nn : (0 : ℚ) ≤ rootRate - A156.Frozen.strike / (2 : ℚ) ^ 24:=by
    have hlat:=paid_after_switch_with_weak
    unfold rootRate
    have h1 : (1903440 : ℚ) * (A156.Frozen.strike / (2 : ℚ) ^ 24) ≤
        (1903440 : ℚ) * (A156.Frozen.strike * A156.Frozen.foreignRoot):=by
      have h0 : (0 : ℚ) ≤ (3374 : ℚ) * A156.Frozen.strike:=by positivity
      linarith
    have h2 : A156.Frozen.strike / (2 : ℚ) ^ 24 ≤ A156.Frozen.strike * A156.Frozen.foreignRoot :=
      le_of_mul_le_mul_left h1 (by norm_num)
    linarith
  have hcost : (3374 : ℚ) * A156.Frozen.strike ≤
      (1903440 : ℚ) * (rootRate - A156.Frozen.strike / (2 : ℚ) ^ 24):=by
    have hlat:=paid_after_switch_with_weak
    unfold rootRate; linarith
  have hunits:=fee_units Q 3374 1903440 (rootRate - A156.Frozen.strike / (2 : ℚ) ^ 24) hrem_nn h hcost
  simp only [Nat.cast_ofNat] at hunits
  have hsplit : A156.Frozen.hit=halfRateWithWeak + (rootRate - A156.Frozen.strike / (2 : ℚ) ^ 24):=by
    unfold halfRateWithWeak; rw [e]; ring
  rw [hsplit,charge_add Q halfRateWithWeak_nonneg hrem_nn,add_comm]
  exact add_le_add_right hunits _
theorem working_adaptive_sheetHalf (Q : ℕ) (lo : 381615 ≤ Q) (sx : Trial) :
   ifWorking (reserveVerify Q) sx + sheetHalf Q (sx.1,sx.2.1) ≤ surcharge Q (sx.1,sx.2.1):=by
 by_cases hp : PositiveSheet (sx.1,sx.2.1)
 · obtain ⟨hs,hpos⟩:=hp
   simp only [surcharge,hs,hpos,if_true]
   by_cases hw : worksAt sx.1 sx.2
   · simp only [ifWorking,hw,if_true,sheetHalf,PositiveSheet,hs,hpos,and_self,reserveVerify]
     by_cases k : canHalf Q
     · simpa only [if_pos k] using paid_after_switch_sheetHalf (Q:=Q) k
     · simpa only [if_neg k,add_zero] using fee_small lo
   · simp only [ifWorking,hw,if_false,zero_add,sheetHalf,PositiveSheet,hs,hpos,and_self,if_true]
     by_cases k : canHalf Q
     · rw [if_pos k]
       exact le_add_self.trans (paid_after_switch_sheetHalf (Q:=Q) k)
     · rw [if_neg k]; exact zero_le
 · have hnw : ¬ worksAt sx.1 sx.2:=fun hw=>hp (worksAt_imp_hasSheet_and_pos sx.1 sx.2 hw)
   simp only [ifWorking,hnw,if_false,sheetHalf,hp,zero_add]
   exact zero_le
theorem adaptive_surcharge_sheetHalf (z : W) (A : Key→ SignAdv) (Q : ℕ) (lo : 381615 ≤ Q) :
  expectedValue (trial z A Q) (ifWorking (reserveVerify Q)) +
   expectedValue (context z Q A) (sheetHalf Q) ≤
   expectedValue (context z Q A) (surcharge Q):=by
 rw [← trial_context z A Q (sheetHalf Q),← expectedValue_add,← trial_context]
 exact expectedValue_mono _ (working_adaptive_sheetHalf Q lo)
private theorem mass_or_le {α : Type} (xs : List α) (P Q : α → Prop) :
    mass xs (fun x=>P x∨Q x) ≤ mass xs P + mass xs Q:=by
  unfold mass
  induction xs with
  | nil=>simp
  | cons a rest ih =>
    simp only [List.countP_cons]
    dsimp only at ih ⊢
    by_cases hp : P a <;> by_cases hq : Q a <;> split_ifs at * <;> simp_all <;> omega
private theorem mass_add_compl {α : Type} (xs : List α) (P : α → Prop) :
    mass xs P + mass xs (fun x => ¬ P x)=xs.length:=by
  unfold mass
  induction xs with
  | nil=>simp
  | cons a rest ih =>
    simp only [List.countP_cons,List.length_cons]
    dsimp only at ih ⊢
    by_cases hp : P a <;> split_ifs at * <;> simp_all <;> omega
private theorem mass_mono_pred {α : Type} (xs : List α) {P Q : α → Prop} (h : ∀ x,P x→ Q x) :
    mass xs P ≤ mass xs Q:=by
  unfold mass
  induction xs with
  | nil=>simp
  | cons a rest ih =>
    simp only [List.countP_cons]
    by_cases hp : P a
    · have hq:=h a hp
      split_ifs at * <;> simp_all
    · by_cases hq : Q a <;> (split_ifs at * <;> simp_all)
      omega
theorem context_positiveSheet_ge_half (z : W) (Q : ℕ) (A : Key→ SignAdv) :
   ofQ (1 / 2) ≤ Pr[PositiveSheet | context z Q A]:=by
 unfold context
 rw [probEvent_bind_eq_ev']
 rw [← ev_const ($ᵗ Key) (ofQ (1 / 2))]
 refine expectedValue_mono ($ᵗ Key) fun seed => ?_
 rw [probEvent_eq_ev_ind,expectedValue_bind]
 simp only [expectedValue_pure]
 rw [← probEvent_eq_ev_ind,draw_prob]
 set X:=loggedWorlds seed z A Q
 have hXpos : 0 < X.length:=loggedWorlds_nonempty seed z A Q
 have htop:=stoppedWorlds_topError_bound seed z (embedGameAdv A) Q
 have hbad:=(stoppedWorlds_tier_badMasks seed z (embedGameAdv A) Q).1
 have hsub : ∀ g,¬ PositiveSheet (seed,g)→ ¬ HasSheet (sheetBg0 seed g)∨BadMaskY seed B1.Y1 g:=by
   intro g hn
   by_cases hs : HasSheet (sheetBg0 seed g)
   · refine .inr ⟨hs,?_⟩
     have h0 : ¬ 0 < Tail.retained (sheetMaskList seed g):=fun hpos=>hn ⟨hs,hpos⟩
     have hY1pos : 0 < B1.Y1:=by unfold B1.Y1; decide
     omega
   · exact .inl hs
 have hnot_le : mass X (fun g => ¬ PositiveSheet (seed,g)) ≤
     mass X (fun g => ¬ HasSheet (sheetBg0 seed g)) + mass X (BadMaskY seed B1.Y1) :=
   (mass_mono_pred X hsub).trans (mass_or_le X _ _)
 have h4top : 4 * mass X (fun g => ¬ HasSheet (sheetBg0 seed g)) ≤ X.length :=
   (Nat.mul_le_mul_right _ (by decide : 4 ≤ 2 ^ 133)).trans htop
 have h4bad : 4 * mass X (BadMaskY seed B1.Y1) ≤ X.length :=
   (Nat.mul_le_mul_right _ (by decide : 4 ≤ 2 ^ 25)).trans hbad
 have h2not : 2 * mass X (fun g => ¬ PositiveSheet (seed,g)) ≤ X.length:=by omega
 have hcompl:=mass_add_compl X (fun g=>PositiveSheet (seed,g))
 have h2pos : X.length ≤ 2 * mass X (fun g=>PositiveSheet (seed,g)):=by omega
 rw [show (1 / 2 : ℚ) = 1 / 2 ^ 1 by norm_num, ofQ_pow_inv 1, pow_one,
   ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hXpos.ne')) (Or.inl (by finiteness)),
   ENNReal.inv_mul_le_iff (by norm_num) (by norm_num)]
 exact_mod_cast h2pos
theorem context_badMaskY1_le (z : W) (Q : ℕ) (A : Key→ SignAdv) :
   Pr[fun b : Base=>BadMaskY b.1 B1.Y1 b.2 | context z Q A] ≤ ofQ (1 / 2 ^ 25):=by
 have h := log_tail z Q A B1.Y1 25 (by decide +kernel)
   (fun seed=>(stoppedWorlds_tier_badMasks seed z (embedGameAdv A) Q).1)
 have heq : (fun b : Base=>room b < B1.Y1)=(fun b : Base=>BadMaskY b.1 B1.Y1 b.2) :=
   funext fun b=>propext (room_iff b.1 b.2 (by decide +kernel))
 rwa [heq] at h
private theorem charge_halfRate_eq (Q : ℕ) :
  (Q : ℝ≥0∞) * (a156Strike / 2) * ofQ A156.Frozen.foreignHalf=charge Q halfRate:=by
 have hs0 : (0 : ℚ) ≤ A156.Frozen.strike:=parts_positive.1.le
 have hf0 : (0 : ℚ) ≤ A156.Frozen.foreignHalf:=parts_positive.2.1.le
 have h2_eq : (2 : ℝ≥0∞)=ofQ 2:=by unfold ofQ; simp
 have hdiv : a156Strike / 2=ofQ (A156.Frozen.strike / (2 : ℚ) ^ 127 / 2):=by
  rw [a156Strike,strike_q,h2_eq]
  unfold ofQ
  rw [Rat.cast_ofNat,← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1
  simp only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat]
 rw [hdiv,← ofQ_nat Q,← ofQ_mul (by positivity),← ofQ_mul (by positivity),charge_of_q]
 congr 1; unfold halfRate; ring
private theorem charge_weak_eq (Q : ℕ) :
  (Q : ℝ≥0∞) * (a156Strike / 2) * ofQ (1 / 2 ^ 25)=charge Q (A156.Frozen.strike / (2 : ℚ) ^ 26):=by
 have hs0 : (0 : ℚ) ≤ A156.Frozen.strike:=parts_positive.1.le
 have h2_eq : (2 : ℝ≥0∞)=ofQ 2:=by unfold ofQ; simp
 have hdiv : a156Strike / 2=ofQ (A156.Frozen.strike / (2 : ℚ) ^ 127 / 2):=by
  rw [a156Strike,strike_q,h2_eq]
  unfold ofQ
  rw [Rat.cast_ofNat,← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1
  simp only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat]
 rw [hdiv,← ofQ_nat Q,← ofQ_mul (by positivity),← ofQ_mul (by positivity),charge_of_q]
 congr 1; ring
private theorem half_excess_mul_le_one {Q : ℕ} (hQ : Q ≤ 2 ^ 127) :
    (Q : ℝ≥0∞) * (a156Strike / 2) ≤ 1:=by
  have hhalf : a156Strike / 2 ≤ a156Strike :=
    ENNReal.div_le_of_le_mul (by nth_rw 1 [← mul_one a156Strike]; exact mul_le_mul' le_rfl (by norm_num))
  calc (Q : ℝ≥0∞) * (a156Strike / 2) ≤ (Q : ℝ≥0∞) * a156Strike := mul_le_mul' le_rfl hhalf
    _=a156Strike * (Q : ℝ≥0∞):=mul_comm _ _
    _ ≤ 1:=a156Strike_mul_Q_le_one hQ
private theorem trial_halfExcess_eq_nested (β : Books) (z : W) (A : Key→ SignAdv) (Q : ℕ) :
  expectedValue (trial z A Q) (halfExcess β A Q) =
   expectedValue (context z Q A) (fun b =>
    expectedValue (eagerPair z b.2) (fun x=>halfExcess β A Q (b.1,x))):=by
 unfold trial context
 rw [expectedValue_bind,expectedValue_bind]
 congr 1; funext seed
 simp only [expectedValue_bind,expectedValue_pure]
 have h := expectedValue_eq_of_evalSPMF' (draw_publicWorlds_eq_nested_eagerPair seed z A Q).symm
  (fun x=>halfExcess β A Q (seed,x))
 rw [h,expectedValue_bind]
private theorem eagerPair_halfExcess_le_sheet_split (β : Books) (seed : Key) (z bg : W)
   (A : Key→ SignAdv) {Q : ℕ} (hQ : Q ≤ 2 ^ 127) (hbig : 8755824 ≤ Q) :
   expectedValue (eagerPair z bg) (fun x=>halfExcess β A Q (seed,x)) ≤
     (if PositiveSheet (seed,bg) then charge Q halfRate else 0) +
     (Q : ℝ≥0∞) * (a156Strike / 2) * rInd (BadMaskY seed B1.Y1 bg) +
     ofQ (1 / 2 ^ 367):=by
 by_cases hp : PositiveSheet (seed,bg)
 · obtain ⟨hs,hpos⟩:=hp
   rw [if_pos ⟨hs,hpos⟩]
   by_cases hY1 : B1.Y1 ≤ Tail.retained (sheetMaskList seed bg)
   · have hpt : ∀ hm pm,
         halfExcess β A Q (seed,(mergeWorld bg hm,prfRowOf z pm)) ≤
           (Q : ℝ≥0∞) * (a156Strike / 2) *
             rInd (ForeignHalfGlobal β (sheetMaskList seed bg) hpos
               (erunPair seed (mergeWorld bg hm,prfRowOf z pm)
                 (sheetTarget seed bg) (sheetMaskList seed bg) hpos A Q (a156SignCap Q)).1.sd):=by
       intro hm pm
       unfold halfExcess
       by_cases hw : worksAt seed (mergeWorld bg hm,prfRowOf z pm)
       · rw [if_pos hw]
         refine mul_le_mul' le_rfl (flag_le fun hh => ?_)
         obtain ⟨_,hpos',hfg⟩:=hh
         have hbg_eq:=sheetBg0_mergeWorld seed bg hm
         have htar:=sheetTarget_eq_of_sheetBg0 hbg_eq
         have hmask:=sheetMaskList_eq_of_sheetBg0 hbg_eq
         dsimp only at hpos' hfg
         generalize sheetTarget seed (mergeWorld bg hm)=y1 at htar hfg
         generalize sheetMaskList seed (mergeWorld bg hm) = E1 at hmask hpos' hfg
         subst htar; subst hmask
         exact hfg
       · rw [if_neg hw]; exact zero_le
     have hev_le : expectedValue (eagerPair z bg) (fun x=>halfExcess β A Q (seed,x)) ≤
         (Q : ℝ≥0∞) * (a156Strike / 2) *
           expectedValue (eagerPair z bg) (fun x =>
             rInd (ForeignHalfGlobal β (sheetMaskList seed bg) hpos
               (erunPair seed x (sheetTarget seed bg) (sheetMaskList seed bg) hpos A Q (a156SignCap Q)).1.sd)):=by
       rw [← ev_const_mul]
       unfold eagerPair
       simp only [expectedValue_bind,expectedValue_pure]
       exact expectedValue_mono _ fun hm=>expectedValue_mono _ fun pm=>hpt hm pm
     have hprob:=eagerPair_foreignHalfGlobal_le β seed z bg A hQ hY1
     dsimp only at hprob
     rw [if_pos hbig] at hprob
     calc expectedValue (eagerPair z bg) (fun x => halfExcess β A Q (seed, x))
         ≤ (Q : ℝ≥0∞) * (a156Strike / 2) * (ofQ A156.Frozen.foreignHalf + ofQ (1 / 2 ^ 367)) :=
           hev_le.trans (mul_le_mul' le_rfl hprob)
       _=charge Q halfRate + (Q : ℝ≥0∞) * (a156Strike / 2) * ofQ (1 / 2 ^ 367):=by
           rw [mul_add,charge_halfRate_eq]
       _ ≤ charge Q halfRate + ofQ (1 / 2 ^ 367) :=
           add_le_add le_rfl (mul_le_of_le_one_left' (half_excess_mul_le_one hQ))
       _ ≤ charge Q halfRate + (Q : ℝ≥0∞) * (a156Strike / 2) * rInd (BadMaskY seed B1.Y1 bg) +
             ofQ (1 / 2 ^ 367):=add_le_add le_self_add le_rfl
   · have hbad : BadMaskY seed B1.Y1 bg:=⟨hs,Nat.lt_of_not_ge hY1⟩
     rw [ind_of hbad,mul_one]
     have hpt : ∀ x,halfExcess β A Q (seed,x) ≤ (Q : ℝ≥0∞) * (a156Strike / 2):=fun x=>by
       unfold halfExcess
       by_cases hw : worksAt seed x
       · rw [if_pos hw]; exact mul_le_of_le_one_right' (ind_le_one _)
       · rw [if_neg hw]; exact zero_le
     exact ((expectedValue_mono _ hpt).trans (ev_const _ _).le).trans
       (le_add_self.trans le_self_add)
 · have h0 : expectedValue (eagerPair z bg) (fun x=>halfExcess β A Q (seed,x))=0:=by
     unfold eagerPair
     simp only [expectedValue_bind,expectedValue_pure]
     have hpt : ∀ hm pm,halfExcess β A Q (seed,(mergeWorld bg hm,prfRowOf z pm))=0:=fun hm pm=>by
       have hnw : ¬ worksAt seed (mergeWorld bg hm,prfRowOf z pm):=by
         intro hw
         obtain ⟨hs',hpos'⟩:=worksAt_imp_hasSheet_and_pos _ _ hw
         dsimp only at hs' hpos'
         have hbg_eq:=sheetBg0_mergeWorld seed bg hm
         have hmask:=sheetMaskList_eq_of_sheetBg0 hbg_eq
         rw [hbg_eq] at hs'; rw [hmask] at hpos'
         exact hp ⟨hs',hpos'⟩
       unfold halfExcess; rw [if_neg hnw]
     simp_rw [hpt,ev_const]
   rw [h0]; exact zero_le
theorem trial_halfExcess_le_sheetHalf (β : Books) (z : W) (A : Key→ SignAdv)
   {Q : ℕ} (hQ : Q ≤ 2 ^ 127) :
   expectedValue (trial z A Q) (halfExcess β A Q) ≤
     expectedValue (context z Q A) (sheetHalf Q) +
       (if 8755824 ≤ Q then ofQ (1 / 2 ^ 367) else 0):=by
 by_cases hbig : 8755824 ≤ Q
 · rw [if_pos hbig,trial_halfExcess_eq_nested]
   have hcan : canHalf Q:=le_trans (by decide : 1903440 ≤ 8755824) hbig
   have h1:=expectedValue_mono (context z Q A)
     (fun b=>eagerPair_halfExcess_le_sheet_split β b.1 z b.2 A hQ hbig)
   rw [expectedValue_add,expectedValue_add,ev_const_mul,← probEvent_eq_ev_ind,ev_const] at h1
   refine h1.trans (add_le_add ?_ le_rfl)
   have hweak_le : (Q : ℝ≥0∞) * (a156Strike / 2) *
       Pr[fun b : Base=>BadMaskY b.1 B1.Y1 b.2 | context z Q A] ≤
       expectedValue (context z Q A)
         (fun b=>if PositiveSheet b then charge Q (A156.Frozen.strike / (2 : ℚ) ^ 24) else 0):=by
     have hbad:=context_badMaskY1_le z Q A
     have hpos_ge:=context_positiveSheet_ge_half z Q A
     have hhalf_eq : charge Q (A156.Frozen.strike / (2 : ℚ) ^ 26) ≤
         ofQ (1 / 2) * charge Q (A156.Frozen.strike / (2 : ℚ) ^ 24):=by
       have hs0 : (0 : ℚ) ≤ A156.Frozen.strike:=parts_positive.1.le
       rw [charge_of_q,charge_of_q,← ofQ_mul (by positivity)]
       apply ofQ_mono
       have hstep : (A156.Frozen.strike / (2 : ℚ) ^ 26) ≤ (1 / 2 : ℚ) * (A156.Frozen.strike / (2 : ℚ) ^ 24):=by
         have : (0 : ℚ) ≤ A156.Frozen.strike / (2 : ℚ) ^ 26:=by positivity
         linarith
       have hmul:=mul_le_mul_of_nonneg_left hstep (by positivity : (0 : ℚ) ≤ (Q : ℚ))
       have hdiv:=div_le_div_of_nonneg_right hmul (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ 127)
       linarith
     have hstep1 : (Q : ℝ≥0∞) * (a156Strike / 2) *
         Pr[fun b : Base=>BadMaskY b.1 B1.Y1 b.2 | context z Q A] ≤
         charge Q (A156.Frozen.strike / (2 : ℚ) ^ 26):=by
       rw [← charge_weak_eq]
       exact mul_le_mul' le_rfl hbad
     have hstep2 : ofQ (1 / 2) * charge Q (A156.Frozen.strike / (2 : ℚ) ^ 24) ≤
         Pr[PositiveSheet | context z Q A] * charge Q (A156.Frozen.strike / (2 : ℚ) ^ 24) :=
       mul_le_mul' hpos_ge le_rfl
     have hstep3 : Pr[PositiveSheet | context z Q A] * charge Q (A156.Frozen.strike / (2 : ℚ) ^ 24) =
         expectedValue (context z Q A)
           (fun b=>if PositiveSheet b then charge Q (A156.Frozen.strike / (2 : ℚ) ^ 24) else 0):=by
       rw [probEvent_eq_ev_ind,mul_comm,← ev_const_mul]
       congr 1; funext b
       by_cases hb : PositiveSheet b
       · rw [if_pos hb,ind_of hb,mul_one]
       · rw [if_neg hb,ind_of_not hb,mul_zero]
     exact (hstep1.trans hhalf_eq).trans (hstep2.trans (le_of_eq hstep3))
   refine (add_le_add le_rfl hweak_le).trans ?_
   rw [← expectedValue_add]
   refine expectedValue_mono (context z Q A) fun b => ?_
   unfold sheetHalf
   by_cases hb : PositiveSheet b
   · rw [if_pos hb,if_pos hb,if_pos hb,if_pos hcan]
     unfold halfRateWithWeak
     rw [charge_add Q rate_facts.1 (by have:=parts_positive.1; positivity)]
   · rw [if_neg hb,if_neg hb,if_neg hb,add_zero]
 · rw [if_neg hbig,add_zero]
   have h0 : ∀ sx,halfExcess β A Q sx=0:=fun sx=>by
     unfold halfExcess
     by_cases hw : worksAt sx.1 sx.2
     · rw [if_pos hw,ind_of_not (fun hh=>hbig (halfEvent_imp_ge_8755824 hh)),mul_zero]
     · rw [if_neg hw]
   rw [show halfExcess β A Q=fun _=>0 from funext h0,ev_const]
   exact zero_le
theorem trial_halfExcess_le_positiveSheet_halfRate_plus_weak (β : Books) (z : W) (A : Key→ SignAdv)
   {Q : ℕ} (hQ : Q ≤ 2 ^ 127) :
   expectedValue (trial z A Q) (halfExcess β A Q) ≤
     expectedValue (context z Q A) (fun b=>if PositiveSheet b then reserveHalf Q else 0) +
       (if 8755824 ≤ Q then charge Q (A156.Frozen.strike / (2 : ℚ) ^ 26) + ofQ (1 / 2 ^ 367) else 0):=by
 by_cases hbig : 8755824 ≤ Q
 · rw [if_pos hbig,trial_halfExcess_eq_nested]
   have hcan : canHalf Q:=le_trans (by decide : 1903440 ≤ 8755824) hbig
   have h1:=expectedValue_mono (context z Q A)
     (fun b=>eagerPair_halfExcess_le_sheet_split β b.1 z b.2 A hQ hbig)
   rw [expectedValue_add,expectedValue_add,ev_const_mul,← probEvent_eq_ev_ind,ev_const] at h1
   refine h1.trans ?_
   have hweak : (Q : ℝ≥0∞) * (a156Strike / 2) *
       Pr[fun b : Base=>BadMaskY b.1 B1.Y1 b.2 | context z Q A] ≤
       charge Q (A156.Frozen.strike / (2 : ℚ) ^ 26):=by
     rw [← charge_weak_eq]
     exact mul_le_mul' le_rfl (context_badMaskY1_le z Q A)
   have hres : (fun b=>if PositiveSheet b then charge Q halfRate else 0) =
       (fun b=>if PositiveSheet b then reserveHalf Q else 0):=by
     funext b; unfold reserveHalf; rw [if_pos hcan]
   rw [hres,add_assoc]
   exact add_le_add le_rfl (add_le_add hweak le_rfl)
 · rw [if_neg hbig,add_zero]
   have h0 : ∀ sx,halfExcess β A Q sx=0:=fun sx=>by
     unfold halfExcess
     by_cases hw : worksAt sx.1 sx.2
     · rw [if_pos hw,ind_of_not (fun hh=>hbig (halfEvent_imp_ge_8755824 hh)),mul_zero]
     · rw [if_neg hw]
   rw [show halfExcess β A Q=fun _=>0 from funext h0,ev_const]
   exact zero_le
end A156.HalfLaw
end
end

