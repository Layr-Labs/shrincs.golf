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
private theorem outs32_len : A156.HalfLaw.outs32.length = A156.HalfLaw.QMax + 1 := by decide
private theorem outs64_len : A156.HalfLaw.outs64.length = A156.HalfLaw.QMax + 1 := by decide
private theorem superOuts32_len : A156.HalfLaw.superOuts32.length = A156.HalfLaw.QMax + 1 := by decide
private theorem superOuts64_len : A156.HalfLaw.superOuts64.length = A156.HalfLaw.QMax + 1 := by decide
private theorem pmfWFor_len (k : Fin 3) : (A156.HalfLaw.pmfWFor k).length = A156.HalfLaw.QMax + 1 := by fin_cases k <;> decide
private theorem effOutsFor_len (k : Fin 3) : (A156.HalfLaw.effOutsFor k).length = A156.HalfLaw.QMax + 1 := by fin_cases k <;> decide
private theorem SScale_pos : 0 < A156.HalfLaw.SScale := Nat.two_pow_pos 80
private theorem LScale_pos : 0 < A156.HalfLaw.LScale := Nat.two_pow_pos 16
private theorem BScale_pos : 0 < A156.HalfLaw.BScale := Nat.two_pow_pos 90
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
 A156.HalfLaw.superOuts32 A156.HalfLaw.superOuts64 A156.HalfLaw.effClassScaledSum A156.HalfLaw.effTotalScaledHalf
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
 have hR : 0 < 9306 * (52 ^ 12 * count p):=by
   have hs:=(Tail.shape p).2
   unfold span at hs
   exact Nat.pos_of_mul_pos_left hs
 have hsp : span p=((64 * owners p) * 2 ^ 27) * (9306 * (52 ^ 12 * count p)):=by
   unfold span; rw [hw]
 have hM : 0 < 64 * owners p:=Nat.mul_pos (by decide) (owners_pos p)
 have hK : 0 < 2 ^ 27:=by decide
 have hunif_eq : ∀ {a b : Nat} (ha : 0 < a) (hb : 0 < b) (_ : a=b) (g : Nat→ ℚ),
     (Tail.uniform a ha).run (fun i=>g i.val)=(Tail.uniform b hb).run (fun i=>g i.val):=by
   rintro a _ ha hb rfl g; rfl
 have hcongr : (Tail.starts p).run (fun i=>f ((i.val % width p) / 2 ^ 27)) =
     (Tail.uniform (((64 * owners p) * 2 ^ 27) * (9306 * (52 ^ 12 * count p)))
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

-- =====================================================================
-- 2-Scalar (C_t, lambda_t) Supermartingale Bound for ForeignHalfAt
-- =====================================================================
private theorem sib_eq_mod (m : Mark) (d : Nat) :
    sib m d = (2 * m.site d + (1 - (m.path d).val)) % 2053 := rfl

private theorem leafRes_succ (start d L : Nat) (hd : d < 38) :
    leafRes start (d + 1) L = (2 * leafRes start d L + (L / 2 ^ (37 - d)) % 2) % 2053 := by
  unfold leafRes
  have hdiv : L / 2 ^ (38 - (d + 1)) = 2 * (L / 2 ^ (38 - d)) + (L / 2 ^ (37 - d)) % 2 := by
    have hpow : 2 ^ (38 - d) = 2 ^ (37 - d) * 2 := by
      rw [show 38 - d = (37 - d) + 1 by omega, Nat.pow_succ]
    rw [show 38 - (d + 1) = 37 - d by omega, hpow, ← Nat.div_div_eq_div_mul]
    have hdm := Nat.div_add_mod (L / 2 ^ (37 - d)) 2
    omega
  rw [hdiv, Nat.pow_succ, show 2 ^ d * 2 * start + (2 * (L / 2 ^ (38 - d)) + (L / 2 ^ (37 - d)) % 2) =
    2 * (2 ^ d * start + L / 2 ^ (38 - d)) + (L / 2 ^ (37 - d)) % 2 by ring]
  simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]

private theorem mod_2053_half_step {a b c bit : Nat} (ha : a < 2053) (hb : b < 2053)
    (hc : c < 2) (hbit : bit < 2) (hne : a ≠ b)
    (heq : (2 * a + c) % 2053 = (2 * b + bit) % 2053) :
    a = (b + 1026 + bit) % 2053 := by
  rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;>
    rcases (by omega : bit = 0 ∨ bit = 1) with rfl | rfl <;> omega

private theorem markHitsFrom_imp_site_hit (start : Nat) (m : Mark) (L : Nat)
    (h : markHitsFrom start m 0 L) :
    m.site 0 = leafRes start 0 L ∨
    ∃ d < 38, m.site d = (leafRes start d L + 1026 + (L / 2 ^ (37 - d)) % 2) % 2053 := by
  let P : Nat → Prop := fun k =>
    k ≤ 38 ∧ (m.site k = leafRes start k L ∨ (0 < k ∧ sib m (k - 1) = leafRes start k L))
  have hex : ∃ k, P k := by
    rcases h with ⟨d, _, hd, hsite⟩ | ⟨d, _, hd, hsib⟩
    · exact ⟨d, hd, .inl hsite⟩
    · exact ⟨d + 1, by omega, .inr ⟨by omega, by simpa using hsib⟩⟩
  let k := Nat.find hex
  have hk : P k := Nat.find_spec hex
  have hmin : ∀ j < k, ¬ P j := fun j hj => Nat.find_min hex hj
  cases hk0 : k with
  | zero =>
    rw [hk0] at hk
    rcases hk.2 with hs | ⟨hpos, _⟩
    · exact .inl hs
    · omega
  | succ d =>
    right
    refine ⟨d, by rw [hk0] at hk; omega, ?_⟩
    have hd_lt : d < 38 := by rw [hk0] at hk; omega
    have hne : m.site d ≠ leafRes start d L := by
      intro heq
      exact hmin d (by omega) ⟨by omega, .inl heq⟩
    have hlr := leafRes_succ start d L hd_lt
    have ha : m.site d < 2053 := m.bounded d
    have hb : leafRes start d L < 2053 := Nat.mod_lt _ (by decide)
    have hp : (m.path d).val < 2 := (m.path d).isLt
    have hbit : (L / 2 ^ (37 - d)) % 2 < 2 := Nat.mod_lt _ (by decide)
    rw [hk0] at hk
    rcases hk.2 with hs | ⟨_, hsib⟩
    · have hfol := m.follow d
      rw [hfol, hlr] at hs
      unfold Geometry.normalized at hs
      exact mod_2053_half_step ha hb hp hbit hne hs
    · simp only [Nat.add_sub_cancel] at hsib
      rw [sib_eq_mod, hlr] at hsib
      exact mod_2053_half_step ha hb (by omega) hbit hne hsib

private theorem walk_emit_eq (β : Books) (p : Position) (i : Fin (span p))
    (a : BitEnd) (u : Tail.Word) (d : Nat) (hd : d ≤ 38) :
    (emit β p i a u).site d =
      (((i.val % width p) * 2048 + a.val) / 2 ^ (38 - d)) % 2053 := by
  set dr : Draw := Tail.record ((heads p).read i) a u
  change Accepted.walk dr (6 + d) % 2053 = _
  have hhigh : Accepted.walk dr 44 / 2 ^ (38 - d) = Accepted.walk dr (6 + d) := by
    have h1 := walk_high dr 44 (6 + d) (by omega)
    simpa [show 44 - (6 + d) = 38 - d by omega] using h1
  have hcode : Accepted.walk dr 44 = ((heads p).read i).1.val * 2048 + a.val := final_code _ a u
  have hhead : ((heads p).read i).1.val = i.val % width p := by
    simp [heads, together, Sampling.base, splitPair]
  rw [← hhigh, hcode, hhead]

private theorem card_filter_mod_2053_le (N r : Nat) :
    ((Finset.univ : Finset (Fin N)).filter (fun x => x.val % 2053 = r)).card ≤ (N + 2052) / 2053 := by
  let S := (Finset.univ : Finset (Fin N)).filter (fun x => x.val % 2053 = r)
  have hinj : ∀ x ∈ S, ∀ y ∈ S, x.val / 2053 = y.val / 2053 → x = y := by
    intro x hx y hy hq
    rw [Finset.mem_filter] at hx hy
    apply Fin.ext
    have hx' := Nat.div_add_mod x.val 2053
    have hy' := Nat.div_add_mod y.val 2053
    omega
  have himg : S.image (fun x : Fin N => x.val / 2053) ⊆ Finset.range ((N + 2052) / 2053) := by
    intro q hq
    rw [Finset.mem_image] at hq
    obtain ⟨x, _, rfl⟩ := hq
    rw [Finset.mem_range]
    have hx := x.isLt
    have hdiv := Nat.div_add_mod (N + 2052) 2053
    have hmod := Nat.mod_lt (N + 2052) (by decide : 0 < 2053)
    have hxdiv := Nat.div_add_mod x.val 2053
    omega
  calc S.card = (S.image (fun x : Fin N => x.val / 2053)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range ((N + 2052) / 2053)).card := Finset.card_le_card himg
    _ = (N + 2052) / 2053 := Finset.card_range _

private theorem uniform_prod_eq_uniform {A B : Nat} (hA : 0 < A) (hB : 0 < B) (f : Nat → ℚ) :
    (Tail.uniform A hA).run (fun a => (Tail.uniform B hB).run (fun b => f (a.val * B + b.val))) =
      (Tail.uniform (A * B) (Nat.mul_pos hA hB)).run (fun x => f x.val) := by
  rw [uniform_run_eq_sum, uniform_run_eq_sum]
  simp_rw [uniform_run_eq_sum]
  rw [← Finset.mul_sum, ← mul_assoc, ← mul_inv, ← Nat.cast_mul]
  congr 1
  rw [← Fintype.sum_prod_type']
  let e : Fin A × Fin B ≃ Fin (A * B) :=
    { toFun := fun p => ⟨p.1.val * B + p.2.val, by
        have h1 : (p.1.val + 1) * B ≤ A * B := Nat.mul_le_mul_right B p.1.isLt
        rw [Nat.add_mul, Nat.one_mul] at h1; have := p.2.isLt; omega⟩
      invFun := fun x => (⟨x.val / B, (Nat.div_lt_iff_lt_mul hB).mpr x.isLt⟩,
        ⟨x.val % B, Nat.mod_lt _ hB⟩)
      left_inv := fun p => Prod.ext
        (Fin.ext (by dsimp only; rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt p.2.isLt, Nat.zero_add]))
        (Fin.ext (by dsimp only; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.2.isLt]))
      right_inv := fun x => Fin.ext (by dsimp only; rw [Nat.mul_comm (x.val / B) B, Nat.div_add_mod]) }
  exact Fintype.sum_equiv e (fun p => f (p.1.val * B + p.2.val)) (fun x => f x.val) (fun _ => rfl)

private theorem law_site_eq_prob_le (β : Books) (y : Target) (p : Position)
    {d : Nat} (hd : d ≤ 38) (r : Nat) :
    (law β y p).run (fun m => Tail.ind (m.site d = r)) ≤
      (((64 * owners p * 2 ^ d + 2052) / 2053 : Nat) : ℚ) / ((64 * owners p * 2 ^ d : Nat) : ℚ) := by
  have hM : 0 < 64 * owners p * 2 ^ d := Nat.mul_pos (Nat.mul_pos (by decide) (owners_pos p)) (by positivity)
  have hK : 0 < 2 ^ (38 - d) := by positivity
  have hW : 0 < width p := by
    unfold width; exact Nat.mul_pos (owners_pos p) (by decide)
  have hR : 0 < 9306 * (52 ^ 12 * count p) := by
    have hs := (Tail.shape p).2; unfold span at hs; exact Nat.pos_of_mul_pos_left hs
  have h2048 : 0 < 2048 := by decide
  rw [law, Tail.source_eq]
  change (starts p).run (fun i => tails.run (fun a => Tail.words.run (fun u =>
    Tail.ind ((emit (pinned β) p i a u).site d = r)))) ≤ _
  have hinner : ∀ i : Fin (span p),
      tails.run (fun a => Tail.words.run (fun u => Tail.ind ((emit (pinned β) p i a u).site d = r))) =
      tails.run (fun a => Tail.ind ((((i.val % width p) * 2048 + a.val) / 2 ^ (38 - d)) % 2053 = r)) := by
    intro i
    refine tails.cong fun a => ?_
    rw [Tail.words.cong (fun u => congrArg Tail.ind (by rw [walk_emit_eq (pinned β) p i a u d hd])),
      Tail.words.const]
  rw [(starts p).cong hinner]
  have hsp : span p = (width p * 1) * (9306 * (52 ^ 12 * count p)) := by
    unfold span; rw [Nat.mul_one]
  have hunif_eq : ∀ {a b : Nat} (ha : 0 < a) (hb : 0 < b) (_ : a = b) (g : Nat → ℚ),
      (Tail.uniform a ha).run (fun i => g i.val) = (Tail.uniform b hb).run (fun i => g i.val) := by
    rintro a _ ha hb rfl g; rfl
  have h1 : (starts p).run (fun i => tails.run (fun a =>
      Tail.ind ((((i.val % width p) * 2048 + a.val) / 2 ^ (38 - d)) % 2053 = r))) =
    (Tail.uniform (width p) hW).run (fun j => tails.run (fun a =>
      Tail.ind (((j.val * 2048 + a.val) / 2 ^ (38 - d)) % 2053 = r))) := by
    let g1 : Nat → ℚ := fun x => tails.run (fun a => Tail.ind (((x * 2048 + a.val) / 2 ^ (38 - d)) % 2053 = r))
    have hc := hunif_eq (Tail.shape p).2 (Nat.mul_pos (Nat.mul_pos hW Nat.one_pos) hR) hsp
      (fun x => g1 ((x % (width p * 1)) / 1))
    have hu := uniform_mod_div_eq hW Nat.one_pos hR g1
    change (Tail.uniform (span p) (Tail.shape p).2).run _ = _
    simpa only [g1, Nat.mul_one, Nat.div_one] using hc.trans hu
  rw [h1]
  have h2 := uniform_prod_eq_uniform hW h2048 (fun x => Tail.ind ((x / 2 ^ (38 - d)) % 2053 = r))
  change (Tail.uniform (width p) hW).run (fun j =>
    (Tail.uniform 2048 h2048).run (fun a => Tail.ind (((j.val * 2048 + a.val) / 2 ^ (38 - d)) % 2053 = r))) ≤ _
  rw [h2]
  have hw2048 : width p * 2048 = ((64 * owners p * 2 ^ d) * 2 ^ (38 - d)) * 1 := by
    unfold width
    have hpow : (2 ^ 33 : Nat) * 2048 = 64 * (2 ^ d * 2 ^ (38 - d)) := by
      rw [← Nat.pow_add, show d + (38 - d) = 38 by omega]; decide
    calc owners p * 2 ^ 33 * 2048 = (2 ^ 33 * 2048) * owners p := by ring
      _ = 64 * (2 ^ d * 2 ^ (38 - d)) * owners p := by rw [hpow]
      _ = ((64 * owners p * 2 ^ d) * 2 ^ (38 - d)) * 1 := by ring
  have h3 := hunif_eq (Nat.mul_pos hW h2048) (Nat.mul_pos (Nat.mul_pos hM hK) Nat.one_pos) hw2048
    (fun x => Tail.ind ((x / 2 ^ (38 - d)) % 2053 = r))
  rw [h3]
  have hmod_id : ∀ i : Fin (((64 * owners p * 2 ^ d) * 2 ^ (38 - d)) * 1),
      Tail.ind ((i.val / 2 ^ (38 - d)) % 2053 = r) =
      Tail.ind (((i.val % ((64 * owners p * 2 ^ d) * 2 ^ (38 - d))) / 2 ^ (38 - d)) % 2053 = r) := by
    intro i
    have hlt : i.val < (64 * owners p * 2 ^ d) * 2 ^ (38 - d) := by have := i.isLt; omega
    rw [Nat.mod_eq_of_lt hlt]
  rw [(Tail.uniform _ _).cong hmod_id, uniform_mod_div_eq hM hK Nat.one_pos (fun x => Tail.ind (x % 2053 = r))]
  rw [uniform_run_eq_sum]
  have hsum_card : ∑ j : Fin (64 * owners p * 2 ^ d), Tail.ind (j.val % 2053 = r) =
      (((Finset.univ : Finset (Fin (64 * owners p * 2 ^ d))).filter (fun j => j.val % 2053 = r)).card : ℚ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => by unfold Tail.ind; split_ifs <;> simp
  rw [hsum_card, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_filter_mod_2053_le _ r) (Nat.cast_nonneg _)

private theorem law_markHits_prob_le (β : Books) (y : Target) (p : Position)
    (hk : classOfPos p = 1 ∨ classOfPos p = 2) (start L : Nat) :
    (law β y p).run (fun m => Tail.ind (markHitsFrom start m 0 L)) ≤ 39 / 2048 := by
  have hpt : ∀ m : Mark, Tail.ind (markHitsFrom start m 0 L) ≤
      Tail.ind (m.site 0 = leafRes start 0 L) +
      ∑ d ∈ Finset.range 38, Tail.ind (m.site d = (leafRes start d L + 1026 + (L / 2 ^ (37 - d)) % 2) % 2053) := by
    intro m
    have hnn : ∀ d ∈ Finset.range 38,
        (0 : ℚ) ≤ Tail.ind (m.site d = (leafRes start d L + 1026 + (L / 2 ^ (37 - d)) % 2) % 2053) :=
      fun _ _ => by unfold Tail.ind; split <;> decide
    by_cases hm : markHitsFrom start m 0 L
    · rw [show Tail.ind (markHitsFrom start m 0 L) = 1 from if_pos hm]
      rcases markHitsFrom_imp_site_hit start m L hm with h0 | ⟨d, hd, hsd⟩
      · rw [show Tail.ind (m.site 0 = leafRes start 0 L) = 1 from if_pos h0]
        linarith [Finset.sum_nonneg hnn]
      · have h1 : (1 : ℚ) ≤ ∑ j ∈ Finset.range 38,
            Tail.ind (m.site j = (leafRes start j L + 1026 + (L / 2 ^ (37 - j)) % 2) % 2053) := by
          have hs := Finset.single_le_sum hnn (Finset.mem_range.mpr hd)
          rwa [show Tail.ind (m.site d = (leafRes start d L + 1026 + (L / 2 ^ (37 - d)) % 2) % 2053) = 1 from if_pos hsd] at hs
        have h0nn : (0 : ℚ) ≤ Tail.ind (m.site 0 = leafRes start 0 L) := by unfold Tail.ind; split <;> decide
        linarith
    · rw [show Tail.ind (markHitsFrom start m 0 L) = 0 from if_neg hm]
      have h0nn : (0 : ℚ) ≤ Tail.ind (m.site 0 = leafRes start 0 L) := by unfold Tail.ind; split <;> decide
      linarith [Finset.sum_nonneg hnn]
  have hmean_sum : ∀ (n : Nat) (F : Nat → Mark → ℚ),
      (law β y p).run (fun m => ∑ d ∈ Finset.range n, F d m) =
        ∑ d ∈ Finset.range n, (law β y p).run (F d) := by
    intro n F
    induction n with
    | zero => simpa using (law β y p).const 0
    | succ n ih =>
      simp_rw [Finset.sum_range_succ]
      rw [(law β y p).add, ih]
  refine ((law β y p).mono hpt).trans ?_
  rw [(law β y p).add, hmean_sum]
  have h0 := law_site_eq_prob_le β y p (d := 0) (by decide) (leafRes start 0 L)
  have hrest : ∑ d ∈ Finset.range 38,
      (law β y p).run (fun m => Tail.ind (m.site d = (leafRes start d L + 1026 + (L / 2 ^ (37 - d)) % 2) % 2053)) ≤
      ∑ d ∈ Finset.range 38,
        (((64 * owners p * 2 ^ d + 2052) / 2053 : Nat) : ℚ) / ((64 * owners p * 2 ^ d : Nat) : ℚ) :=
    Finset.sum_le_sum fun d hd => law_site_eq_prob_le β y p (by rw [Finset.mem_range] at hd; omega) _
  refine (add_le_add h0 hrest).trans ?_
  have hown : owners p = 32 ∨ owners p = 64 := by
    rw [← ownerVal_classOfPos p]
    rcases hk with h1 | h2
    · left; rw [h1]; rfl
    · right; rw [h2]; rfl
  rcases hown with h32 | h64
  · rw [h32]; decide +kernel
  · rw [h64]; decide +kernel

private def meanRunR {α : Type} (μ : Mean α) (f : α → ℝ) : ℝ :=
  sInf { r : ℝ | ∃ g : α → ℚ, (∀ x, f x ≤ (g x : ℝ)) ∧ (μ.run g : ℝ) = r }

private theorem mean_run_nonneg {α : Type} (μ : Mean α) {g : α → ℚ} (hg : ∀ x, 0 ≤ g x) :
    0 ≤ μ.run g := by
  rw [← μ.const 0]; exact μ.mono hg

private theorem meanRunR_bddBelow {α : Type} (μ : Mean α) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    BddBelow { r : ℝ | ∃ g : α → ℚ, (∀ x, f x ≤ (g x : ℝ)) ∧ (μ.run g : ℝ) = r } := by
  refine ⟨0, ?_⟩
  rintro r ⟨g, hfg, rfl⟩
  have hg : ∀ x, (0 : ℚ) ≤ g x := fun x => by
    have : (0 : ℝ) ≤ (g x : ℝ) := (hf x).trans (hfg x)
    exact_mod_cast this
  exact_mod_cast mean_run_nonneg μ hg

private theorem meanRunR_nonempty {α : Type} (μ : Mean α) {f : α → ℝ} {M : ℚ}
    (hM : ∀ x, f x ≤ (M : ℝ)) :
    ({ r : ℝ | ∃ g : α → ℚ, (∀ x, f x ≤ (g x : ℝ)) ∧ (μ.run g : ℝ) = r }).Nonempty :=
  ⟨(μ.run (fun _ => M) : ℝ), fun _ => M, hM, rfl⟩

private theorem meanRunR_le_rat {α : Type} (μ : Mean α) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x)
    {g : α → ℚ} (hfg : ∀ x, f x ≤ (g x : ℝ)) :
    meanRunR μ f ≤ (μ.run g : ℝ) :=
  csInf_le (meanRunR_bddBelow μ hf) ⟨g, hfg, rfl⟩

private theorem meanRunR_cast {α : Type} (μ : Mean α) {g : α → ℚ} (hg : ∀ x, 0 ≤ g x) :
    meanRunR μ (fun x => (g x : ℝ)) = (μ.run g : ℝ) := by
  have hf : ∀ x, (0 : ℝ) ≤ (g x : ℝ) := fun x => by exact_mod_cast hg x
  refine le_antisymm (meanRunR_le_rat μ hf (fun _ => le_rfl)) ?_
  refine le_csInf ⟨(μ.run g : ℝ), g, fun _ => le_rfl, rfl⟩ ?_
  rintro r ⟨h, hgh, rfl⟩
  have hle : ∀ x, g x ≤ h x := fun x => by
    have h1 : (g x : ℝ) ≤ (h x : ℝ) := hgh x
    exact_mod_cast h1
  exact_mod_cast μ.mono hle

private theorem meanRunR_nonneg {α : Type} (μ : Mean α) {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) {M : ℚ} (hM : ∀ x, f x ≤ (M : ℝ)) :
    0 ≤ meanRunR μ f := by
  refine le_csInf (meanRunR_nonempty μ hM) ?_
  rintro r ⟨g, hfg, rfl⟩
  exact_mod_cast mean_run_nonneg μ (fun x => by
    have : (0 : ℝ) ≤ (g x : ℝ) := (hf x).trans (hfg x)
    exact_mod_cast this)

private theorem meanRunR_mono {α : Type} (μ : Mean α) {f g : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) {M : ℚ} (hM : ∀ x, g x ≤ (M : ℝ)) (h : ∀ x, f x ≤ g x) :
    meanRunR μ f ≤ meanRunR μ g :=
  csInf_le_csInf (meanRunR_bddBelow μ hf) (meanRunR_nonempty μ hM)
    (fun _ ⟨p, hgp, hr⟩ => ⟨p, fun x => (h x).trans (hgp x), hr⟩)

private theorem meanRunR_scale_le {α : Type} (μ : Mean α) {c : ℝ} (hc : 0 ≤ c) {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) {M : ℚ} (hM : ∀ x, f x ≤ (M : ℝ)) :
    meanRunR μ (fun x => c * f x) ≤ c * meanRunR μ f := by
  have hcf : ∀ x, 0 ≤ c * f x := fun x => mul_nonneg hc (hf x)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hm_nn : 0 ≤ meanRunR μ f := meanRunR_nonneg μ hf hM
  have hden : 0 < meanRunR μ f + 1 := by linarith
  have hpos_eps : 0 < ε / (meanRunR μ f + 1) := by positivity
  obtain ⟨q, hcq, hqlt⟩ := exists_rat_btwn (show c < c + ε / (meanRunR μ f + 1) by linarith)
  have hqpos : (0 : ℝ) < (q : ℝ) := lt_of_le_of_lt hc hcq
  have hdiv : meanRunR μ (fun x => c * f x) / (q : ℝ) ≤ meanRunR μ f := by
    refine le_csInf (meanRunR_nonempty μ hM) ?_
    rintro r ⟨g, hfg, rfl⟩
    rw [div_le_iff₀ hqpos]
    have hle := meanRunR_le_rat μ hcf (g := fun x => q * g x) (fun x => by
      push_cast; exact mul_le_mul hcq.le (hfg x) (hf x) hqpos.le)
    rw [μ.scale, Rat.cast_mul, mul_comm] at hle
    exact hle
  have hmul := (div_le_iff₀ hqpos).mp hdiv
  have hstep : (q : ℝ) * meanRunR μ f ≤ (c + ε / (meanRunR μ f + 1)) * meanRunR μ f :=
    mul_le_mul_of_nonneg_right hqlt.le hm_nn
  have htiny : ε / (meanRunR μ f + 1) * meanRunR μ f ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]; nlinarith
  nlinarith

private theorem meanRunR_listMean_zero_le {α : Type} (μ : Mean α) {f : List α → ℝ}
    (hf : ∀ xs, 0 ≤ f xs) {M : ℚ} (hM : ∀ xs, f xs ≤ (M : ℝ)) :
    meanRunR (listMean μ 0) f ≤ f [] := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨q, hfq, hqlt⟩ := exists_rat_btwn (show f [] < f [] + ε by linarith)
  let g : List α → ℚ
    | [] => q
    | _ :: _ => M
  have hfg : ∀ xs : List α, f xs ≤ (g xs : ℝ) := fun xs => by
    cases xs with
    | nil => exact hfq.le
    | cons _ _ => exact hM _
  have hle := meanRunR_le_rat (listMean μ 0) hf hfg
  have hrun : (listMean μ 0).run g = q := rfl
  rw [hrun] at hle
  linarith

private theorem meanRunR_listMean_succ_le {α : Type} (μ : Mean α) (q : Nat) {f : List α → ℝ}
    (hf : ∀ xs, 0 ≤ f xs) {M : ℚ} (hM : ∀ xs, f xs ≤ (M : ℝ)) :
    meanRunR (listMean μ (q + 1)) f ≤
      meanRunR μ (fun x => meanRunR (listMean μ q) (fun xs => f (x :: xs))) := by
  have hinner_leM : ∀ x : α, meanRunR (listMean μ q) (fun xs => f (x :: xs)) ≤ (M : ℝ) := fun x => by
    have hle := meanRunR_le_rat (listMean μ q) (fun xs => hf (x :: xs)) (g := fun _ => M) (fun xs => hM (x :: xs))
    rwa [(listMean μ q).const M] at hle
  refine le_csInf (meanRunR_nonempty μ hinner_leM) ?_
  rintro r ⟨h, hh, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδpos, hδlt⟩ := exists_rat_btwn hε
  have hex : ∀ x : α, ∃ gx : List α → ℚ,
      (∀ xs, f (x :: xs) ≤ (gx xs : ℝ)) ∧ ((listMean μ q).run gx : ℝ) < (h x : ℝ) + (δ : ℝ) := by
    intro x
    have hlt : meanRunR (listMean μ q) (fun xs => f (x :: xs)) < (h x : ℝ) + (δ : ℝ) := by
      linarith [hh x]
    obtain ⟨r', ⟨gx, hgx, rfl⟩, hr'lt⟩ := (csInf_lt_iff
      (meanRunR_bddBelow (listMean μ q) (fun xs => hf (x :: xs)))
      (meanRunR_nonempty (listMean μ q) (fun xs => hM (x :: xs)))).mp hlt
    exact ⟨gx, hgx, hr'lt⟩
  choose gx hgx hgx_lt using hex
  let G : List α → ℚ
    | [] => M
    | x :: xs => gx x xs
  have hG : ∀ l : List α, f l ≤ (G l : ℝ) := fun l => by
    cases l with
    | nil => exact hM []
    | cons x xs => exact hgx x xs
  have h1 := meanRunR_le_rat (listMean μ (q + 1)) hf hG
  have h2 : (listMean μ (q + 1)).run G = μ.run (fun x => (listMean μ q).run (gx x)) := rfl
  have h3 : μ.run (fun x => (listMean μ q).run (gx x)) ≤ μ.run (fun x => h x + δ) :=
    μ.mono fun x => by
      have : ((listMean μ q).run (gx x) : ℝ) ≤ ((h x + δ : ℚ) : ℝ) := by
        push_cast; exact (hgx_lt x).le
      exact_mod_cast this
  have h4 : μ.run (fun x => h x + δ) = μ.run h + δ := by
    rw [μ.add, μ.const δ]
  rw [h2] at h1
  have h34 : (μ.run (fun x => (listMean μ q).run (gx x)) : ℝ) ≤ (μ.run h : ℝ) + (δ : ℝ) := by
    have : μ.run (fun x => (listMean μ q).run (gx x)) ≤ μ.run h + δ := h4 ▸ h3
    exact_mod_cast this
  linarith

private theorem sum_expandRle_eq (g : Nat → ℝ) :
    ∀ (r : List (Nat × Nat)),
      (∑ i : Fin (expandRle r).length, g ((expandRle r).getD i.val 0)) =
        (r.map (fun cv => (cv.1 : ℝ) * g cv.2)).sum
  | [] => by change ∑ i : Fin 0, _ = 0; simp
  | (c, v) :: rest => by
    have hlen : (expandRle ((c, v) :: rest)).length = c + (expandRle rest).length := by
      simp [expandRle]
    let e : Fin (c + (expandRle rest).length) ≃ Fin (expandRle ((c, v) :: rest)).length :=
      Fin.castOrderIso hlen.symm |>.toEquiv
    rw [← Fintype.sum_equiv e
      (fun i => g ((expandRle ((c, v) :: rest)).getD i.val 0))
      (fun i => g ((expandRle ((c, v) :: rest)).getD i.val 0)) (fun _ => rfl)]
    rw [Fin.sum_univ_add, List.map_cons, List.sum_cons]
    congr 1
    · have h1 : ∀ i : Fin c, g ((expandRle ((c, v) :: rest)).getD (Fin.castAdd (expandRle rest).length i).val 0) = g v := by
        intro i
        simp only [expandRle, Fin.val_castAdd]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [i.isLt]),
          List.getElem?_replicate, if_pos i.isLt, Option.getD_some]
      rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    · have h2 : ∀ j : Fin (expandRle rest).length,
          g ((expandRle ((c, v) :: rest)).getD (Fin.natAdd c j).val 0) =
            g ((expandRle rest).getD j.val 0) := by
        intro j
        simp only [expandRle, Fin.val_natAdd]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp),
          List.length_replicate, Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
      rw [Finset.sum_congr rfl (fun j _ => h2 j)]
      exact sum_expandRle_eq g rest

private theorem exp_convex_split {lam y0 x b mu : ℝ}
    (hlam : 0 ≤ lam) (hy0 : 0 < y0) (hx0 : 0 ≤ x) (hxb : x ≤ b)
    (hmu : (Real.exp (lam * y0) - 1) / y0 ≤ mu) :
    Real.exp (lam * x) ≤ 1 + mu * x + max 0 (Real.exp (lam * b) - 1 - mu * b) := by
  by_cases hle : x ≤ y0
  · have ht0 : 0 ≤ x / y0 := div_nonneg hx0 hy0.le
    have ht1 : x / y0 ≤ 1 := (div_le_one hy0).mpr hle
    have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (lam * y0))
      (sub_nonneg.mpr ht1) ht0 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
    have harg : x / y0 * (lam * y0) = lam * x := by field_simp [hy0.ne']
    rw [harg] at hconv
    have h1 : 1 - x / y0 + x / y0 * Real.exp (lam * y0) = 1 + ((Real.exp (lam * y0) - 1) / y0) * x := by
      field_simp [hy0.ne']; ring
    rw [h1] at hconv
    have h2 : ((Real.exp (lam * y0) - 1) / y0) * x ≤ mu * x := mul_le_mul_of_nonneg_right hmu hx0
    linarith [le_max_left (0 : ℝ) (Real.exp (lam * b) - 1 - mu * b)]
  · have hlt : y0 < x := lt_of_not_ge hle
    have hby : 0 < b - y0 := by linarith
    set t : ℝ := (x - y0) / (b - y0)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hby.le
    have ht1 : t ≤ 1 := (div_le_one hby).mpr (by linarith)
    have hconv := convexOn_exp.2 (Set.mem_univ (lam * y0)) (Set.mem_univ (lam * b))
      (sub_nonneg.mpr ht1) ht0 (by ring)
    simp only [smul_eq_mul] at hconv
    have harg : (1 - t) * (lam * y0) + t * (lam * b) = lam * x := by
      dsimp [t]; field_simp [hby.ne']; ring
    rw [harg] at hconv
    have hxcomb : (1 - t) * y0 + t * b = x := by
      dsimp [t]; field_simp [hby.ne']; ring
    have hy0_le : Real.exp (lam * y0) ≤ 1 + mu * y0 := by
      have := (div_le_iff₀ hy0).mp hmu; linarith
    have hlin : 1 + mu * x = (1 - t) * (1 + mu * y0) + t * (1 + mu * b) := by
      rw [← hxcomb]; ring
    have hstep : Real.exp (lam * x) - 1 - mu * x ≤
        (1 - t) * (Real.exp (lam * y0) - 1 - mu * y0) + t * (Real.exp (lam * b) - 1 - mu * b) := by
      linarith
    have hterm1 : (1 - t) * (Real.exp (lam * y0) - 1 - mu * y0) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht1) (by linarith)
    have hterm2 : t * (Real.exp (lam * b) - 1 - mu * b) ≤ max 0 (Real.exp (lam * b) - 1 - mu * b) := by
      calc t * (Real.exp (lam * b) - 1 - mu * b)
          ≤ t * max 0 (Real.exp (lam * b) - 1 - mu * b) := mul_le_mul_of_nonneg_left (le_max_right _ _) ht0
        _ ≤ 1 * max 0 (Real.exp (lam * b) - 1 - mu * b) := mul_le_mul_of_nonneg_right ht1 (le_max_left _ _)
        _ = max 0 (Real.exp (lam * b) - 1 - mu * b) := one_mul _
    linarith

private def superDlamGo (u : Nat) (eb : Vec8) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n + 1, C, lam =>
    decide ((superMu lam * 39 * LScale + 2048 * SScale - 1) / (2048 * SScale) ≤ lam) &&
    let st := superStep u eb C lam
    superDlamGo u eb n st.1 st.2

private theorem superDlamGo_spec (u : Nat) (eb : Vec8) :
    ∀ (n C lam j : Nat), superDlamGo u eb n C lam = true → j < n →
      let st := Nat.iterate (fun p => superStep u eb p.1 p.2) j (C, lam)
      (superMu st.2 * 39 * LScale + 2048 * SScale - 1) / (2048 * SScale) ≤ st.2
  | 0, _, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | n + 1, C, lam, 0, h, _ => by
    rw [superDlamGo, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  | n + 1, C, lam, j + 1, h, hj => by
    rw [superDlamGo, Bool.and_eq_true] at h
    have ih := superDlamGo_spec u eb n (superStep u eb C lam).1 (superStep u eb C lam).2 j h.2 (Nat.lt_of_succ_lt_succ hj)
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply]
    exact ih

private theorem superDlam32 : superDlamGo 32 (envBound 1) QMax SScale (75 * LScale) = true := by decide +kernel
private theorem superDlam64 : superDlamGo 64 (envBound 2) QMax SScale (75 * LScale) = true := by decide +kernel

section
attribute [local irreducible] SScale LScale expUp expNegUp superStep superOut superG

private theorem superG_bounds_excess {lam b : Nat}
    (hlam : lam * 24 < 65536 * (LScale * 512))
    (he0 : SScale ≤ expUp (lam * 10) (LScale * 512))
    (hb : b ∈ [0, 9, 10, 11, 12, 13, 16, 17, 24]) :
    max 0 (Real.exp (((lam : ℝ) / (LScale : ℝ)) * ((b : ℝ) / 512)) - 1 -
      ((superMu lam : ℝ) / (SScale : ℝ)) * ((b : ℝ) / 512)) ≤
      (superG lam b : ℝ) / (512 * (SScale : ℝ)) := by
  have hSpos : (0 : ℝ) < (SScale : ℝ) := by exact_mod_cast SScale_pos
  have hLpos : (0 : ℝ) < (LScale : ℝ) := by exact_mod_cast LScale_pos
  have hmu_ge : (Real.exp (((lam : ℝ) / (LScale : ℝ)) * (10 / 512)) - 1) / (10 / 512) ≤
      (superMu lam : ℝ) / (SScale : ℝ) := by
    have he := exp_le_expUp (xn := lam * 10) (xd := LScale * 512) (Nat.mul_pos LScale_pos (by decide)) (by omega)
    have harg : ((lam * 10 : Nat) : ℝ) / ((LScale * 512 : Nat) : ℝ) = ((lam : ℝ) / (LScale : ℝ)) * (10 / 512) := by
      push_cast; ring
    rw [harg] at he
    have hsub : ((expUp (lam * 10) (LScale * 512) - SScale : Nat) : ℝ) =
        (expUp (lam * 10) (LScale * 512) : ℝ) - (SScale : ℝ) := Nat.cast_sub he0
    have hceil : (((expUp (lam * 10) (LScale * 512) - SScale) * 512 : Nat) : ℝ) / (10 : ℝ) ≤
        (superMu lam : ℝ) := by
      rw [superMu, show (expUp (lam * 10) (LScale * 512) - SScale) * 512 + 9 =
          (expUp (lam * 10) (LScale * 512) - SScale) * 512 + 10 - 1 by omega]
      exact ceil_div_ge_real (by decide : 0 < 10)
    rw [Nat.cast_mul, hsub] at hceil
    have h1 : (Real.exp (((lam : ℝ) / (LScale : ℝ)) * (10 / 512)) - 1) / (10 / 512) ≤
        (((expUp (lam * 10) (LScale * 512) : ℝ) - (SScale : ℝ)) * 512 / 10) / (SScale : ℝ) := by
      have : ((expUp (lam * 10) (LScale * 512) : ℝ) / (SScale : ℝ) - 1) / (10 / 512) =
          (((expUp (lam * 10) (LScale * 512) : ℝ) - (SScale : ℝ)) * 512 / 10) / (SScale : ℝ) := by
        field_simp [hSpos.ne']
      rw [← this]
      exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
    exact h1.trans (div_le_div_of_nonneg_right hceil hSpos.le)
  have hle10 : b ≤ 10 →
      max 0 (Real.exp (((lam : ℝ) / (LScale : ℝ)) * ((b : ℝ) / 512)) - 1 -
        ((superMu lam : ℝ) / (SScale : ℝ)) * ((b : ℝ) / 512)) ≤ 0 := by
    intro hb10
    refine max_le le_rfl ?_
    have hconv := exp_convex_split (lam := (lam : ℝ) / (LScale : ℝ)) (y0 := 10 / 512)
      (x := (b : ℝ) / 512) (b := 10 / 512) (mu := (superMu lam : ℝ) / (SScale : ℝ))
      (by positivity) (by norm_num) (by positivity) (by
        have : (b : ℝ) ≤ 10 := by exact_mod_cast hb10
        linarith) hmu_ge
    have h10 : Real.exp (((lam : ℝ) / (LScale : ℝ)) * (10 / 512)) - 1 -
        ((superMu lam : ℝ) / (SScale : ℝ)) * (10 / 512) ≤ 0 := by
      have := (div_le_iff₀ (by norm_num : (0 : ℝ) < 10 / 512)).mp hmu_ge; linarith
    rw [max_eq_left h10, add_zero] at hconv
    linarith
  have hgt : ∀ (c : Nat), c ≤ 24 →
      expUp (lam * c) (LScale * 512) * 512 - 512 * SScale - superMu lam * c ≤ superG lam c →
      max 0 (Real.exp (((lam : ℝ) / (LScale : ℝ)) * ((c : ℝ) / 512)) - 1 -
        ((superMu lam : ℝ) / (SScale : ℝ)) * ((c : ℝ) / 512)) ≤
        (superG lam c : ℝ) / (512 * (SScale : ℝ)) := by
    intro c hc hgc
    refine max_le (by positivity) ?_
    have he := exp_le_expUp (xn := lam * c) (xd := LScale * 512) (Nat.mul_pos LScale_pos (by decide)) (by
      have : lam * c ≤ lam * 24 := Nat.mul_le_mul_left lam hc; omega)
    have harg : ((lam * c : Nat) : ℝ) / ((LScale * 512 : Nat) : ℝ) = ((lam : ℝ) / (LScale : ℝ)) * ((c : ℝ) / 512) := by
      push_cast; ring
    rw [harg] at he
    have hnat_sub : (expUp (lam * c) (LScale * 512) : ℝ) * 512 - 512 * (SScale : ℝ) - (superMu lam : ℝ) * (c : ℝ) ≤
        ((expUp (lam * c) (LScale * 512) * 512 - 512 * SScale - superMu lam * c : Nat) : ℝ) := by
      have h1 : (expUp (lam * c) (LScale * 512) : ℝ) * 512 - (512 * (SScale : ℝ) + (superMu lam : ℝ) * (c : ℝ)) ≤
          ((expUp (lam * c) (LScale * 512) * 512 - (512 * SScale + superMu lam * c) : Nat) : ℝ) := by
        by_cases hge : 512 * SScale + superMu lam * c ≤ expUp (lam * c) (LScale * 512) * 512
        · rw [Nat.cast_sub hge]; push_cast; linarith
        · have hge' : expUp (lam * c) (LScale * 512) * 512 < 512 * SScale + superMu lam * c := lt_of_not_ge hge
          have hgeR : (expUp (lam * c) (LScale * 512) : ℝ) * 512 < 512 * (SScale : ℝ) + (superMu lam : ℝ) * (c : ℝ) := by
            exact_mod_cast hge'
          have hz : ((expUp (lam * c) (LScale * 512) * 512 - (512 * SScale + superMu lam * c) : Nat) : ℝ) = 0 := by
            rw [Nat.sub_eq_zero_of_le hge'.le, Nat.cast_zero]
          linarith
      rw [← Nat.sub_sub] at h1
      linarith
    have hgcR : ((expUp (lam * c) (LScale * 512) * 512 - 512 * SScale - superMu lam * c : Nat) : ℝ) ≤ (superG lam c : ℝ) := by
      exact_mod_cast hgc
    have hstep : Real.exp (((lam : ℝ) / (LScale : ℝ)) * ((c : ℝ) / 512)) - 1 -
        ((superMu lam : ℝ) / (SScale : ℝ)) * ((c : ℝ) / 512) ≤
        ((expUp (lam * c) (LScale * 512) : ℝ) * 512 - 512 * (SScale : ℝ) - (superMu lam : ℝ) * (c : ℝ)) /
          (512 * (SScale : ℝ)) := by
      have heq : (expUp (lam * c) (LScale * 512) : ℝ) / (SScale : ℝ) - 1 -
          ((superMu lam : ℝ) / (SScale : ℝ)) * ((c : ℝ) / 512) =
          ((expUp (lam * c) (LScale * 512) : ℝ) * 512 - 512 * (SScale : ℝ) - (superMu lam : ℝ) * (c : ℝ)) /
            (512 * (SScale : ℝ)) := by field_simp [hSpos.ne']
      linarith
    exact hstep.trans (div_le_div_of_nonneg_right (hnat_sub.trans hgcR) (by positivity))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hle10 (by decide)).trans (by positivity)
  · exact (hle10 (by decide)).trans (by positivity)
  · exact (hle10 (by decide)).trans (by positivity)
  · exact hgt 11 (by decide) (by rw [superG_11]; unfold superG11; exact Nat.le_refl _)
  · exact hgt 12 (by decide) (by rw [superG_12]; unfold superG12; exact Nat.le_max_right _ _)
  · exact hgt 13 (by decide) (by rw [superG_13]; unfold superG13; exact Nat.le_max_right _ _)
  · exact hgt 16 (by decide) (by rw [superG_16]; unfold superG16; exact Nat.le_max_right _ _)
  · exact hgt 17 (by decide) (by rw [superG_17]; unfold superG17; exact Nat.le_max_right _ _)
  · exact hgt 24 (by decide) (by rw [superG_24]; unfold superG24; exact Nat.le_max_right _ _)

private theorem law_superG_mean_le (β : Books) (y : Target) (p : Position)
    (hk : classOfPos p = 1 ∨ classOfPos p = 2) {own : Nat} (hown : own < owners p) (b : Fin 2)
    (lam : Nat) :
    (((law β y p).run (fun m => (superG lam (winScore own b m) : ℚ) / (512 * (SScale : ℚ))) : ℚ) : ℝ) ≤
      ((superBNum (envBound (classOfPos p)) lam + 512 * (64 * owners p) - 1) / (512 * (64 * owners p)) : Nat) /
        (SScale : ℝ) := by
  set k := classOfPos p
  have hown_eq : ownerVal k = owners p := ownerVal_classOfPos p
  have hSpos : (0 : ℝ) < (SScale : ℝ) := by exact_mod_cast SScale_pos
  have hMpos : 0 < 64 * owners p := Nat.mul_pos (by decide) (owners_pos p)
  have hMposR : (0 : ℝ) < (64 * owners p : ℝ) := by exact_mod_cast hMpos
  have hrew : (((law β y p).run (fun m => (superG lam (winScore own b m) : ℚ) / (512 * (SScale : ℚ))) : ℚ) : ℝ) =
      (((law β y p).run (fun m => (superG lam (winScoreIdx own b (markIdx m)) : ℚ)) : ℚ) : ℝ) / (512 * (SScale : ℝ)) := by
    have hq : (law β y p).run (fun m => (superG lam (winScore own b m) : ℚ) / (512 * (SScale : ℚ))) =
        (512 * (SScale : ℚ))⁻¹ * (law β y p).run (fun m => (superG lam (winScoreIdx own b (markIdx m)) : ℚ)) := by
      rw [← (law β y p).scale]
      refine (law β y p).cong fun m => by simp [winScore, markIdx, div_eq_inv_mul]
    rw [hq]; push_cast; ring
  rw [hrew, law_markIdx_uniform β y p (fun j => (superG lam (winScoreIdx own b j) : ℚ)),
    uniform_run_eq_sum]
  rw [Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast, Rat.cast_sum]
  simp only [Rat.cast_natCast]
  have hsum_le : ∑ j : Fin (64 * owners p), (superG lam (winScoreIdx own b j.val) : ℝ) ≤
      (superBNum (envBound k) lam : ℝ) := by
    have hown' : own < ownerVal k := hown_eq.symm ▸ hown
    obtain ⟨π, hπ⟩ := exists_perm_le_env k hown' b
    let eFin : Fin (64 * ownerVal k) ≃ Fin (64 * owners p) :=
      Fin.castOrderIso (congrArg (64 * ·) hown_eq) |>.toEquiv
    rw [← Fintype.sum_equiv (π.trans eFin)
      (fun r => (superG lam (winScoreIdx own b (π r).val) : ℝ))
      (fun j => (superG lam (winScoreIdx own b j.val) : ℝ)) (fun _ => rfl)]
    have hmono : ∑ r : Fin (64 * ownerVal k), (superG lam (winScoreIdx own b (π r).val) : ℝ) ≤
        ∑ r : Fin (64 * ownerVal k), (superG lam (envFn k r.val) : ℝ) :=
      Finset.sum_le_sum fun r _ => by exact_mod_cast superG_mono lam (hπ r)
    refine hmono.trans (le_of_eq ?_)
    have hlen : (expandRle (histRle k)).length = 64 * ownerVal k := histRle_len k
    let eLen : Fin (expandRle (histRle k)).length ≃ Fin (64 * ownerVal k) :=
      Fin.castOrderIso hlen |>.toEquiv
    rw [← Fintype.sum_equiv eLen
      (fun i => (superG lam ((expandRle (histRle k)).getD i.val 0) : ℝ))
      (fun r => (superG lam (envFn k r.val) : ℝ)) (fun _ => rfl)]
    rw [sum_expandRle_eq (fun v => (superG lam v : ℝ)) (histRle k)]
    have h0 : (superG lam 0 : ℝ) = 0 := by rw [superG_0]; norm_num
    have h9 : (superG lam 9 : ℝ) = 0 := by rw [superG_9]; norm_num
    have h10 : (superG lam 10 : ℝ) = 0 := by rw [superG_10]; norm_num
    rcases hk with h1 | h2
    · change _ = (superBNum (envBound k) lam : ℝ)
      have hk1 : k = 1 := h1
      rw [hk1]; simp [histRle, superBNum, envBound, h0, h9, h10]; ring
    · change _ = (superBNum (envBound k) lam : ℝ)
      have hk2 : k = 2 := h2
      rw [hk2]; simp [histRle, superBNum, envBound, h0, h9, h10]; ring
  have hstep1 : (((64 * owners p : Nat) : ℝ)⁻¹ * ∑ j : Fin (64 * owners p), (superG lam (winScoreIdx own b j.val) : ℝ)) /
      (512 * (SScale : ℝ)) ≤
      ((superBNum (envBound k) lam : ℝ) / ((512 * (64 * owners p) : Nat) : ℝ)) / (SScale : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg (64 * owners p)))
    have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 512 * (SScale : ℝ))
    refine h2.trans (le_of_eq ?_)
    push_cast; field_simp [hSpos.ne', hMposR.ne']
  have hceil := ceil_div_ge_real (a := superBNum (envBound k) lam) (b := 512 * (64 * owners p))
    (Nat.mul_pos (by decide) hMpos)
  exact hstep1.trans (div_le_div_of_nonneg_right hceil hSpos.le)

private def hitSet (own : Nat) (b : Fin 2) (m : Mark) : Finset Nat :=
  if m.owner = own then ∅
  else (Finset.range (32 * 2 ^ 38)).filter (fun L => markHitsFrom (64 * own + 32 * (1 - b.val)) m 0 L)

private theorem hitSet_card_le (own : Nat) (b : Fin 2) (m : Mark) :
    ((hitSet own b m).card : ℝ) / ((32 * 2 ^ 38 : Nat) : ℝ) ≤ (winScore own b m : ℝ) / 512 := by
  unfold hitSet
  by_cases ho : m.owner = own
  · rw [if_pos ho, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity
  · rw [if_neg ho]
    have h1 := card_markHits_le_scoreExact (64 * own + 32 * (1 - b.val)) m
    have h2 := scoreExact_le_binOf (x := (m.site 0 + 2053 - (64 * own + 32 * (1 - b.val)) % 2053) % 2053)
      (Nat.mod_lt _ (by decide))
    rw [← winScore_eq_binOf_of_ne_owner own b m ho] at h2
    have hmul : ((Finset.range (32 * 2 ^ 38)).filter (fun L => markHitsFrom (64 * own + 32 * (1 - b.val)) m 0 L)).card * 512 ≤
        (32 * 2 ^ 38) * winScore own b m :=
      (Nat.mul_le_mul_right 512 h1).trans h2
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hmulR : (((Finset.range (32 * 2 ^ 38)).filter (fun L => markHitsFrom (64 * own + 32 * (1 - b.val)) m 0 L)).card : ℝ) * 512 ≤
        ((32 * 2 ^ 38 : Nat) : ℝ) * (winScore own b m : ℝ) := by exact_mod_cast hmul
    linarith

private theorem super_one_step (β : Books) (y : Target) (p : Position)
    (hk : classOfPos p = 1 ∨ classOfPos p = 2) {own : Nat} (hown : own < owners p) (b : Fin 2)
    (C lam : Nat)
    (hlam : lam * 24 < 65536 * (LScale * 512))
    (he0 : SScale ≤ expUp (lam * 10) (LScale * 512))
    (hdlam_le : (superMu lam * 39 * LScale + 2048 * SScale - 1) / (2048 * SScale) ≤ lam)
    (U : Finset Nat) (hU : U ⊆ Finset.range (32 * 2 ^ 38)) :
    let st' := superStep (owners p) (envBound (classOfPos p)) C lam
    meanRunR (law β y p) (fun m =>
      ((C : ℝ) / (SScale : ℝ)) *
        Real.exp (-((lam : ℝ) / (LScale : ℝ)) * (((U \ hitSet own b m).card : ℝ) / ((32 * 2 ^ 38 : Nat) : ℝ)))) ≤
      ((st'.1 : ℝ) / (SScale : ℝ)) *
        Real.exp (-((st'.2 : ℝ) / (LScale : ℝ)) * ((U.card : ℝ) / ((32 * 2 ^ 38 : Nat) : ℝ))) := by
  intro st'
  set Ω := (32 * 2 ^ 38 : Nat)
  have hΩ : (0 : ℝ) < (Ω : ℝ) := by dsimp [Ω]; positivity
  have hSpos : (0 : ℝ) < (SScale : ℝ) := by exact_mod_cast SScale_pos
  have hLpos : (0 : ℝ) < (LScale : ℝ) := by exact_mod_cast LScale_pos
  set lamR : ℝ := (lam : ℝ) / (LScale : ℝ)
  set muQ : ℚ := (superMu lam : ℚ) / (SScale : ℚ)
  set muR : ℝ := (superMu lam : ℝ) / (SScale : ℝ)
  set B_fp : Nat := (superBNum (envBound (classOfPos p)) lam + 512 * (64 * owners p) - 1) / (512 * (64 * owners p))
  have hmu_ge : (Real.exp (lamR * (10 / 512)) - 1) / (10 / 512) ≤ muR := by
    have he := exp_le_expUp (xn := lam * 10) (xd := LScale * 512) (Nat.mul_pos LScale_pos (by decide)) (by omega)
    have harg : ((lam * 10 : Nat) : ℝ) / ((LScale * 512 : Nat) : ℝ) = lamR * (10 / 512) := by
      dsimp [lamR]; push_cast; ring
    rw [harg] at he
    have hsub : ((expUp (lam * 10) (LScale * 512) - SScale : Nat) : ℝ) =
        (expUp (lam * 10) (LScale * 512) : ℝ) - (SScale : ℝ) := Nat.cast_sub he0
    have hceil : (((expUp (lam * 10) (LScale * 512) - SScale) * 512 : Nat) : ℝ) / (10 : ℝ) ≤
        (superMu lam : ℝ) := by
      rw [superMu, show (expUp (lam * 10) (LScale * 512) - SScale) * 512 + 9 =
          (expUp (lam * 10) (LScale * 512) - SScale) * 512 + 10 - 1 by omega]
      exact ceil_div_ge_real (by decide : 0 < 10)
    rw [Nat.cast_mul, hsub] at hceil
    have h1 : (Real.exp (lamR * (10 / 512)) - 1) / (10 / 512) ≤
        (((expUp (lam * 10) (LScale * 512) : ℝ) - (SScale : ℝ)) * 512 / 10) / (SScale : ℝ) := by
      have : ((expUp (lam * 10) (LScale * 512) : ℝ) / (SScale : ℝ) - 1) / (10 / 512) =
          (((expUp (lam * 10) (LScale * 512) : ℝ) - (SScale : ℝ)) * 512 / 10) / (SScale : ℝ) := by
        field_simp [hSpos.ne']
      rw [← this]
      exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
    exact h1.trans (div_le_div_of_nonneg_right hceil hSpos.le)
  have hfactor : ∀ m : Mark,
      Real.exp (-lamR * (((U \ hitSet own b m).card : ℝ) / (Ω : ℝ))) =
        Real.exp (-lamR * ((U.card : ℝ) / (Ω : ℝ))) *
          Real.exp (lamR * (((U ∩ hitSet own b m).card : ℝ) / (Ω : ℝ))) := by
    intro m
    rw [← Real.exp_add]
    congr 1
    have hcard : (U \ hitSet own b m).card + (U ∩ hitSet own b m).card = U.card :=
      Finset.card_sdiff_add_card_inter U (hitSet own b m)
    have hcardR : ((U \ hitSet own b m).card : ℝ) = (U.card : ℝ) - ((U ∩ hitSet own b m).card : ℝ) := by
      have : ((U \ hitSet own b m).card : ℝ) + ((U ∩ hitSet own b m).card : ℝ) = (U.card : ℝ) := by
        exact_mod_cast hcard
      linarith
    rw [hcardR]; ring
  let XQ : Mark → ℚ := fun m => ((U ∩ hitSet own b m).card : ℚ) / (Ω : ℚ)
  let GQ : Mark → ℚ := fun m => (superG lam (winScore own b m) : ℚ) / (512 * (SScale : ℚ))
  have hpt : ∀ m : Mark,
      Real.exp (lamR * (((U ∩ hitSet own b m).card : ℝ) / (Ω : ℝ))) ≤
        ((1 + muQ * XQ m + GQ m : ℚ) : ℝ) := by
    intro m
    have hx_le : ((U ∩ hitSet own b m).card : ℝ) / (Ω : ℝ) ≤ (winScore own b m : ℝ) / 512 := by
      refine (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card Finset.inter_subset_right) hΩ.le).trans
        (hitSet_card_le own b m)
    have hmem : winScore own b m ∈ [0, 9, 10, 11, 12, 13, 16, 17, 24] := by
      unfold winScore winScoreIdx
      split_ifs
      · simp
      · exact List.mem_cons_of_mem 0 (binOf_mem_support _)
    have h1 := (exp_convex_split (by positivity) (by norm_num) (by positivity) hx_le hmu_ge).trans
      (add_le_add le_rfl (superG_bounds_excess hlam he0 hmem))
    refine h1.trans (le_of_eq ?_)
    dsimp [muQ, muR, XQ, GQ]; push_cast; rfl
  have hEX : (((law β y p).run XQ : ℚ) : ℝ) ≤ (39 / 2048 : ℝ) * ((U.card : ℝ) / (Ω : ℝ)) := by
    have hcard_sum : ∀ m : Mark,
        ((U ∩ hitSet own b m).card : ℚ) = ∑ L ∈ U, Tail.ind (L ∈ hitSet own b m) := by
      intro m
      rw [show U ∩ hitSet own b m = U.filter (fun L => L ∈ hitSet own b m) by
        ext L; simp [Finset.mem_inter, Finset.mem_filter]]
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun L _ => by unfold Tail.ind; split_ifs <;> simp
    have hsum_comm : ∀ (S : Finset Nat) (F : Nat → Mark → ℚ),
        (law β y p).run (fun m => ∑ L ∈ S, F L m) = ∑ L ∈ S, (law β y p).run (F L) := by
      intro S F
      induction S using Finset.induction_on with
      | empty => simpa using (law β y p).const 0
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        rw [(law β y p).add, ih]
    have h1 : (law β y p).run XQ =
        (Ω : ℚ)⁻¹ * ∑ L ∈ U, (law β y p).run (fun m => Tail.ind (L ∈ hitSet own b m)) := by
      have hrew : (law β y p).run XQ =
          (law β y p).run (fun m => (Ω : ℚ)⁻¹ * ∑ L ∈ U, Tail.ind (L ∈ hitSet own b m)) :=
        (law β y p).cong fun m => by dsimp [XQ]; rw [hcard_sum m, div_eq_inv_mul]
      rw [hrew, (law β y p).scale, hsum_comm]
    have hL_le : ∀ L ∈ U,
        (law β y p).run (fun m => Tail.ind (L ∈ hitSet own b m)) ≤ (39 / 2048 : ℚ) := by
      intro L _
      have hsub : (law β y p).run (fun m => Tail.ind (L ∈ hitSet own b m)) ≤
          (law β y p).run (fun m => Tail.ind (markHitsFrom (64 * own + 32 * (1 - b.val)) m 0 L)) := by
        refine (law β y p).mono fun m => ?_
        by_cases hm : L ∈ hitSet own b m
        · have hmh : markHitsFrom (64 * own + 32 * (1 - b.val)) m 0 L := by
            unfold hitSet at hm
            split_ifs at hm with ho
            · simp at hm
            · exact (Finset.mem_filter.mp hm).2
          rw [show Tail.ind (L ∈ hitSet own b m) = 1 from if_pos hm,
              show Tail.ind (markHitsFrom _ m 0 L) = 1 from if_pos hmh]
        · rw [show Tail.ind (L ∈ hitSet own b m) = 0 from if_neg hm]
          unfold Tail.ind; split <;> decide
      exact hsub.trans (law_markHits_prob_le β y p hk _ L)
    have hQle : (law β y p).run XQ ≤ (39 / 2048 : ℚ) * ((U.card : ℚ) / (Ω : ℚ)) := by
      rw [h1]
      calc (Ω : ℚ)⁻¹ * ∑ L ∈ U, (law β y p).run (fun m => Tail.ind (L ∈ hitSet own b m))
          ≤ (Ω : ℚ)⁻¹ * ∑ _L ∈ U, (39 / 2048 : ℚ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hL_le) (inv_nonneg.mpr (Nat.cast_nonneg _))
        _ = (39 / 2048 : ℚ) * ((U.card : ℚ) / (Ω : ℚ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hQleR : (((law β y p).run XQ : ℚ) : ℝ) ≤ (((39 / 2048 : ℚ) * ((U.card : ℚ) / (Ω : ℚ)) : ℚ) : ℝ) := by
      exact_mod_cast hQle
    refine hQleR.trans (le_of_eq ?_); push_cast; ring
  have hEG := law_superG_mean_le β y p hk hown b lam
  have hEexp : meanRunR (law β y p) (fun m => Real.exp (lamR * (((U ∩ hitSet own b m).card : ℝ) / (Ω : ℝ)))) ≤
      (1 + (B_fp : ℝ) / (SScale : ℝ)) *
        Real.exp (muR * (39 / 2048 : ℝ) * ((U.card : ℝ) / (Ω : ℝ))) := by
    have h1 := meanRunR_le_rat (law β y p) (fun _ => (Real.exp_pos _).le) hpt
    have hlin : (law β y p).run (fun m => 1 + muQ * XQ m + GQ m) =
        1 + muQ * (law β y p).run XQ + (law β y p).run GQ := by
      rw [(law β y p).add, (law β y p).add, (law β y p).const 1, (law β y p).scale]
    rw [hlin] at h1
    have h1' : meanRunR (law β y p) (fun m => Real.exp (lamR * (((U ∩ hitSet own b m).card : ℝ) / (Ω : ℝ)))) ≤
        1 + muR * (((law β y p).run XQ : ℚ) : ℝ) + (((law β y p).run GQ : ℚ) : ℝ) := by
      refine h1.trans (le_of_eq ?_); dsimp [muQ, muR]; push_cast; rfl
    have h2 : 1 + muR * (((law β y p).run XQ : ℚ) : ℝ) + (((law β y p).run GQ : ℚ) : ℝ) ≤
        1 + muR * (39 / 2048 : ℝ) * ((U.card : ℝ) / (Ω : ℝ)) + (B_fp : ℝ) / (SScale : ℝ) := by
      have hμX : muR * (((law β y p).run XQ : ℚ) : ℝ) ≤
          muR * ((39 / 2048 : ℝ) * ((U.card : ℝ) / (Ω : ℝ))) :=
        mul_le_mul_of_nonneg_left hEX (by positivity)
      linarith
    have ha0 : 0 ≤ muR * (39 / 2048 : ℝ) * ((U.card : ℝ) / (Ω : ℝ)) := by positivity
    have hb0 : 0 ≤ (B_fp : ℝ) / (SScale : ℝ) := by positivity
    have h3 : 1 + muR * (39 / 2048 : ℝ) * ((U.card : ℝ) / (Ω : ℝ)) + (B_fp : ℝ) / (SScale : ℝ) ≤
        (1 + (B_fp : ℝ) / (SScale : ℝ)) * (1 + muR * (39 / 2048 : ℝ) * ((U.card : ℝ) / (Ω : ℝ))) := by
      nlinarith
    have h4 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (muR * (39 / 2048 : ℝ) * ((U.card : ℝ) / (Ω : ℝ))))
      (by positivity : 0 ≤ 1 + (B_fp : ℝ) / (SScale : ℝ))
    linarith
  have hC' : ((C : ℝ) / (SScale : ℝ)) * (1 + (B_fp : ℝ) / (SScale : ℝ)) ≤ (st'.1 : ℝ) / (SScale : ℝ) := by
    have hst1 : st'.1 = (C * (SScale + B_fp) + SScale - 1) / SScale := by
      dsimp only [st']; unfold superStep; rfl
    rw [hst1]
    have hceil := ceil_div_ge_real (a := C * (SScale + B_fp)) (b := SScale) SScale_pos
    have heq : ((C : ℝ) / (SScale : ℝ)) * (1 + (B_fp : ℝ) / (SScale : ℝ)) =
        (((C * (SScale + B_fp) : Nat) : ℝ) / (SScale : ℝ)) / (SScale : ℝ) := by
      push_cast; field_simp [hSpos.ne']
    rw [heq]
    exact div_le_div_of_nonneg_right hceil hSpos.le
  have hlam' : -lamR + muR * (39 / 2048 : ℝ) ≤ -((st'.2 : ℝ) / (LScale : ℝ)) := by
    set dlam : Nat := (superMu lam * 39 * LScale + 2048 * SScale - 1) / (2048 * SScale)
    have hst2 : st'.2 = lam - dlam := by
      dsimp only [st']; unfold superStep; rfl
    rw [hst2]
    have hdlam : muR * (39 / 2048 : ℝ) ≤ (dlam : ℝ) / (LScale : ℝ) := by
      have hceil := ceil_div_ge_real (a := superMu lam * 39 * LScale) (b := 2048 * SScale) (Nat.mul_pos (by decide) SScale_pos)
      have heq : muR * (39 / 2048 : ℝ) =
          (((superMu lam * 39 * LScale : Nat) : ℝ) / ((2048 * SScale : Nat) : ℝ)) / (LScale : ℝ) := by
        dsimp [muR]; push_cast; field_simp [hSpos.ne', hLpos.ne']
      rw [heq]
      exact div_le_div_of_nonneg_right hceil hLpos.le
    have hsub : ((lam - dlam : Nat) : ℝ) = (lam : ℝ) - (dlam : ℝ) := Nat.cast_sub hdlam_le
    change -((lam : ℝ) / (LScale : ℝ)) + muR * (39 / 2048 : ℝ) ≤ -(((lam - dlam : Nat) : ℝ) / (LScale : ℝ))
    rw [hsub, sub_div]
    linarith
  have hExpStep : Real.exp (-lamR * ((U.card : ℝ) / (Ω : ℝ))) *
      Real.exp (muR * (39 / 2048 : ℝ) * ((U.card : ℝ) / (Ω : ℝ))) ≤
      Real.exp (-((st'.2 : ℝ) / (LScale : ℝ)) * ((U.card : ℝ) / (Ω : ℝ))) := by
    rw [← Real.exp_add, ← add_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlam' (by positivity))
  obtain ⟨Mexp, hMexp_gt⟩ := exists_rat_gt (Real.exp lamR)
  have hMexp : ∀ m : Mark, Real.exp (lamR * (((U ∩ hitSet own b m).card : ℝ) / (Ω : ℝ))) ≤ (Mexp : ℝ) := by
    intro m
    have hcard_le : (U ∩ hitSet own b m).card ≤ Ω := by
      calc (U ∩ hitSet own b m).card ≤ U.card := Finset.card_le_card Finset.inter_subset_left
        _ ≤ (Finset.range Ω).card := Finset.card_le_card hU
        _ = Ω := Finset.card_range Ω
    have hdiv_le : ((U ∩ hitSet own b m).card : ℝ) / (Ω : ℝ) ≤ 1 :=
      (div_le_one hΩ).mpr (by exact_mod_cast hcard_le)
    have hmul_le : lamR * (((U ∩ hitSet own b m).card : ℝ) / (Ω : ℝ)) ≤ lamR := by
      simpa using mul_le_mul_of_nonneg_left hdiv_le (by positivity : 0 ≤ lamR)
    exact (Real.exp_le_exp.mpr hmul_le).trans hMexp_gt.le
  have hfac_eq : meanRunR (law β y p) (fun m =>
        ((C : ℝ) / (SScale : ℝ)) * Real.exp (-lamR * (((U \ hitSet own b m).card : ℝ) / (Ω : ℝ)))) =
      meanRunR (law β y p) (fun m =>
        (((C : ℝ) / (SScale : ℝ)) * Real.exp (-lamR * ((U.card : ℝ) / (Ω : ℝ)))) *
          Real.exp (lamR * (((U ∩ hitSet own b m).card : ℝ) / (Ω : ℝ)))) := by
    congr 1; funext m; rw [hfactor m, mul_assoc]
  calc meanRunR (law β y p) (fun m =>
          ((C : ℝ) / (SScale : ℝ)) *
            Real.exp (-lamR * (((U \ hitSet own b m).card : ℝ) / (Ω : ℝ))))
      ≤ (((C : ℝ) / (SScale : ℝ)) * Real.exp (-lamR * ((U.card : ℝ) / (Ω : ℝ)))) *
          meanRunR (law β y p) (fun m => Real.exp (lamR * (((U ∩ hitSet own b m).card : ℝ) / (Ω : ℝ)))) := by
        rw [hfac_eq]
        exact meanRunR_scale_le (law β y p) (by positivity) (fun _ => (Real.exp_pos _).le) hMexp
    _ ≤ (((C : ℝ) / (SScale : ℝ)) * Real.exp (-lamR * ((U.card : ℝ) / (Ω : ℝ)))) *
          ((1 + (B_fp : ℝ) / (SScale : ℝ)) * Real.exp (muR * (39 / 2048 : ℝ) * ((U.card : ℝ) / (Ω : ℝ)))) := by
        exact mul_le_mul_of_nonneg_left hEexp (by positivity)
    _ = (((C : ℝ) / (SScale : ℝ)) * (1 + (B_fp : ℝ) / (SScale : ℝ))) *
          (Real.exp (-lamR * ((U.card : ℝ) / (Ω : ℝ))) * Real.exp (muR * (39 / 2048 : ℝ) * ((U.card : ℝ) / (Ω : ℝ)))) := by
        ring
    _ ≤ ((st'.1 : ℝ) / (SScale : ℝ)) * Real.exp (-((st'.2 : ℝ) / (LScale : ℝ)) * ((U.card : ℝ) / (Ω : ℝ))) :=
        mul_le_mul hC' hExpStep (by positivity) (by positivity)

private def remSet (own : Nat) (b : Fin 2) (U : Finset Nat) : List Mark → Finset Nat
  | [] => U
  | m :: ms => remSet own b (U \ hitSet own b m) ms

private theorem super_induction (β : Books) (y : Target) (p : Position)
    (hk : classOfPos p = 1 ∨ classOfPos p = 2) {own : Nat} (hown : own < owners p) (b : Fin 2) :
    ∀ (t : Nat), t ≤ QMax →
      ∀ (U : Finset Nat), U ⊆ Finset.range (32 * 2 ^ 38) →
        let st := superState (owners p) (envBound (classOfPos p)) t
        meanRunR (listMean (law β y p) t) (fun ms =>
          Real.exp (-((75 * LScale : Nat) : ℝ) / (LScale : ℝ) *
            (((remSet own b U ms).card : ℝ) / ((32 * 2 ^ 38 : Nat) : ℝ)))) ≤
          ((st.1 : ℝ) / (SScale : ℝ)) *
            Real.exp (-((st.2 : ℝ) / (LScale : ℝ)) * ((U.card : ℝ) / ((32 * 2 ^ 38 : Nat) : ℝ)))
  | 0, _, U, _ => by
    simp only [superState]
    have hSpos : (0 : ℝ) < (SScale : ℝ) := by exact_mod_cast SScale_pos
    have hS : ((SScale : ℝ) / (SScale : ℝ)) = 1 := div_self hSpos.ne'
    rw [hS, one_mul, ← neg_div]
    exact meanRunR_listMean_zero_le (law β y p) (fun _ => (Real.exp_pos _).le) (M := 1)
      (fun ms => by
        rw [Rat.cast_one]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
          (by positivity)))
  | t + 1, ht, U, hU => by
    set st := superState (owners p) (envBound (classOfPos p)) t
    have hle1 : ∀ ms : List Mark,
        Real.exp (-((75 * LScale : Nat) : ℝ) / (LScale : ℝ) *
          (((remSet own b U ms).card : ℝ) / ((32 * 2 ^ 38 : Nat) : ℝ))) ≤ ((1 : ℚ) : ℝ) := fun ms => by
      rw [Rat.cast_one]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
        (by positivity))
    have hsucc := meanRunR_listMean_succ_le (law β y p) t (fun _ => (Real.exp_pos _).le) hle1
    have hih : ∀ m : Mark,
        meanRunR (listMean (law β y p) t) (fun ms =>
          Real.exp (-((75 * LScale : Nat) : ℝ) / (LScale : ℝ) *
            (((remSet own b (U \ hitSet own b m) ms).card : ℝ) / ((32 * 2 ^ 38 : Nat) : ℝ)))) ≤
          ((st.1 : ℝ) / (SScale : ℝ)) *
            Real.exp (-((st.2 : ℝ) / (LScale : ℝ)) *
              (((U \ hitSet own b m).card : ℝ) / ((32 * 2 ^ 38 : Nat) : ℝ))) :=
      fun m => super_induction β y p hk hown b t (by omega) (U \ hitSet own b m) (Finset.sdiff_subset.trans hU)
    have hchk : st.2 * 24 < 65536 * (LScale * 512) ∧ SScale ≤ expUp (st.2 * 10) (LScale * 512) := by
      have hspec : superCheckGo (owners p) (envBound (classOfPos p)) QMax SScale (75 * LScale) = true := by
        have hown_eq := (ownerVal_classOfPos p).symm
        rcases hk with h1 | h2
        · rw [h1] at hown_eq ⊢; rw [hown_eq]; exact superCheck32
        · rw [h2] at hown_eq ⊢; rw [hown_eq]; exact superCheck64
      have hsp := superCheckGo_spec (owners p) (envBound (classOfPos p)) QMax SScale (75 * LScale) t hspec (by omega)
      rwa [← superState_eq_iterate (owners p) (envBound (classOfPos p)) t] at hsp
    have hdlam_le : (superMu st.2 * 39 * LScale + 2048 * SScale - 1) / (2048 * SScale) ≤ st.2 := by
      have hspec : superDlamGo (owners p) (envBound (classOfPos p)) QMax SScale (75 * LScale) = true := by
        have hown_eq := (ownerVal_classOfPos p).symm
        rcases hk with h1 | h2
        · rw [h1] at hown_eq ⊢; rw [hown_eq]; exact superDlam32
        · rw [h2] at hown_eq ⊢; rw [hown_eq]; exact superDlam64
      have hsp := superDlamGo_spec (owners p) (envBound (classOfPos p)) QMax SScale (75 * LScale) t hspec (by omega)
      rwa [← superState_eq_iterate (owners p) (envBound (classOfPos p)) t] at hsp
    have hstep := super_one_step β y p hk hown b st.1 st.2 hchk.1 hchk.2 hdlam_le U hU
    have hnn_in : ∀ m : Mark, 0 ≤ meanRunR (listMean (law β y p) t) (fun ms =>
        Real.exp (-((75 * LScale : Nat) : ℝ) / (LScale : ℝ) *
          (((remSet own b (U \ hitSet own b m) ms).card : ℝ) / ((32 * 2 ^ 38 : Nat) : ℝ)))) := fun m =>
      meanRunR_nonneg _ (fun _ => (Real.exp_pos _).le) (M := 1) (fun ms => by
        rw [Rat.cast_one]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
          (by positivity)))
    have hM_out : ∀ m : Mark,
        ((st.1 : ℝ) / (SScale : ℝ)) *
          Real.exp (-((st.2 : ℝ) / (LScale : ℝ)) *
            (((U \ hitSet own b m).card : ℝ) / ((32 * 2 ^ 38 : Nat) : ℝ))) ≤
          (((st.1 : ℚ) / (SScale : ℚ) : ℚ) : ℝ) := fun m => by
      push_cast
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
          (by positivity)))
    exact hsucc.trans ((meanRunR_mono (law β y p) hnn_in hM_out hih).trans hstep)

private theorem foreignHalfWindow_remSet_empty {ms : List Mark} {own : Nat} {b : Fin 2}
    (hw : ForeignHalfWindow ms own b) :
    remSet own b (Finset.range (32 * 2 ^ 38)) ms = ∅ := by
  have hmem : ∀ (U : Finset Nat) (xs : List Mark) (L : Nat),
      L ∈ remSet own b U xs ↔ L ∈ U ∧ ∀ m ∈ xs, L ∉ hitSet own b m := by
    intro U xs
    induction xs generalizing U with
    | nil => intro L; simp [remSet]
    | cons m rest ih =>
      intro L
      simp only [remSet, ih, Finset.mem_sdiff, List.mem_cons, forall_eq_or_imp]
      tauto
  ext L
  simp only [Finset.notMem_empty, iff_false, hmem, not_and, not_forall, Classical.not_not]
  intro hL
  set start := 64 * own + 32 * (1 - b.val)
  set fms := foreignMarks own ms
  set H := ofListTape fms
  have hx : L / 2 ^ 38 < 32 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))]; exact Finset.mem_range.mp hL
  have hl : 32 * (1 - b.val) + L / 2 ^ 38 < 64 := by have := b.isLt; omega
  have hR := hw ⟨32 * (1 - b.val) + L / 2 ^ 38, hl⟩ (by dsimp only; omega)
  have hR' : Partition.R H 38 0 ((2 ^ 0 * start + L / 2 ^ 38) % 2053) := by
    simp only [Nat.pow_zero, Nat.one_mul]; unfold start; rw [Nat.add_assoc]; exact hR
  obtain ⟨j, hj⟩ := raw_implies_some_markHits H start 38 0 (L / 2 ^ 38) rfl hR' L rfl
  have hm_fms : H j ∈ fms := List.get_mem fms j
  have hm_ms : H j ∈ ms := (List.mem_filter.mp hm_fms).1
  have hne : (H j).owner ≠ own := of_decide_eq_true (List.mem_filter.mp hm_fms).2
  refine ⟨H j, hm_ms, ?_⟩
  unfold hitSet; rw [if_neg hne]
  exact Finset.mem_filter.mpr ⟨hL, hj⟩

private theorem listMean_law_foreignHalfWindow_super_le (β : Books) (y : Target) (p : Position)
    (hk : classOfPos p = 1 ∨ classOfPos p = 2) {own : Nat} (hown : own < owners p) (b : Fin 2)
    {q : Nat} (hq : q ≤ QMax) (hqpos : 0 < q) :
    (((listMean (law β y p) q).run (fun ms => Tail.ind (ForeignHalfWindow ms own b)) : ℚ) : ℝ) ≤
      ((superOut (superState (owners p) (envBound (classOfPos p)) q).1
        (superState (owners p) (envBound (classOfPos p)) q).2 : Nat) : ℝ) / (BScale : ℝ) := by
  have hBpos : (0 : ℝ) < (BScale : ℝ) := by exact_mod_cast BScale_pos
  have hSpos : (0 : ℝ) < (SScale : ℝ) := by exact_mod_cast SScale_pos
  have hle1 : (((listMean (law β y p) q).run (fun ms => Tail.ind (ForeignHalfWindow ms own b)) : ℚ) : ℝ) ≤ 1 := by
    exact_mod_cast listMean_ind_le_one (law β y p) q (fun ms => ForeignHalfWindow ms own b)
  set st := superState (owners p) (envBound (classOfPos p)) q
  have hind : ∀ ms : List Mark,
      ((Tail.ind (ForeignHalfWindow ms own b) : ℚ) : ℝ) ≤
        Real.exp (-((75 * LScale : Nat) : ℝ) / (LScale : ℝ) *
          (((remSet own b (Finset.range (32 * 2 ^ 38)) ms).card : ℝ) / ((32 * 2 ^ 38 : Nat) : ℝ))) := by
    intro ms
    by_cases hw : ForeignHalfWindow ms own b
    · rw [show Tail.ind (ForeignHalfWindow ms own b) = 1 from if_pos hw, Rat.cast_one,
        foreignHalfWindow_remSet_empty hw, Finset.card_empty, Nat.cast_zero, zero_div, mul_zero, Real.exp_zero]
    · rw [show Tail.ind (ForeignHalfWindow ms own b) = 0 from if_neg hw, Rat.cast_zero]
      exact (Real.exp_pos _).le
  have hsup := super_induction β y p hk hown b q hq (Finset.range (32 * 2 ^ 38)) (Finset.Subset.refl _)
  dsimp only at hsup
  rw [Finset.card_range, div_self (by positivity : ((32 * 2 ^ 38 : Nat) : ℝ) ≠ 0), mul_one] at hsup
  have hbound : (((listMean (law β y p) q).run (fun ms => Tail.ind (ForeignHalfWindow ms own b)) : ℚ) : ℝ) ≤
      ((st.1 : ℝ) / (SScale : ℝ)) * Real.exp (-((st.2 : ℝ) / (LScale : ℝ))) := by
    have hind_nnQ : ∀ ms : List Mark, (0 : ℚ) ≤ Tail.ind (ForeignHalfWindow ms own b) := fun _ => by
      unfold Tail.ind; split <;> decide
    rw [← meanRunR_cast (listMean (law β y p) q) hind_nnQ]
    exact (meanRunR_mono (listMean (law β y p) q) (fun ms => by exact_mod_cast hind_nnQ ms) (M := 1)
      (fun ms => by
        rw [Rat.cast_one]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
          (by positivity)))
      hind).trans hsup
  have hexp := exp_neg_le_expNegUp (xn := st.2) (xd := LScale) LScale_pos
  have hbound2 : (((listMean (law β y p) q).run (fun ms => Tail.ind (ForeignHalfWindow ms own b)) : ℚ) : ℝ) ≤
      (((st.1 * expNegUp st.2 LScale * BScale + SScale * SScale - 1) / (SScale * SScale) : Nat) : ℝ) / (BScale : ℝ) := by
    have h1 := hbound.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
    have hceil := ceil_div_ge_real (a := st.1 * expNegUp st.2 LScale * BScale) (b := SScale * SScale) (Nat.mul_pos SScale_pos SScale_pos)
    have heq : ((st.1 : ℝ) / (SScale : ℝ)) * ((expNegUp st.2 LScale : ℝ) / (SScale : ℝ)) =
        (((st.1 * expNegUp st.2 LScale * BScale : Nat) : ℝ) / ((SScale * SScale : Nat) : ℝ)) / (BScale : ℝ) := by
      push_cast; field_simp [hSpos.ne', hBpos.ne']
    rw [heq] at h1
    exact h1.trans (div_le_div_of_nonneg_right hceil hBpos.le)
  unfold superOut
  by_cases hmin : BScale ≤ (st.1 * expNegUp st.2 LScale * BScale + SScale * SScale - 1) / (SScale * SScale)
  · rw [min_eq_left hmin, div_self hBpos.ne']; exact hle1
  · rw [min_eq_right (le_of_not_ge hmin)]; exact hbound2

end

private theorem listMean_law_foreignHalfAt_super_le (β : Books) (y : Target) (p : Position)
    (hk : classOfPos p = 1 ∨ classOfPos p = 2) {q : Nat} (hq : q ≤ QMax) (hqpos : 0 < q) :
    let k := classOfPos p
    let sOuts := if k = 1 then superOuts32 else superOuts64
    (((listMean (law β y p) q).run (fun ms => Tail.ind (ForeignHalfAt (owners p) ms)) : ℚ) : ℝ) ≤
      ((min BScale (2 * ownerVal k * sOuts.getD q 0) : Nat) : ℝ) / (BScale : ℝ) := by
  intro k sOuts
  have hBpos : (0 : ℝ) < (BScale : ℝ) := by exact_mod_cast BScale_pos
  have hle1 : (((listMean (law β y p) q).run (fun ms => Tail.ind (ForeignHalfAt (owners p) ms)) : ℚ) : ℝ) ≤ 1 := by
    exact_mod_cast listMean_ind_le_one (law β y p) q (ForeignHalfAt (owners p))
  have hget : sOuts.getD q 0 =
      superOut (superState (owners p) (envBound k) q).1 (superState (owners p) (envBound k) q).2 := by
    have hown_eq := (ownerVal_classOfPos p).symm
    rcases hk with h1 | h2
    · have hs : sOuts = superOuts32 := by simp [sOuts, k, h1]
      rw [hs, ← runSuper32_eq, runSuper_getD 32 (envBound 1) QMax q hq, if_neg hqpos.ne']
      rw [h1] at hown_eq; simp only [k, h1, hown_eq]; rfl
    · have hs : sOuts = superOuts64 := by simp [sOuts, k, h2]
      rw [hs, ← runSuper64_eq, runSuper_getD 64 (envBound 2) QMax q hq, if_neg hqpos.ne']
      rw [h2] at hown_eq; simp only [k, h2, hown_eq]; rfl
  have hunion : (((listMean (law β y p) q).run (fun ms => Tail.ind (ForeignHalfAt (owners p) ms)) : ℚ) : ℝ) ≤
      ((2 * ownerVal k * sOuts.getD q 0 : Nat) : ℝ) / (BScale : ℝ) := by
    have hpt : ∀ ms : List Mark,
        Tail.ind (ForeignHalfAt (owners p) ms) ≤
          ∑ ob : Fin (owners p) × Fin 2, Tail.ind (ForeignHalfWindow ms ob.1.val ob.2) := by
      intro ms
      have hnn : ∀ ob ∈ (Finset.univ : Finset (Fin (owners p) × Fin 2)),
          (0 : ℚ) ≤ Tail.ind (ForeignHalfWindow ms ob.1.val ob.2) :=
        fun _ _ => by unfold Tail.ind; split <;> decide
      by_cases h : ForeignHalfAt (owners p) ms
      · rcases h with ⟨own, hown, b, hw⟩
        rw [show Tail.ind (ForeignHalfAt (owners p) ms) = 1 from if_pos ⟨own, hown, b, hw⟩]
        have hs := Finset.single_le_sum hnn (Finset.mem_univ (⟨own, hown⟩, b))
        rwa [show Tail.ind (ForeignHalfWindow ms own b) = 1 from if_pos hw] at hs
      · rw [show Tail.ind (ForeignHalfAt (owners p) ms) = 0 from if_neg h]
        exact Finset.sum_nonneg hnn
    have hmean_fin : ∀ (S : Finset (Fin (owners p) × Fin 2)),
        (listMean (law β y p) q).run (fun ms => ∑ ob ∈ S, Tail.ind (ForeignHalfWindow ms ob.1.val ob.2)) =
          ∑ ob ∈ S, (listMean (law β y p) q).run (fun ms => Tail.ind (ForeignHalfWindow ms ob.1.val ob.2)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simpa using (listMean (law β y p) q).const 0
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        rw [(listMean (law β y p) q).add, ih]
    have h1 : (((listMean (law β y p) q).run (fun ms => Tail.ind (ForeignHalfAt (owners p) ms)) : ℚ) : ℝ) ≤
        ∑ ob : Fin (owners p) × Fin 2,
          (((listMean (law β y p) q).run (fun ms => Tail.ind (ForeignHalfWindow ms ob.1.val ob.2)) : ℚ) : ℝ) := by
      have hq' := ((listMean (law β y p) q).mono hpt).trans (le_of_eq (hmean_fin Finset.univ))
      exact_mod_cast hq'
    refine h1.trans ?_
    have h2 : ∑ ob : Fin (owners p) × Fin 2,
        (((listMean (law β y p) q).run (fun ms => Tail.ind (ForeignHalfWindow ms ob.1.val ob.2)) : ℚ) : ℝ) ≤
        ∑ _ob : Fin (owners p) × Fin 2, ((sOuts.getD q 0 : Nat) : ℝ) / (BScale : ℝ) := by
      refine Finset.sum_le_sum fun ob _ => ?_
      rw [hget]
      exact listMean_law_foreignHalfWindow_super_le β y p hk ob.1.isLt ob.2 hq hqpos
    refine h2.trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, ownerVal_classOfPos p]
    push_cast; ring
  by_cases hmin : BScale ≤ 2 * ownerVal k * sOuts.getD q 0
  · rw [min_eq_left hmin, div_self hBpos.ne']; exact hle1
  · rw [min_eq_right (le_of_not_ge hmin)]; exact hunion

private theorem effOutsFor_getD (k : Fin 3) {q : Nat} (hq : q ≤ QMax) :
    (effOutsFor k).getD q 0 =
      match k with
      | ⟨0, _⟩ => (outsFor 0).getD q 0
      | ⟨1, _⟩ => min ((outsFor 1).getD q 0) (superOuts32.getD q 0)
      | ⟨2, _⟩ => min ((outsFor 2).getD q 0) (superOuts64.getD q 0) := by
  have hlen32 := outs32_len
  have hlen64 := outs64_len
  have hslen32 := superOuts32_len
  have hslen64 := superOuts64_len
  have hzip : ∀ (a b : List Nat) (i : Nat), i < a.length → i < b.length →
      (List.zipWith min a b).getD i 0 = min (a.getD i 0) (b.getD i 0) := by
    intro a b i ha hb
    simp [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb]
  fin_cases k
  · rfl
  · exact hzip outs32 superOuts32 q (by omega) (by omega)
  · exact hzip outs64 superOuts64 q (by omega) (by omega)

private theorem eff_class_binom_expectation_le (k : Fin 3) {Y : Nat} (hY : Y1Floor ≤ Y)
    (f : Nat → ℝ)
    (hf0 : ∀ q < 22, f q = 0)
    (hf_mid : ∀ q, 22 ≤ q → q ≤ QMax →
      f q ≤ ((min BScale (2 * ownerVal k * (effOutsFor k).getD q 0) : Nat) : ℝ) / (BScale : ℝ))
    (hf_le1 : ∀ q, f q ≤ 1) :
    ∑ q ∈ Finset.range (NPad + 1), binomPMF NPad ((slotVal k : ℝ) / (Y : ℝ)) q * f q ≤
      (effClassScaledSum k : ℝ) / ((2 ^ 120 * BScale : Nat) : ℝ) := by
  have hpart : Finset.range (NPad + 1) = Finset.range (QMax + 1) ∪ Finset.Icc (QMax + 1) NPad := by
    have hqn : QMax < NPad := by decide
    ext q; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.range (QMax + 1)) (Finset.Icc (QMax + 1) NPad) := by
    rw [Finset.disjoint_left]; intro q h1 h2; simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
  have hpmf_nn : ∀ q, 0 ≤ binomPMF NPad ((slotVal k : ℝ) / (Y : ℝ)) q := fun q => by
    unfold binomPMF
    have hY1_pos : (0 : ℝ) < (Y1Floor : ℝ) := by unfold Y1Floor; positivity
    have hY_pos : (0 : ℝ) < (Y : ℝ) := lt_of_lt_of_le hY1_pos (by exact_mod_cast hY)
    have ha_le : (slotVal k : ℝ) ≤ (Y : ℝ) := by
      have ha_nat : slotVal k ≤ Y1Floor := by fin_cases k <;> decide
      exact (by exact_mod_cast ha_nat : (slotVal k : ℝ) ≤ (Y1Floor : ℝ)).trans (by exact_mod_cast hY)
    have h1 : 0 ≤ 1 - (slotVal k : ℝ) / (Y : ℝ) := sub_nonneg.mpr ((div_le_one hY_pos).mpr ha_le)
    positivity
  rw [hpart, Finset.sum_union hdisj]
  have hhead : ∑ q ∈ Finset.range (QMax + 1), binomPMF NPad ((slotVal k : ℝ) / (Y : ℝ)) q * f q ≤
      ((∑ q ∈ Finset.range (QMax + 1),
          if 22 ≤ q then (pmfWFor k).getD q 0 * min BScale (2 * ownerVal k * (effOutsFor k).getD q 0) else 0 : Nat) : ℝ) /
        ((2 ^ 120 * BScale : Nat) : ℝ) := by
    rw [Nat.cast_sum]
    conv_rhs => rw [div_eq_mul_inv, Finset.sum_mul]
    simp_rw [← div_eq_mul_inv]
    refine Finset.sum_le_sum fun q hq => ?_
    have hqle : q ≤ QMax := by rw [Finset.mem_range] at hq; omega
    by_cases h22 : 22 ≤ q
    · rw [if_pos h22]
      have h1 := binom_le_pmfW k hY h22 hqle
      have h2 := hf_mid q h22 hqle
      have hprod : binomPMF NPad ((slotVal k : ℝ) / (Y : ℝ)) q * f q ≤
          (((pmfWFor k).getD q 0 : ℝ) / (2 : ℝ) ^ 120) *
            (((min BScale (2 * ownerVal k * (effOutsFor k).getD q 0) : Nat) : ℝ) / (BScale : ℝ)) := by
        by_cases hfn : 0 ≤ f q
        · exact mul_le_mul h1 h2 hfn (by positivity)
        · exact (mul_nonpos_of_nonneg_of_nonpos (hpmf_nn q) (le_of_not_ge hfn)).trans (by positivity)
      refine hprod.trans (le_of_eq ?_); push_cast; ring
    · rw [if_neg h22, hf0 q (Nat.lt_of_not_ge h22), mul_zero, Nat.cast_zero, zero_div]
  have htail : ∑ q ∈ Finset.Icc (QMax + 1) NPad, binomPMF NPad ((slotVal k : ℝ) / (Y : ℝ)) q * f q ≤
      ((tailWFor k * BScale : Nat) : ℝ) / ((2 ^ 120 * BScale : Nat) : ℝ) := by
    have h1 : ∑ q ∈ Finset.Icc (QMax + 1) NPad, binomPMF NPad ((slotVal k : ℝ) / (Y : ℝ)) q * f q ≤
        ∑ q ∈ Finset.Icc (QMax + 1) NPad, binomPMF NPad ((slotVal k : ℝ) / (Y : ℝ)) q :=
      Finset.sum_le_sum fun q _ => mul_le_of_le_one_right (hpmf_nn q) (hf_le1 q)
    refine (h1.trans (binom_tail_le_tailW k hY)).trans (le_of_eq ?_)
    have hBne : (BScale : ℝ) ≠ 0 := by exact (by exact_mod_cast BScale_pos : (0 : ℝ) < (BScale : ℝ)).ne'
    rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ hBne, Nat.cast_pow, Nat.cast_ofNat]
  have hws_len := pmfWFor_len k
  have hos_len := effOutsFor_len k
  have hgo : ∀ (u : Nat) (ws os : List Nat) (q0 acc : Nat), ws.length = os.length →
      classScaledSumGo u q0 acc ws os =
        acc + ∑ j ∈ Finset.range ws.length,
          if 22 ≤ q0 + j then ws.getD j 0 * min BScale (2 * u * os.getD j 0) else 0 := by
    intro u ws
    induction ws with
    | nil => intro os q0 acc hlen; cases os with | nil => simp [classScaledSumGo] | cons _ _ => simp at hlen
    | cons w ws ih =>
      intro os q0 acc hlen
      cases os with
      | nil => simp at hlen
      | cons o os =>
        simp only [classScaledSumGo, List.length_cons] at hlen ⊢
        rw [ih os (q0 + 1) _ (by omega), Finset.sum_range_succ']
        have hsh : ∑ j ∈ Finset.range ws.length,
            (if 22 ≤ q0 + 1 + j then ws.getD j 0 * min BScale (2 * u * os.getD j 0) else 0) =
            ∑ j ∈ Finset.range ws.length,
            (if 22 ≤ q0 + (j + 1) then ws.getD j 0 * min BScale (2 * u * os.getD j 0) else 0) :=
          Finset.sum_congr rfl fun j _ => by rw [show q0 + 1 + j = q0 + (j + 1) by omega]
        rw [hsh]; split_ifs <;> simp <;> omega
  have hcs : effClassScaledSum k =
      (∑ q ∈ Finset.range (QMax + 1),
        if 22 ≤ q then (pmfWFor k).getD q 0 * min BScale (2 * ownerVal k * (effOutsFor k).getD q 0) else 0) +
      tailWFor k * BScale := by
    unfold effClassScaledSum
    rw [hgo (ownerVal k) (pmfWFor k) (effOutsFor k) 0 0 (hws_len.trans hos_len.symm), hws_len, Nat.zero_add]
    simp only [Nat.zero_add]
  refine (add_le_add hhead htail).trans (le_of_eq ?_)
  rw [← add_div, ← Nat.cast_add, ← hcs]

theorem listMean_law_foreignHalfAt_eff_le (β : Books) (y : Target) (p : Position) (q : Nat) :
    let k := classOfPos p
    (((listMean (law β y p) q).run (fun ms => Tail.ind (ForeignHalfAt (owners p) ms)) : ℚ) : ℝ) ≤
      if q < 22 then 0
      else if q ≤ QMax then
        ((min BScale (2 * ownerVal k * (effOutsFor k).getD q 0) : Nat) : ℝ) / (BScale : ℝ)
      else 1 := by
  intro k
  have hbase := listMean_law_foreignHalfAt_le β y p q
  dsimp only at hbase
  by_cases h22 : q < 22
  · rw [if_pos h22] at hbase ⊢; exact hbase
  · rw [if_neg h22] at hbase ⊢
    by_cases hq : q ≤ QMax
    · rw [if_pos hq] at hbase ⊢
      have heff := effOutsFor_getD k hq
      have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by
        rcases k with ⟨kv, hkv⟩
        interval_cases kv
        · exact .inl rfl
        · exact .inr (.inl rfl)
        · exact .inr (.inr rfl)
      rcases hcases with hk0 | hk1 | hk2
      · rw [heff, hk0]; dsimp only; rw [show classOfPos p = 0 from hk0] at hbase; exact hbase
      · have hsup := listMean_law_foreignHalfAt_super_le β y p (.inl hk1) hq (by omega)
        dsimp only at hsup
        rw [show classOfPos p = 1 from hk1] at hbase hsup
        rw [if_pos rfl] at hsup
        rw [heff, show k = 1 from hk1]
        dsimp only
        by_cases hle : (outsFor 1).getD q 0 ≤ superOuts32.getD q 0
        · rw [min_eq_left hle]; exact hbase
        · rw [min_eq_right (le_of_not_ge hle)]; exact hsup
      · have hsup := listMean_law_foreignHalfAt_super_le β y p (.inr hk2) hq (by omega)
        dsimp only at hsup
        rw [show classOfPos p = 2 from hk2] at hbase hsup
        rw [if_neg (by decide : (2 : Fin 3) ≠ 1)] at hsup
        rw [heff, show k = 2 from hk2]
        dsimp only
        by_cases hle : (outsFor 2).getD q 0 ≤ superOuts64.getD q 0
        · rw [min_eq_left hle]; exact hbase
        · rw [min_eq_right (le_of_not_ge hle)]; exact hsup
    · rw [if_neg hq] at hbase ⊢; exact hbase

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
       (effClassScaledSum (classOfPos E[i]) : ℝ) / ((2 ^ 120 * BScale : Nat) : ℝ):=by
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
   refine eff_class_binom_expectation_le (classOfPos E[i]) hY1
     (fun q=>(((listMean (law β y E[i]) q).run (fun ms=>Tail.ind (ForeignHalfAt (owners E[i]) ms)) : ℚ) : ℝ))
     (fun q hq => ?_) (fun q h22 hq => ?_) (fun q => ?_)
   · have hle:=listMean_law_foreignHalfAt_eff_le β y E[i] q
     dsimp only at hle
     rw [if_pos hq] at hle
     have hnn : (0 : ℝ) ≤ (((listMean (law β y E[i]) q).run (fun ms=>Tail.ind (ForeignHalfAt (owners E[i]) ms)) : ℚ) : ℝ):=by
       exact_mod_cast DetachedPrices.q_nonneg (listMean (law β y E[i]) q) (fun ms=>by unfold Tail.ind; split <;> decide)
     exact le_antisymm hle hnn
   · have hle:=listMean_law_foreignHalfAt_eff_le β y E[i] q
     dsimp only at hle
     rw [if_neg (Nat.not_lt.mpr h22),if_pos hq] at hle
     exact hle
   · exact_mod_cast listMean_ind_le_one (law β y E[i]) q (ForeignHalfAt (owners E[i]))
 have hsum_le : ∑ i : Fin E.length,
     (((multiTapeMean β y E hpos N).run
       (fun τ => Tail.ind (ForeignHalfAt (owners E[i]) (extractAt i τ))) : ℚ) : ℝ) ≤
     ∑ i : Fin E.length,(effClassScaledSum (classOfPos E[i]) : ℝ) / ((2 ^ 120 * BScale : Nat) : ℝ) :=
   Finset.sum_le_sum fun i _=>hterm i
 refine hsum_le.trans ?_
 have hgroup : ∑ i : Fin E.length,
     (effClassScaledSum (classOfPos E[i]) : ℝ) / ((2 ^ 120 * BScale : Nat) : ℝ) =
     (((Finset.univ.filter (fun i : Fin E.length=>Tail.stratum E[i] = .u16)).card : ℝ) *
         (effClassScaledSum 0 : ℝ) +
      ((Finset.univ.filter (fun i : Fin E.length=>Tail.stratum E[i] = .u32)).card : ℝ) *
         (effClassScaledSum 1 : ℝ) +
      ((Finset.univ.filter (fun i : Fin E.length=>Tail.stratum E[i] = .u64)).card : ℝ) *
         (effClassScaledSum 2 : ℝ)) / ((2 ^ 120 * BScale : Nat) : ℝ):=by
   rw [← Finset.sum_div]
   congr 1
   have hpt_split : ∀ i : Fin E.length,
       (effClassScaledSum (classOfPos E[i]) : ℝ) =
         (if Tail.stratum E[i] = .u16 then (effClassScaledSum 0 : ℝ) else 0) +
         (if Tail.stratum E[i] = .u32 then (effClassScaledSum 1 : ℝ) else 0) +
         (if Tail.stratum E[i] = .u64 then (effClassScaledSum 2 : ℝ) else 0):=by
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
 have hnum_le : ((Finset.univ.filter (fun i : Fin E.length=>Tail.stratum E[i] = .u16)).card : ℝ) * (effClassScaledSum 0 : ℝ) +
     ((Finset.univ.filter (fun i : Fin E.length=>Tail.stratum E[i] = .u32)).card : ℝ) * (effClassScaledSum 1 : ℝ) +
     ((Finset.univ.filter (fun i : Fin E.length=>Tail.stratum E[i] = .u64)).card : ℝ) * (effClassScaledSum 2 : ℝ) ≤
     (effTotalScaledHalf : ℝ):=by
   have hdef : effTotalScaledHalf=posCount 0 * effClassScaledSum 0 + posCount 1 * effClassScaledSum 1 +
       posCount 2 * effClassScaledSum 2:=by unfold effTotalScaledHalf; rfl
   rw [hdef,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
   exact add_le_add
     (add_le_add
       (mul_le_mul_of_nonneg_right (by exact_mod_cast hc0) (Nat.cast_nonneg _))
       (mul_le_mul_of_nonneg_right (by exact_mod_cast hc1) (Nat.cast_nonneg _)))
     (mul_le_mul_of_nonneg_right (by exact_mod_cast hc2) (Nat.cast_nonneg _))
 have hden_pos : (0 : ℝ) < ((2 ^ 120 * BScale : Nat) : ℝ):=by
   have h0 : 0 < 2 ^ 120 * BScale:=Nat.mul_pos (by positivity) (by decide)
   exact_mod_cast h0
 have hq_le : (effTotalScaledHalf : ℝ) / ((2 ^ 120 * BScale : Nat) : ℝ) ≤ (A156.Frozen.foreignHalf : ℝ):=by
   have hQ:=effTotalScaledHalf_le_foreignHalf
   have hQ' : (((effTotalScaledHalf : ℚ) / ((2 : ℚ) ^ 120 * (BScale : ℚ)) : ℚ) : ℝ) ≤ (A156.Frozen.foreignHalf : ℝ) := by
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
    a156Strike * 3371 + charge Q halfRateWithWeak ≤ charge Q Frozen.hit:=by
  obtain ⟨hh,hr,e⟩:=rate_facts
  have hpos_s : (0 : ℚ) ≤ A156.Frozen.strike:=parts_positive.1.le
  have hrem_nn : (0 : ℚ) ≤ rootRate - A156.Frozen.strike / (2 : ℚ) ^ 24:=by
    have hlat:=paid_after_switch_with_weak
    unfold rootRate
    have h1 : (8755824 : ℚ) * (A156.Frozen.strike / (2 : ℚ) ^ 24) ≤
        (8755824 : ℚ) * (A156.Frozen.strike * A156.Frozen.foreignRoot):=by
      have h0 : (0 : ℚ) ≤ (3371 : ℚ) * A156.Frozen.strike:=by positivity
      linarith
    have h2 : A156.Frozen.strike / (2 : ℚ) ^ 24 ≤ A156.Frozen.strike * A156.Frozen.foreignRoot :=
      le_of_mul_le_mul_left h1 (by norm_num)
    linarith
  have hcost : (3371 : ℚ) * A156.Frozen.strike ≤
      (8755824 : ℚ) * (rootRate - A156.Frozen.strike / (2 : ℚ) ^ 24):=by
    have hlat:=paid_after_switch_with_weak
    unfold rootRate; linarith
  have hunits:=fee_units Q 3371 8755824 (rootRate - A156.Frozen.strike / (2 : ℚ) ^ 24) hrem_nn h hcost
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
     · have hk' : 8755824 ≤ Q:=k
       rw [if_pos k,if_pos k,if_pos hk']
       exact paid_after_switch_sheetHalf (Q:=Q) k
     · have hk' : ¬ 8755824 ≤ Q:=k
       rw [if_neg k,if_neg k,if_neg hk',add_zero]
       exact le_add_self
   · simp only [ifWorking,hw,if_false,zero_add,sheetHalf,PositiveSheet,hs,hpos,and_self,if_true]
     by_cases k : canHalf Q
     · have hk' : 8755824 ≤ Q:=k
       rw [if_pos k,if_pos hk']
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
   have hcan : canHalf Q:=le_trans (by decide : 8755824 ≤ 8755824) hbig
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
   have hcan : canHalf Q:=le_trans (by decide : 8755824 ≤ 8755824) hbig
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

