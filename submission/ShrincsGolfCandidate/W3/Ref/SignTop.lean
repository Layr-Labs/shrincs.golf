import ShrincsGolfCandidate.W3.Ref.SignPre
import ShrincsGolfCandidate.W3.Ref.SignCpors
import ShrincsGolfCandidate.W3.Ref.SignHtDriver

/-!
# Wave 3 (`B2`, `S = 3,939 B`) Sign Top-Level Refinement & Universal Termination (`SignTop`)

Composes:
1. `W3.Ref.SignPre` (`idx 0..176`: `hashR`, `hmsgGrind`, early fail, `blkSignCporsOk`),
2. `W3.Ref.SignCpors` (`idx 177..213`: `octCntZero`, `procCporsTree`, `octEmit`, `octPad`, `htInit`),
3. `W3.Ref.SignHtDriver` (`idx 213..275`: 5-layer hypertree `(9, 9, 9, 8, 8)`, wire encoding, halts)

to prove:
* `sign_refines : RefinesSign sub hs`
* `sign_cycles_lt : ∀ H inp, (evalWithAnswerFn H (sub.run .sign inp)).cycles < CYCLE_LIMIT`
-/

namespace ShrincsGolfCandidate.W3.Ref.SignTop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.W3.Spec
open ShrincsGolfCandidate.W3.Asm
open ShrincsGolfCandidate.W3.Prog.Sign
open ShrincsGolfCandidate.W3.Ref.KeygenBlocks
open ShrincsGolfCandidate.W3.Ref.SignBlocks
open ShrincsGolfCandidate.W3.Ref.SignPre
open ShrincsGolfCandidate.W3.Ref.SignCpors
open ShrincsGolfCandidate.W3.Ref.SignHtDriver

/-! ### 1. Exact step & cycle ceilings (`< CYCLE_LIMIT = 2^36`) -/

def S_SIGN_TOTAL : Nat := S_SIGN_PRE_MAX + S_SIGN_CPORS_MAX + S_HT_SIGN_MAX
def C_SIGN_TOTAL : Nat := C_SIGN_PRE_MAX + C_SIGN_CPORS_MAX + C_HT_SIGN_MAX

theorem sign_steps_le_limit : S_SIGN_TOTAL ≤ CYCLE_LIMIT := by decide
theorem sign_cycles_lt_limit : C_SIGN_TOTAL < CYCLE_LIMIT := by decide

/-! ### 2. Combined refinement & universal cycle bound -/

private theorem sign_run_combined (sub : Submission) (hs : sub.sizes = Spec.W3_SIZES)
    (hl : sub.layout = W3_LAYOUT) (himg : sub.image .sign = signImage)
    (sk : SecretKey) (msg : Message) :
    (fun r => (⟨r.output.map (cast (congrArg (Output · .sign) hs)), r.compressions⟩,
               decide (r.cycles < CYCLE_LIMIT))) <$>
      sub.run .sign (sk, msg) =
      (fun tr : TraceResult (Bytes SIG_BYTES) => (tr, true)) <$> signTrace sk msg := by
  rcases sub with ⟨sizes, layout, image⟩
  dsimp only at hs hl himg
  subst hs
  subst hl
  have hst0 := initialState_sign_loaded ⟨Spec.W3_SIZES, W3_LAYOUT, image⟩ rfl himg sk msg
  dsimp only at hst0
  set st0 := initialState ⟨Spec.W3_SIZES, W3_LAYOUT, image⟩ .sign (sk, msg)
  unfold Submission.run
  dsimp only
  rw [himg]
  let k : Execution → TraceResult (Bytes SIG_BYTES) × Bool := fun exec =>
    (⟨if exec.exit = .success then
        some (readOutput Spec.W3_SIZES W3_LAYOUT .sign exec.state)
      else none,
      exec.compressions⟩,
     decide (exec.cycles < CYCLE_LIMIT))
  trans (k <$> Riscv.execute signImage CYCLE_LIMIT st0)
  · rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp, bind_assoc]
    refine bind_congr fun exec => ?_
    simp only [pure_bind, k, Function.comp_def]
    congr 1
    exact Prod.ext (by cases exec.exit <;> rfl) rfl
  have hsteps := sign_steps_le_limit
  have hcyc_lim := sign_cycles_lt_limit
  unfold S_SIGN_TOTAL at hsteps
  unfold C_SIGN_TOTAL at hcyc_lim
  let fuel0 := CYCLE_LIMIT - S_SIGN_PRE_MAX
  rw [show CYCLE_LIMIT = fuel0 + S_SIGN_PRE_MAX by dsimp only [fuel0]; omega]
  have hmain := exec_signPre sk msg st0 fuel0 k
    (fun trials => pure (⟨none, R_COMPRESSIONS + trials⟩, true))
    (fun rlo rhi ctr d trials =>
      cpSign (hmsgPos d) (cpSorted d) sk >>= fun cpRes =>
        htSign sk (hmsgPos d) cpRes.1 >>= fun res =>
          match res.1 with
          | none => pure (⟨none, R_COMPRESSIONS + trials + CP_SIGN_COMPRESSIONS + res.2⟩, true)
          | some htSig =>
              pure (⟨some (encodeSig ⟨rlo, cpRes.2, htSig, rhcOf rhi ctr⟩),
                     R_COMPRESSIONS + trials + CP_SIGN_COMPRESSIONS + res.2⟩, true))
    hst0.1 hst0.2.1 hst0.2.2.1 hst0.2.2.2
    (fun stF trials cyc hcyc => by
      congr 1
      dsimp only [k]
      simp only [reduceCtorEq, ↓reduceIte]
      exact Prod.ext rfl (decide_eq_true (by omega)))
    (fun rlo rhi ctr d trials sP fuelP cycP hfuelP hcycP _hctr_lt hacc
        hP_pc hP_sp hP_gp hP_s11 hP_s10 hP_t0 hP_t1
        hP_sk hP_rlo0 hP_rlo1 hP_rhc hP_pos hP_kp hP_sort => by
      refine exec_signCpors sk rlo (rhcOf rhi ctr) d hacc sP fuelP
        (fun exec => k (exec.charge cycP (R_COMPRESSIONS + trials))) _
        (by dsimp only [fuel0] at hfuelP; omega)
        hP_pc (by rw [hP_sp]; decide) (by rw [hP_sp]; decide) (by rw [hP_sp]; decide)
        hP_gp hP_s11 hP_s10 hP_t0 hP_t1 hP_sk hP_rlo0 hP_rlo1 hP_rhc hP_pos hP_kp hP_sort ?_
      intro cpRoot cpSig sC stepsC cycC hstC hcycC
        hC_pc hC_sp hC_gp hC_s11 hC_s4 hC_s7 hC_s8 hC_s9 hC_sk hC_mr0 hC_mr1 hC_rhc hC_pre
      have hfuel_ht : fuelP - stepsC = (fuelP - stepsC - S_HT_SIGN_MAX) + S_HT_SIGN_MAX := by
        dsimp only [fuel0] at hfuelP; omega
      rw [hfuel_ht]
      let f : Option HtSig × Nat → TraceResult (Bytes SIG_BYTES) × Bool := fun res =>
        match res.1 with
        | none => (⟨none, R_COMPRESSIONS + trials + CP_SIGN_COMPRESSIONS + res.2⟩, true)
        | some htSig =>
            (⟨some (encodeSig ⟨rlo, cpSig, htSig, rhcOf rhi ctr⟩),
              R_COMPRESSIONS + trials + CP_SIGN_COMPRESSIONS + res.2⟩, true)
      have hrhs_f :
          (htSign sk (hmsgPos d) cpRoot >>= fun res =>
            match res.1 with
            | none => pure (⟨none, R_COMPRESSIONS + trials + CP_SIGN_COMPRESSIONS + res.2⟩, true)
            | some htSig =>
                pure (⟨some (encodeSig ⟨rlo, cpSig, htSig, rhcOf rhi ctr⟩),
                       R_COMPRESSIONS + trials + CP_SIGN_COMPRESSIONS + res.2⟩, true)) =
          f <$> htSign sk (hmsgPos d) cpRoot := by
        rw [map_eq_bind_pure_comp]
        refine bind_congr fun res => ?_
        rcases res with ⟨o, c⟩
        cases o <;> rfl
      rw [hrhs_f]
      have hch_pre :
          (fun exec : Execution => k ((exec.charge cycC CP_SIGN_COMPRESSIONS).charge cycP (R_COMPRESSIONS + trials))) =
          (fun exec : Execution => k (exec.charge (cycP + cycC) (R_COMPRESSIONS + trials + CP_SIGN_COMPRESSIONS))) := by
        funext exec; congr 1; simp only [Execution.charge]; congr 1 <;> omega
      rw [hch_pre]
      exact exec_htSign_and_halt sk (hmsgPos d) cpRoot (rhcOf rhi ctr) sC (fuelP - stepsC - S_HT_SIGN_MAX)
        (fun exec => k (exec.charge (cycP + cycC) (R_COMPRESSIONS + trials + CP_SIGN_COMPRESSIONS)))
        f hC_pc (by rw [hC_sp, hP_sp]; decide) (by rw [hC_sp, hP_sp]; decide) (by rw [hC_sp, hP_sp]; decide)
        hC_gp hC_s11 hC_s4 hC_s7 hC_s8 hC_s9 hC_sk hC_mr0 hC_mr1 hC_rhc
        (fun comp exec hexit hcyc hcomp => by
          dsimp only [k, f, Execution.charge]
          rw [hexit, hcomp]
          simp only [reduceCtorEq, ↓reduceIte]
          exact Prod.ext rfl (decide_eq_true (by omega)))
        (fun htSig comp exec hexit hcyc hcomp hhtNodes htailWords hpreKeep => by
          dsimp only [k, f, Execution.charge]
          rw [hexit, hcomp]
          simp only [↓reduceIte]
          refine Prod.ext ?_ (decide_eq_true (by omega))
          have hbuf : readOutput Spec.W3_SIZES W3_LAYOUT .sign exec.state =
              encodeSig ⟨rlo, cpSig, htSig, rhcOf rhi ctr⟩ := by
            unfold readOutput
            dsimp only [W3_LAYOUT, Spec.W3_SIZES]
            have hpreEnd : PreSigWordsLoaded rlo cpSig exec.state := by
              refine ⟨(hpreKeep 0x0080#64 (by decide)).trans hC_pre.1,
                      (hpreKeep 0x0088#64 (by decide)).trans hC_pre.2.1,
                      fun j => ⟨(hpreKeep _ (by
                        unfold ADDR_SIGNATURE OFF_CP_CHAIN OFF_HT_L0
                        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := j.isLt; omega)]; have := j.isLt; omega)).trans (hC_pre.2.2.1 j).1,
                                (hpreKeep _ (by
                        unfold ADDR_SIGNATURE OFF_CP_CHAIN OFF_HT_L0
                        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := j.isLt; omega)]; have := j.isLt; omega)).trans (hC_pre.2.2.1 j).2⟩,
                      fun i => ⟨(hpreKeep _ (by
                        unfold ADDR_SIGNATURE OFF_CP_OCT OFF_HT_L0
                        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; omega)]; have := i.isLt; omega)).trans (hC_pre.2.2.2 i).1,
                                (hpreKeep _ (by
                        unfold ADDR_SIGNATURE OFF_CP_OCT OFF_HT_L0
                        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; omega)]; have := i.isLt; omega)).trans (hC_pre.2.2.2 i).2⟩⟩
            exact readBuffer_encodeSig rlo cpSig htSig (rhcOf rhi ctr) exec.state hpreEnd hhtNodes htailWords
          rw [hbuf]))
  refine hmain.trans ?_
  unfold signTrace
  rw [map_eq_bind_pure_comp, bind_assoc]
  refine bind_congr fun r => ?_
  rw [bind_assoc]
  refine bind_congr fun ⟨gOpt, trials⟩ => ?_
  cases gOpt with
  | none => rfl
  | some p =>
    rcases p with ⟨ctr, d⟩
    simp only [bind_assoc]
    refine bind_congr fun ⟨cpRoot, cpSig⟩ => ?_
    refine bind_congr fun ⟨htOpt, htComp⟩ => ?_
    cases htOpt <;> rfl

/-! ### 3. Frozen top-level Wave 3 Sign theorems -/

/-- **Wave 3 Sign refinement theorem (`RefinesSign`).** -/
theorem sign_refines (sub : Submission) (hs : sub.sizes = Spec.W3_SIZES)
    (hl : sub.layout = W3_LAYOUT) (himg : sub.image .sign = signImage) :
    RefinesSign sub hs := by
  intro sk msg
  have h := congrArg (Prod.fst <$> ·) (sign_run_combined sub hs hl himg sk msg)
  simp only [Functor.map_map, id_map'] at h
  exact h

/-- **Wave 3 Sign universal termination theorem (`cycles < CYCLE_LIMIT` for all oracles & inputs).** -/
theorem sign_cycles_lt (sub : Submission) (hs : sub.sizes = Spec.W3_SIZES)
    (hl : sub.layout = W3_LAYOUT) (himg : sub.image .sign = signImage)
    (H : Hash) (inp : Input sub.sizes .sign) :
    (evalWithAnswerFn H (sub.run .sign inp)).cycles < CYCLE_LIMIT := by
  rcases inp with ⟨sk, msg⟩
  have h := congrArg (fun c => (evalWithAnswerFn H c).2)
    (sign_run_combined sub hs hl himg sk msg)
  simp only [evalWithAnswerFn_map] at h
  exact of_decide_eq_true h

end ShrincsGolfCandidate.W3.Ref.SignTop

#print axioms ShrincsGolfCandidate.W3.Ref.SignTop.sign_refines
#print axioms ShrincsGolfCandidate.W3.Ref.SignTop.sign_cycles_lt
