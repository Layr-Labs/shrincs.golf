import ShrincsGolfCandidate.W2.Ref.SignPre
import ShrincsGolfCandidate.W2.Ref.SignHtDriver

/-!
# Wave 2 Sign Top-Level Refinement & Universal Termination (`W2/Ref/SignTop.lean`)

Composes `W2.Ref.SignPre` (`idx 0..150`: `hashR`, `powGrind`, 8-tree FORS, `qForsRoots`, early
halt) with `W2.Ref.SignHtDriver` (`idx 151..196`: 5-layer hypertree `(9, 9, 9, 8, 8)`, wire
encoding, `haltOk`/`haltFail`) to prove:
* `sign_refines : RefinesSign sub hs`
* `sign_cycles_lt : ∀ H inp, (evalWithAnswerFn H (sub.run .sign inp)).cycles < CYCLE_LIMIT`
-/

namespace ShrincsGolfCandidate.W2.Ref.SignTop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.W2.Spec
open ShrincsGolfCandidate.W2.Asm
open ShrincsGolfCandidate.W2.Prog.Sign
open ShrincsGolfCandidate.W2.Ref.KeygenBlocks
open ShrincsGolfCandidate.W2.Ref.SignBlocks
open ShrincsGolfCandidate.W2.Ref.SignPre
open ShrincsGolfCandidate.W2.Ref.SignHtDriver

/-! ### 1. Exact step & cycle ceilings (`< CYCLE_LIMIT = 2^36`) -/

def S_SIGN_TOTAL : Nat := S_SIGN_PRE_MAX + S_HT_SIGN_MAX
def C_SIGN_TOTAL : Nat := C_SIGN_PRE_MAX + C_HT_SIGN_MAX

theorem sign_steps_le_limit : S_SIGN_TOTAL ≤ CYCLE_LIMIT := by decide
theorem sign_cycles_lt_limit : C_SIGN_TOTAL < CYCLE_LIMIT := by decide

/-! ### 2. Prefix byte bridge (`SignPre.SigPrefixLoaded` → `SignHtDriver.PreSigBytesLoaded`) -/

theorem sigPrefixLoaded_to_preSigBytesLoaded
    {r : Bytes R_BYTES} {powCtr : Bytes POW_CTR_BYTES} {fors : ForsSig} {s : MachineState}
    (h : SigPrefixLoaded r powCtr fors s) :
    PreSigBytesLoaded r powCtr fors s := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · have haddr : BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_R + i) = 0x80#64 + BitVec.ofNat 64 i := by
      apply BitVec.eq_of_toNat_eq
      unfold ADDR_SIGNATURE OFF_R R_BYTES at *
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [haddr]
    exact h.1 i hi
  · have haddr : BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_POW_CTR + i) = 0x91#64 + BitVec.ofNat 64 i := by
      apply BitVec.eq_of_toNat_eq
      unfold ADDR_SIGNATURE OFF_POW_CTR R_BYTES POW_CTR_BYTES at *
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [haddr]
    exact h.2.1 i hi
  · have hi_lt : i < 1920 := by
      unfold FORS_BYTES FORS_K FORS_TREE_BYTES FORS_A at hi; omega
    have ht : i / 240 < 8 := by omega
    have hk : i % 240 < 240 := by omega
    have haddr : BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_FORS + i) =
        BitVec.ofNat 64 (0x95 + 240 * (i / 240)) + BitVec.ofNat 64 (i % 240) := by
      apply BitVec.eq_of_toNat_eq
      unfold ADDR_SIGNATURE OFF_FORS
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [haddr, h.2.2 ⟨i / 240, ht⟩ (i % 240) hk]
    have hcat := extractLsb'_leCatVec (fun t : Fin 8 => encodeForsTreeSig (fors t)) ⟨i / 240, ht⟩
    rw [← hcat]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp only [encodeForsSig, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, hb, decide_true,
      Bool.true_and]
    have hlt1920 : 8 * (i % 240) + b < 8 * FORS_TREE_BYTES := by
      unfold FORS_TREE_BYTES FORS_A; omega
    have heq : (i / 240) * (8 * FORS_TREE_BYTES) + (8 * (i % 240) + b) = 8 * i + b := by
      unfold FORS_TREE_BYTES FORS_A; omega
    simp [hlt1920, heq]

/-! ### 3. Combined refinement & universal cycle bound -/

private theorem sign_run_combined (sub : Submission) (hs : sub.sizes = Spec.W2_SIZES)
    (hl : sub.layout = W2_LAYOUT) (himg : sub.image .sign = signImage)
    (sk : SecretKey) (msg : Message) :
    (fun r => (⟨r.output.map (cast (congrArg (Output · .sign) hs)), r.compressions⟩,
               decide (r.cycles < CYCLE_LIMIT))) <$>
      sub.run .sign (sk, msg) =
      (fun tr : TraceResult (Bytes SIG_BYTES) => (tr, true)) <$> signTrace sk msg := by
  rcases sub with ⟨sizes, layout, image⟩
  dsimp only at hs hl himg
  subst hs
  subst hl
  have hst0 := initialState_sign_loaded ⟨Spec.W2_SIZES, W2_LAYOUT, image⟩ rfl himg sk msg
  dsimp only at hst0
  set st0 := initialState ⟨Spec.W2_SIZES, W2_LAYOUT, image⟩ .sign (sk, msg)
  unfold Submission.run
  dsimp only
  rw [himg]
  let k : Execution → TraceResult (Bytes SIG_BYTES) × Bool := fun exec =>
    (⟨if exec.exit = .success then
        some (readOutput Spec.W2_SIZES W2_LAYOUT .sign exec.state)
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
    (fun powTrials => pure (⟨none, R_COMPRESSIONS + powTrials⟩, true))
    (fun r powCtr d forsRoot forsSig powTrials =>
      htSign sk (hmsgPos d) forsRoot >>= fun res =>
        match res.1 with
        | none => pure (⟨none, R_COMPRESSIONS + powTrials + FORS_SIGN_COMPRESSIONS + res.2⟩, true)
        | some htSig =>
            pure (⟨some (encodeSig ⟨r, powCtr, forsSig, htSig⟩),
                   R_COMPRESSIONS + powTrials + FORS_SIGN_COMPRESSIONS + res.2⟩, true))
    hst0.1 hst0.2.1 hst0.2.2.1 hst0.2.2.2
    (fun stF powTrials cyc hcyc => by
      congr 1
      dsimp only [k]
      simp only [reduceCtorEq, ↓reduceIte]
      exact Prod.ext rfl (decide_eq_true (by omega)))
    (fun r powCtr d forsRoot forsSig powTrials s' fuel' cycPre hfuel' hcycPre
        hpc' hsp' hgp' hs11' hs9' hs7' hs4' hs8' hsk' hmr0' hmr1' hpref' => by
      have hfuel_ht : fuel' = (fuel' - S_HT_SIGN_MAX) + S_HT_SIGN_MAX := by
        dsimp only [fuel0] at hfuel'; omega
      rw [hfuel_ht]
      have hpreBytes : PreSigBytesLoaded r powCtr forsSig s' :=
        sigPrefixLoaded_to_preSigBytesLoaded hpref'
      let f : Option HtSig × Nat → TraceResult (Bytes SIG_BYTES) × Bool := fun res =>
        match res.1 with
        | none => (⟨none, R_COMPRESSIONS + powTrials + FORS_SIGN_COMPRESSIONS + res.2⟩, true)
        | some htSig =>
            (⟨some (encodeSig ⟨r, powCtr, forsSig, htSig⟩),
              R_COMPRESSIONS + powTrials + FORS_SIGN_COMPRESSIONS + res.2⟩, true)
      have hrhs_f :
          (htSign sk (hmsgPos d) forsRoot >>= fun res =>
            match res.1 with
            | none => pure (⟨none, R_COMPRESSIONS + powTrials + FORS_SIGN_COMPRESSIONS + res.2⟩, true)
            | some htSig =>
                pure (⟨some (encodeSig ⟨r, powCtr, forsSig, htSig⟩),
                       R_COMPRESSIONS + powTrials + FORS_SIGN_COMPRESSIONS + res.2⟩, true)) =
          f <$> htSign sk (hmsgPos d) forsRoot := by
        rw [map_eq_bind_pure_comp]
        refine bind_congr fun res => ?_
        rcases res with ⟨o, c⟩
        cases o <;> rfl
      rw [hrhs_f]
      exact exec_htSign_and_halt sk (hmsgPos d) forsRoot s' (fuel' - S_HT_SIGN_MAX)
        (fun exec => k (exec.charge cycPre (R_COMPRESSIONS + powTrials + FORS_SIGN_COMPRESSIONS)))
        f hpc' (by rw [hsp']; decide) (by rw [hsp']; decide) (by rw [hsp']; decide)
        hgp' hs11' hs4' hs7' hs8' hs9' hsk' hmr0' hmr1'
        (fun comp exec hexit hcyc hcomp => by
          dsimp only [k, f, Execution.charge]
          rw [hexit, hcomp]
          simp only [reduceCtorEq, ↓reduceIte]
          exact Prod.ext rfl (decide_eq_true (by omega)))
        (fun htSig comp exec hexit hcyc hcomp hhtBytes hpreKeep => by
          dsimp only [k, f, Execution.charge]
          rw [hexit, hcomp]
          simp only [↓reduceIte]
          refine Prod.ext ?_ (decide_eq_true (by omega))
          have hbuf : readOutput Spec.W2_SIZES W2_LAYOUT .sign exec.state =
              encodeSig ⟨r, powCtr, forsSig, htSig⟩ := by
            unfold readOutput
            dsimp only [W2_LAYOUT, Spec.W2_SIZES]
            have hpreEnd : PreSigBytesLoaded r powCtr forsSig exec.state := by
              refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
              · rw [hpreKeep _ (by
                  rw [BitVec.toNat_ofNat]
                  unfold ADDR_SIGNATURE OFF_R OFF_HT_L0 R_BYTES at *
                  rw [Nat.mod_eq_of_lt (by omega)]; omega)]
                exact hpreBytes.1 i hi
              · rw [hpreKeep _ (by
                  rw [BitVec.toNat_ofNat]
                  unfold ADDR_SIGNATURE OFF_POW_CTR OFF_HT_L0 POW_CTR_BYTES at *
                  rw [Nat.mod_eq_of_lt (by omega)]; omega)]
                exact hpreBytes.2.1 i hi
              · rw [hpreKeep _ (by
                  rw [BitVec.toNat_ofNat]
                  unfold ADDR_SIGNATURE OFF_FORS OFF_HT_L0 FORS_BYTES FORS_K FORS_TREE_BYTES FORS_A at *
                  rw [Nat.mod_eq_of_lt (by omega)]; omega)]
                exact hpreBytes.2.2 i hi
            exact readBuffer_encodeSig r powCtr forsSig htSig exec.state hpreEnd hhtBytes
          rw [hbuf]))
  refine hmain.trans ?_
  unfold signTrace
  rw [map_eq_bind_pure_comp, bind_assoc]
  refine bind_congr fun r => ?_
  rw [bind_assoc]
  refine bind_congr fun ⟨powOpt, powTrials⟩ => ?_
  cases powOpt with
  | none => rfl
  | some p =>
    rcases p with ⟨powCtr, d⟩
    simp only [bind_assoc]
    refine bind_congr fun ⟨forsRoot, forsSig⟩ => ?_
    refine bind_congr fun ⟨htOpt, htComp⟩ => ?_
    cases htOpt <;> rfl

/-! ### 4. Frozen top-level Wave 2 Sign theorems -/

/-- **Wave 2 Sign refinement theorem (`RefinesSign`).** -/
theorem sign_refines (sub : Submission) (hs : sub.sizes = Spec.W2_SIZES)
    (hl : sub.layout = W2_LAYOUT) (himg : sub.image .sign = signImage) :
    RefinesSign sub hs := by
  intro sk msg
  have h := congrArg (Prod.fst <$> ·) (sign_run_combined sub hs hl himg sk msg)
  simp only [Functor.map_map, id_map'] at h
  exact h

/-- **Wave 2 Sign universal termination theorem (`cycles < CYCLE_LIMIT` for all oracles & inputs).** -/
theorem sign_cycles_lt (sub : Submission) (hs : sub.sizes = Spec.W2_SIZES)
    (hl : sub.layout = W2_LAYOUT) (himg : sub.image .sign = signImage)
    (H : Hash) (inp : Input sub.sizes .sign) :
    (evalWithAnswerFn H (sub.run .sign inp)).cycles < CYCLE_LIMIT := by
  rcases inp with ⟨sk, msg⟩
  have h := congrArg (fun c => (evalWithAnswerFn H c).2)
    (sign_run_combined sub hs hl himg sk msg)
  simp only [evalWithAnswerFn_map] at h
  exact of_decide_eq_true h

end ShrincsGolfCandidate.W2.Ref.SignTop

#print axioms ShrincsGolfCandidate.W2.Ref.SignTop.sign_refines
#print axioms ShrincsGolfCandidate.W2.Ref.SignTop.sign_cycles_lt
