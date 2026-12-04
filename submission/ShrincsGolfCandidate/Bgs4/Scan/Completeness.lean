import ShrincsGolfCandidate.Bgs4.Scan.Spec
import ShrincsGolfCandidate.Bgs4.Scan.SearchFacts
import ShrincsGolfCandidate.Bgs4.CompactFits

/-!
# Completeness of the 2,996-byte scan scheme

The honest signer finds every hypertree counter `ctr_l` by a first-success search started at
`0`, so every counter below `ctr_l` fails. The verifier rebuilds `4 * (ctr_l / 4) ≤ ctr_l` and
scans four counters from there, hence it finds exactly `ctr_l` with the same WOTS digits and
then follows the original verification circuit. This file proves the scan analogue of
`Scheme.honest_correct` and the challenge `Completeness` statement from program refinements.
-/

namespace ShrincsGolfCandidate.Bgs4.ScanSpec
open ShrincsGolf OracleComp OracleSpec Scheme
open ShrincsGolfCandidate.Bgs4.Wire ShrincsGolfCandidate.Bgs4.Codebook Security.FiniteTable
open scoped BigOperators

open private getD_append_left getD_append_right signHtLoop_counter_bounds
  from ShrincsGolfCandidate.Bgs4.Scheme
open private evalWithAnswerFn_keygenIdeal_exists from ShrincsGolfCandidate.Bgs4.Budgets

/-! ### One scan layer -/

/-- A successful scan at the current layer continues with the tree root of the decoded digits. -/
theorem evalWithAnswerFn_verifyHtScanLoop_succ (h : Hash) (nodes : Fin TOTAL_NODES → Node)
    (ctrs0 : Fin D_LAYERS → BitVec 24) (rem remPos : Nat) (curRoot : Node)
    (l tree leaf : Nat) (hl : l = D_LAYERS - (rem + 1)) (hlt : l < D_LAYERS)
    (htree : tree = remPos / 2 ^ htHeight l) (hleaf : leaf = remPos % 2 ^ htHeight l)
    (c : Nat) (v : WotsDigits)
    (hs : evalWithAnswerFn h (searchLoop (fun c => wireHWots l tree leaf c curRoot) (decodeWots l)
      SCAN_FUEL (ctrs0 ⟨l, hlt⟩).toNat) = some (c, v)) :
    evalWithAnswerFn h (verifyHtScanLoop nodes ctrs0 (rem + 1) remPos curRoot) =
      evalWithAnswerFn h (verifyHtScanLoop nodes ctrs0 rem tree
        (evalWithAnswerFn h (verifyTreeM l tree leaf (htHeight l) (htVf v)
          (sliceNodes nodes (htSigBase l) (htL l))
          (sliceNodes nodes (htSigBase l + htL l) (htHeight l))))) := by
  subst hl htree hleaf
  simp only [verifyHtScanLoop]
  rw [evalWithAnswerFn_bind, hs]
  dsimp only
  rw [evalWithAnswerFn_bind]

/-- Bound on the remaining Merkle position (copy of the private `Scheme.remPosBound`). -/
def scanPosBound : Nat → Nat
  | 0 => 1
  | 1 => 2 ^ 8
  | 2 => 2 ^ 17
  | 3 => 2 ^ 27
  | _ => 2 ^ 37

/-- The honest-correctness invariant of `Scheme.honest_correct`, for the scan verifier: any
    base counters `ctrs0 l ≤ ctr_l < ctrs0 l + SCAN_FUEL` lead the scan to the honest top root. -/
theorem signHtLoop_scan_inv (h : Hash) (seed : BitVec 128) (topRoot : Node)
    (htopEq0 : topRoot = (evalWithAnswerFn h (treehashM seed 3 0 none none (htHeight 3) 0)).1) :
    ∀ rem remPos curRoot accNodes accCtrs resNodes resCtrs,
      rem ≤ D_LAYERS →
      remPos < scanPosBound rem →
      accNodes.length = htSigBase (D_LAYERS - rem) →
      accCtrs.length = D_LAYERS - rem →
      (rem = 0 → curRoot = topRoot) →
      evalWithAnswerFn h (signHtLoop seed rem remPos curRoot accNodes accCtrs) =
        some (resNodes, resCtrs) →
      (∀ i < accNodes.length, resNodes.getD i 0 = accNodes.getD i 0) ∧
      (∀ i < accCtrs.length, resCtrs.getD i 0 = accCtrs.reverse.getD i 0) ∧
      ∀ ctrs0 : Fin D_LAYERS → BitVec 24,
        (∀ l : Fin D_LAYERS, (ctrs0 l).toNat ≤ (resCtrs.getD l.val 0).toNat ∧
          (resCtrs.getD l.val 0).toNat < (ctrs0 l).toNat + SCAN_FUEL) →
        evalWithAnswerFn h (verifyHtScanLoop (fun k => resNodes.getD k.val 0) ctrs0
          rem remPos curRoot) = some topRoot := by
  intro rem
  induction rem with
  | zero =>
    intro remPos curRoot accNodes accCtrs resNodes resCtrs _ _ _ _ htop hEq
    simp only [signHtLoop, evalWithAnswerFn_pure, Option.some.injEq, Prod.mk.injEq] at hEq
    rcases hEq with ⟨rfl, rfl⟩
    refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => ?_⟩
    simp [verifyHtScanLoop, htop rfl]
  | succ rem ih =>
    intro remPos curRoot accNodes accCtrs resNodes resCtrs hrem hposB hlenN hlenC _ hEq
    unfold signHtLoop at hEq
    rw [evalWithAnswerFn_bind] at hEq
    set l := D_LAYERS - (rem + 1)
    set hl := htHeight l
    set leaf := remPos % 2 ^ hl
    set tree := remPos / 2 ^ hl
    cases hs : evalWithAnswerFn h (searchLoop (fun c => wireHWots l tree leaf c curRoot)
        (decodeWots l) (htMaxCtr l) 0) with
    | none => rw [hs] at hEq; simp at hEq
    | some pWots =>
      rw [hs] at hEq
      rcases pWots with ⟨ctrL, vHt⟩
      obtain ⟨_, hctrLt, hdecWots⟩ :=
        evalWithAnswerFn_searchLoop_some h _ _ (htMaxCtr l) 0 ctrL vHt hs
      dsimp only at hEq
      rw [evalWithAnswerFn_bind] at hEq
      set vf : Nat → Nat := htVf vHt
      have hsv : validSaveV l (some vf) :=
        htVf_validSaveV ((decodeWots_some_iff _ _ vHt).mp hdecWots).2
      have hdiv : leaf / 2 ^ hl = 0 := Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity))
      have hthAll := evalWithAnswerFn_treehashM_spec h seed l tree (some leaf) (some vf) hsv hl 0
      generalize hthEq : evalWithAnswerFn h (treehashM seed l tree (some leaf) (some vf) hl 0) = th
        at hEq
      rw [hthEq] at hthAll
      rcases th with ⟨nextRoot, authL, chainsL⟩
      obtain ⟨hlenCh, hlenAuth, hverTree⟩ := hthAll.2 leaf vf rfl rfl hdiv
      dsimp only at hlenCh hlenAuth hverTree hEq
      have hlLt : l < D_LAYERS := by dsimp only [l]; unfold D_LAYERS at *; omega
      have hnextLenN : (accNodes ++ chainsL ++ authL).length = htSigBase (D_LAYERS - rem) := by
        have hstep := htSigBase_step l hlLt
        have hsucc : l + 1 = D_LAYERS - rem := by omega
        simp only [List.length_append, hlenN, hlenCh, hlenAuth]
        rw [← hsucc]; exact hstep
      have hnextLenC : (BitVec.ofNat 24 ctrL :: accCtrs).length = D_LAYERS - rem := by
        simp only [List.length_cons, hlenC]; omega
      have htreeB : tree < scanPosBound rem := by
        have hdivPow : scanPosBound (rem + 1) = 2 ^ hl * scanPosBound rem := by
          have hcases : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 := by
            unfold D_LAYERS at hrem; omega
          rcases hcases with rfl | rfl | rfl | rfl <;>
            (simp only [scanPosBound, hl, l, D_LAYERS, htHeight]; norm_num)
        exact Nat.div_lt_of_lt_mul (by rw [← hdivPow]; exact hposB)
      have htopNext : rem = 0 → nextRoot = topRoot := by
        intro hrem0
        subst hrem0
        have hl3 : l = 3 := by simp [l, D_LAYERS]
        have htree0 : tree = 0 := by simp [scanPosBound] at htreeB; omega
        have htopEq := hthAll.1
        dsimp only at htopEq
        simp only [hl3, htree0, hl] at htopEq
        exact htopEq.trans htopEq0.symm
      obtain ⟨hpresN, hpresC, hihVer⟩ := ih tree nextRoot (accNodes ++ chainsL ++ authL)
        (BitVec.ofNat 24 ctrL :: accCtrs) resNodes resCtrs (by omega) htreeB hnextLenN hnextLenC
        htopNext hEq
      refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
      · rw [hpresN i (by simp [List.length_append]; omega)]
        rw [List.append_assoc, getD_append_left _ _ i 0 hi]
      · rw [hpresC i (by simp [List.length_cons]; omega)]
        rw [List.reverse_cons, getD_append_left _ _ i 0 (by simp [hi])]
      · intro ctrs0 hb0
        have hctrGet : resCtrs.getD l 0 = BitVec.ofNat 24 ctrL := by
          rw [hpresC l (by simp [List.length_cons, hlenC, l])]
          rw [List.reverse_cons, getD_append_right _ _ l 0 (by simp [hlenC, l])]
          simp [hlenC, l]
        have hctrNat : (resCtrs.getD l 0).toNat = ctrL := by
          rw [hctrGet, BitVec.toNat_ofNat]
          have hle24 : htMaxCtr l ≤ 2 ^ 24 := by unfold htMaxCtr htCtrBits; split_ifs <;> decide
          exact Nat.mod_eq_of_lt (lt_of_lt_of_le (by omega : ctrL < htMaxCtr l) hle24)
        have hb0l : (ctrs0 ⟨l, hlLt⟩).toNat ≤ ctrL ∧ ctrL < (ctrs0 ⟨l, hlLt⟩).toNat + SCAN_FUEL := by
          have := hb0 ⟨l, hlLt⟩
          rw [← hctrNat]; exact this
        have hscan : evalWithAnswerFn h (searchLoop (fun c => wireHWots l tree leaf c curRoot)
            (decodeWots l) SCAN_FUEL (ctrs0 ⟨l, hlLt⟩).toNat) = some (ctrL, vHt) :=
          searchLoop_rescan h _ _ (htMaxCtr l) ctrL vHt hs SCAN_FUEL _ hb0l.1 hb0l.2
        rw [evalWithAnswerFn_verifyHtScanLoop_succ h _ ctrs0 rem remPos curRoot l tree leaf rfl hlLt
          rfl rfl ctrL vHt hscan]
        have hbase : htSigBase l = accNodes.length := hlenN.symm
        have hboundN : htSigBase l + htL l + hl ≤ TOTAL_NODES := by
          rw [htSigBase_step l hlLt]; exact htSigBase_le _
        have hchEq : sliceNodes (fun k => resNodes.getD k.val 0) (htSigBase l) (htL l) = chainsL := by
          apply sliceNodes_eq _ (htSigBase l) (htL l) chainsL hlenCh (by omega)
          intro i hi
          dsimp only
          rw [hpresN (htSigBase l + i) (by simp [List.length_append, hbase, hlenCh]; omega)]
          rw [getD_append_left (accNodes ++ chainsL) authL _ 0
            (by simp [List.length_append, hbase, hlenCh]; omega)]
          rw [getD_append_right accNodes chainsL _ 0 (by omega)]
          rw [show htSigBase l + i - accNodes.length = i by omega]
        have hauthEq : sliceNodes (fun k => resNodes.getD k.val 0) (htSigBase l + htL l) hl =
            authL := by
          apply sliceNodes_eq _ (htSigBase l + htL l) hl authL hlenAuth hboundN
          intro i hi
          dsimp only
          rw [hpresN (htSigBase l + htL l + i)
            (by simp [List.length_append, hbase, hlenCh, hlenAuth]; omega)]
          rw [getD_append_right (accNodes ++ chainsL) authL _ 0
            (by simp [List.length_append, hbase, hlenCh])]
          have hsub : htSigBase l + htL l + i - (accNodes ++ chainsL).length = i := by
            simp only [List.length_append, hbase, hlenCh]; omega
          rw [hsub]
        rw [hchEq, hauthEq, hverTree]
        exact hihVer ctrs0 hb0

/-! ### Honest correctness of the scan verifier -/

/-- `Scheme.honest_correct` for the scan verifier: if `s` decodes (with offsets zero) to `p0`,
    which agrees with the honest signature `p` except that every HT counter of `p` lies in
    `[ctr0, ctr0 + SCAN_FUEL)`, then the scan verifier accepts `s`. -/
theorem honest_correct_scan (h : Hash) (sk : SecretKey) (msg : Message) (pk : PublicKey)
    (p : ParsedSig) (s : ScanWire.Short) (p0 : ParsedSig)
    (hkg : evalWithAnswerFn h (keygenIdeal sk) = some pk)
    (hsg : evalWithAnswerFn h (signIdeal (sk, msg)) = some (encodeSig p))
    (henc : Encodable p)
    (hp0 : decodeSig (ScanWire.expand0 s) = some p0)
    (hr : p0.r = p.r) (hn : p0.nodes = p.nodes) (hf : p0.ctrFts = p.ctrFts)
    (hb : ∀ l : Fin D_LAYERS, (p0.ctrsHt l).toNat ≤ (p.ctrsHt l).toNat ∧
      (p.ctrsHt l).toNat < (p0.ctrsHt l).toNat + SCAN_FUEL) :
    evalWithAnswerFn h (verifyScanIdeal (msg, pk, s)) = some () := by
  unfold keygenIdeal at hkg
  rw [evalWithAnswerFn_bind] at hkg
  generalize hkg_th : evalWithAnswerFn h (treehashM (skSeedOf sk) 3 0 none none (htHeight 3) 0) =
    kgRes at hkg
  rcases kgRes with ⟨topRoot, kgAuth, kgSv⟩
  simp only [evalWithAnswerFn_pure, Option.some.injEq] at hkg
  unfold signIdeal at hsg
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hsg
  set r := (h (wirePrfMsg (skPrfOf sk) msg)).extractLsb' 0 128
  cases hfs : evalWithAnswerFn h (searchLoop (fun c => wireHMsg c r msg) decodeHMsg M_FTS 0) with
  | none => rw [hfs] at hsg; simp at hsg
  | some pFts =>
    rw [hfs] at hsg
    rcases pFts with ⟨ctrFts, gd⟩
    obtain ⟨_, hctrFtsLt, hdecHMsg⟩ := evalWithAnswerFn_searchLoop_some h _ _ M_FTS 0 ctrFts gd hfs
    simp only [evalWithAnswerFn_bind] at hsg
    set ftsRes := evalWithAnswerFn h (bgsSignFtsM (skSeedOf sk) gd)
    cases hht : evalWithAnswerFn h
        (signHtLoop (skSeedOf sk) D_LAYERS gd.pos.toNat ftsRes.1 ftsRes.2 []) with
    | none => rw [hht] at hsg; simp at hsg
    | some htRes =>
      rw [hht] at hsg
      rcases htRes with ⟨allNodes, ctrsHt⟩
      simp only [evalWithAnswerFn_pure, Option.some.injEq] at hsg
      set pSig : ParsedSig := {
        r := r
        nodes := fun k => allNodes.getD k.val 0
        ctrFts := BitVec.ofNat 26 ctrFts
        ctrsHt := fun l => ctrsHt.getD l.val 0
      }
      have hftsSpec := evalWithAnswerFn_bgsSignFtsM_spec h (skSeedOf sk) gd
      have htopEq0 : topRoot =
          (evalWithAnswerFn h (treehashM (skSeedOf sk) 3 0 none none (htHeight 3) 0)).1 := by
        rw [hkg_th]
      have hposB4 : gd.pos.toNat < scanPosBound D_LAYERS := by
        simpa [scanPosBound, D_LAYERS] using gd.pos.isLt
      obtain ⟨hhtPresN, _, hhtVer⟩ := signHtLoop_scan_inv h (skSeedOf sk) topRoot htopEq0
        D_LAYERS gd.pos.toNat ftsRes.1 ftsRes.2 [] allNodes ctrsHt
        le_rfl hposB4 (by simpa [htSigBase, D_LAYERS, FTS_NODES] using hftsSpec.2.1)
        (by simp [D_LAYERS]) (by simp [D_LAYERS]) hht
      have hctrBounds :=
        signHtLoop_counter_bounds h _ _ _ _ _ [] _ _ le_rfl (by simp [D_LAYERS]) (by simp) hht
      have hfits : Encodable pSig := fun l => hctrBounds.2 l.val l.isLt
      have hpEq : pSig = p := by
        have h1 := decodeSig_encodeSig pSig hfits
        rw [hsg, decodeSig_encodeSig p henc] at h1
        exact (Option.some.inj h1).symm
      rw [← hpEq] at hr hn hf hb
      unfold verifyScanIdeal
      simp only [hp0, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
      simp only [hn]
      have hftsNat : pSig.ctrFts.toNat = ctrFts := by
        simp only [pSig, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (by simpa [M_FTS, FTS_CTR_BITS] using hctrFtsLt)
      have hdecH' : decodeHMsg (h (wireHMsg p0.ctrFts.toNat p0.r msg)) = some gd := by
        rw [hr, hf, hftsNat]; exact hdecHMsg
      rw [hdecH']
      simp only [evalWithAnswerFn_bind]
      have hftsNodes : ∀ k : Fin TOTAL_NODES, k.val < FTS_NODES → pSig.nodes k = ftsRes.2.getD k.val 0 := by
        intro k hk
        exact hhtPresN k.val (by rw [hftsSpec.2.1]; exact hk)
      rw [hftsSpec.2.2 pSig.nodes hftsNodes]
      change evalWithAnswerFn h (match evalWithAnswerFn h
          (verifyHtScanLoop pSig.nodes p0.ctrsHt D_LAYERS gd.pos.toNat ftsRes.1) with
        | none => pure none
        | some tr => if nodeLo tr = pk then pure (some ()) else pure none) = some ()
      rw [hhtVer p0.ctrsHt (fun l => hb l)]
      simp only [evalWithAnswerFn_pure, hkg, ↓reduceIte]

/-! ### Codec glue: the packed honest signature -/

theorem offAt_lt_four {j : ScanWire.Offs} (hj : ScanWire.OffsOk j) (l : Fin 4) : ScanWire.offAt j l < 4 := by
  obtain ⟨h0, h1, h2, h3⟩ := hj
  match l with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3

/-- The scan verifier accepts the packed honest signature whenever the long signature lies in
    the fit region of the 2,997-byte codec (the event `CompactBudget.Filtered`). -/
theorem verifyScanIdeal_pack_honest (h : Hash) (sk : SecretKey) (msg : Message) (pk : PublicKey)
    (p : ParsedSig) (henc : Encodable p) (hfts : p.ctrFts.toNat < 2^25)
    (hsum : (∑ l, (p.ctrsHt l).toNat / CompactPath.width l) ≤ 12)
    (hkg : evalWithAnswerFn h (keygenIdeal sk) = some pk)
    (hsg : evalWithAnswerFn h (signIdeal (sk, msg)) = some (encodeSig p)) :
    evalWithAnswerFn h (verifyScanIdeal (msg, pk, ScanWire.pack (encodeSig p))) = some () := by
  have fit := CompactIdeal.goodFits p henc hfts hsum
  obtain ⟨p0, hp0⟩ : ∃ p0, decodeSig (ScanWire.expand0 (ScanWire.pack (encodeSig p))) = some p0 :=
    ⟨_, rfl⟩
  have hj := ScanWire.offsOf_ok (encodeSig p)
  have hexp := ScanWire.decodeSig_expandAt _ _ hj p0 hp0
  rw [ScanWire.expandAt_pack_of_fit _ fit, decodeSig_encodeSig p henc] at hexp
  have hpe := Option.some.inj hexp
  have hdec0 := (ScanWire.decode_expand0 _ p0 hp0).2
  refine honest_correct_scan h sk msg pk p _ p0 hkg hsg henc hp0 ?_ ?_ ?_ ?_
  · rw [hpe]
  · rw [hpe]
  · rw [hpe]
  · intro l
    rw [hpe]
    dsimp only
    have hlt := (hdec0 l).2
    have hmax : htMaxCtr l.val ≤ 2 ^ 24 := by unfold htMaxCtr htCtrBits; split_ifs <;> decide
    have hoff := offAt_lt_four hj l
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    unfold SCAN_FUEL
    omega

/-! ### Challenge completeness -/

theorem eval_programs_sign (h : Hash) (input : SecretKey × Message) :
    evalWithAnswerFn h (programs .sign input) =
      (evalWithAnswerFn h (signIdeal input)).map ScanWire.pack := by
  change evalWithAnswerFn h ((Option.map ScanWire.pack) <$> signIdeal input) = _
  rw [evalWithAnswerFn_map]

theorem eval_programs_verify (h : Hash) (msg : Message) (pk : PublicKey) (sig : ScanWire.Short) :
    evalWithAnswerFn h (programs .verify (msg, pk, sig)) =
      evalWithAnswerFn h (verifyScanIdeal (msg, pk, sig)) := rfl

theorem completeness_of_outputs (layout : Layout) (image : Program → Riscv.Image)
    (output : ∀ (h : Hash) (p : Program) (input : Input sizes p),
      (evalWithAnswerFn h ((Submission.mk sizes layout image).run p input)).output =
        evalWithAnswerFn h (programs p input)) :
    (Submission.mk sizes layout image).Completeness := by
  apply CompactBudget.completeness
  intro h sk msg good
  obtain ⟨p, enc, digest, sum, signed⟩ := good
  obtain ⟨pk, key⟩ := evalWithAnswerFn_keygenIdeal_exists h sk
  have kg := output h .keygen sk
  change _ = evalWithAnswerFn h (keygenIdeal sk) at kg
  rw [key] at kg
  have sg := output h .sign (sk, msg)
  rw [eval_programs_sign, signed, Option.map_some] at sg
  simp only [Submission.honest, evalWithAnswerFn_bind, kg, sg, evalWithAnswerFn_pure]
  change (evalWithAnswerFn h ((Submission.mk sizes layout image).run .verify
    (msg, pk, ScanWire.pack (encodeSig p)))).output.isSome = true
  have vf := output h .verify (msg, pk, ScanWire.pack (encodeSig p))
  rw [eval_programs_verify, verifyScanIdeal_pack_honest h sk msg pk p enc digest sum key signed] at vf
  exact congrArg Option.isSome vf

end ShrincsGolfCandidate.Bgs4.ScanSpec
