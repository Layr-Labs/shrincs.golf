import ShrincsGolfCandidate.Bgs4.Scan.Spec

/-!
# Offset finder for the scan verifier

`scanFind` makes exactly the hash calls of `ScanSpec.verifyScanIdeal` but returns the scan
offsets found at the four hypertree layers. Whenever the scan verifier accepts `(msg, pk, s)`
under a fixed hash, `scanFind` returns in-range offsets `j` for which the long verifier accepts
`(msg, pk, ScanWire.expandAt j s)` under the same hash.
-/

namespace ShrincsGolfCandidate.Bgs4.ScanSecurity
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4 ShrincsGolfCandidate.Bgs4.Wire ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme ShrincsGolfCandidate.Bgs4.Security.FiniteTable
open ShrincsGolfCandidate.Bgs4.ScanSpec

/-- `verifyHtScanLoop`, returning the offset found at each layer (`fun l => c_l - ctr_l`). -/
def scanHtFind (nodes : Fin TOTAL_NODES → Node) (ctrsHt : Fin D_LAYERS → BitVec 24) :
    Nat → Nat → Node → OracleComp HashSpec (Option (Nat → Nat))
  | 0, _, _ => pure (some fun _ => 0)
  | rem + 1, remPos, curRoot => do
      let l := D_LAYERS - (rem + 1)
      let hl := htHeight l
      let leaf := remPos % 2 ^ hl
      let tree := remPos / 2 ^ hl
      let ctrL := (ctrsHt ⟨l, by dsimp only [l]; unfold D_LAYERS; omega⟩).toNat
      let found ← searchLoop (fun c => wireHWots l tree leaf c curRoot) (decodeWots l) SCAN_FUEL ctrL
      match found with
      | none => pure none
      | some (c, vHt) => do
          let base := htSigBase l
          let chains := sliceNodes nodes base (htL l)
          let auth := sliceNodes nodes (base + htL l) hl
          let nextRoot ← verifyTreeM l tree leaf hl (htVf vHt) chains auth
          let r ← scanHtFind nodes ctrsHt rem tree nextRoot
          pure (r.map fun f i => if i = l then c - ctrL else f i)

/-- Same hash calls as `verifyScanIdeal`; returns the four scan offsets. -/
def scanFind (input : Message × PublicKey × ScanWire.Short) :
    OracleComp HashSpec (Option ScanWire.Offs) := do
  let (msg, _pk, s) := input
  match decodeSig (ScanWire.expand0 s) with
  | none => pure none
  | some p => do
      let hAns ← hQuery (wireHMsg p.ctrFts.toNat p.r msg)
      match decodeHMsg hAns with
      | none => pure none
      | some gd => do
          let forestRoot ← bgsVerifyFtsM gd p.nodes
          let topRes ← scanHtFind p.nodes p.ctrsHt D_LAYERS gd.pos.toNat forestRoot
          pure (topRes.map fun f => (f 0, f 1, f 2, f 3))

theorem calls_scanHtFind (h : Hash) (nodes : Fin TOTAL_NODES → Node)
    (ctrs : Fin D_LAYERS → BitVec 24) :
    ∀ rem remPos root,
      calls h (scanHtFind nodes ctrs rem remPos root) =
        calls h (verifyHtScanLoop nodes ctrs rem remPos root) := by
  intro rem
  induction rem with
  | zero => intro _ _; simp [scanHtFind, verifyHtScanLoop]
  | succ rem ih =>
    intro remPos root
    simp only [scanHtFind, verifyHtScanLoop]
    rw [calls_bind, calls_bind]
    congr 1
    generalize evalWithAnswerFn h (searchLoop _ _ SCAN_FUEL _) = found
    rcases found with _ | ⟨c, v⟩
    · rfl
    · dsimp only
      rw [calls_bind, calls_bind, calls_bind, ih, calls_pure]
      rfl

theorem calls_scanFind (h : Hash) (x : Message × PublicKey × ScanWire.Short) :
    calls h (scanFind x) = calls h (verifyScanIdeal x) := by
  rcases x with ⟨msg, pk, s⟩
  simp only [scanFind, verifyScanIdeal]
  cases decodeSig (ScanWire.expand0 s) with
  | none => rfl
  | some p =>
    dsimp only
    rw [calls_bind, calls_bind]
    congr 1
    generalize evalWithAnswerFn h (hQuery (wireHMsg p.ctrFts.toNat p.r msg)) = ans
    cases decodeHMsg ans with
    | none => rfl
    | some gd =>
      dsimp only
      rw [calls_bind, calls_bind, calls_bind, calls_bind, calls_scanHtFind, calls_pure]
      congr 1
      generalize evalWithAnswerFn h (verifyHtScanLoop _ _ _ _ _) = top
      rcases top with _ | t
      · rfl
      · dsimp only; split_ifs <;> rfl

theorem scanHtFind_spec (h : Hash) (nodes : Fin TOTAL_NODES → Node)
    (ctrs : Fin D_LAYERS → BitVec 24) :
    ∀ rem, rem ≤ D_LAYERS → ∀ remPos root top,
      evalWithAnswerFn h (verifyHtScanLoop nodes ctrs rem remPos root) = some top →
      ∃ f : Nat → Nat, evalWithAnswerFn h (scanHtFind nodes ctrs rem remPos root) = some f ∧
        (∀ i, f i < 4) ∧
        ∀ ctrs' : Fin D_LAYERS → BitVec 24,
          (∀ l : Fin D_LAYERS, D_LAYERS - rem ≤ l.val →
            (ctrs' l).toNat = (ctrs l).toNat + f l.val) →
          evalWithAnswerFn h (verifyHtLoop nodes ctrs' rem remPos root) = some top := by
  intro rem
  induction rem with
  | zero =>
    intro _ remPos root top hacc
    simp only [verifyHtScanLoop, evalWithAnswerFn_pure, Option.some.injEq] at hacc
    subst hacc
    exact ⟨fun _ => 0, rfl, fun _ => Nat.succ_pos 3, fun _ _ => rfl⟩
  | succ rem ih =>
    intro hrem remPos root top hacc
    have hlt : D_LAYERS - (rem + 1) < D_LAYERS := by omega
    simp only [verifyHtScanLoop, evalWithAnswerFn_bind] at hacc
    generalize hcl : (ctrs ⟨D_LAYERS - (rem + 1), hlt⟩).toNat = ctrL at hacc
    generalize hs : evalWithAnswerFn h (searchLoop _ _ SCAN_FUEL ctrL) = found at hacc
    rcases found with _ | ⟨c, v⟩
    · simp at hacc
    · dsimp only at hacc
      simp only [evalWithAnswerFn_bind] at hacc
      obtain ⟨f', hf', hb', hv'⟩ := ih (by omega) _ _ top hacc
      obtain ⟨hc1, hc2, hdec⟩ := evalWithAnswerFn_searchLoop_some h _ _ _ _ c v hs
      unfold SCAN_FUEL at hc2
      refine ⟨fun i => if i = D_LAYERS - (rem + 1) then c - ctrL else f' i, ?_, ?_, ?_⟩
      · simp only [scanHtFind, evalWithAnswerFn_bind]
        rw [hcl, hs]
        dsimp only
        simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, hf', Option.map_some]
      · intro i
        dsimp only
        split_ifs
        · omega
        · exact hb' i
      · intro ctrs' hctrs
        have h1 := hctrs ⟨D_LAYERS - (rem + 1), hlt⟩ le_rfl
        dsimp only at h1
        rw [if_pos rfl, hcl] at h1
        have hc' : (ctrs' ⟨D_LAYERS - (rem + 1), hlt⟩).toNat = c := by omega
        simp only [verifyHtLoop, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
        rw [hc', hdec]
        dsimp only
        simp only [evalWithAnswerFn_bind]
        apply hv'
        intro l' hl'
        have h2 := hctrs l' (by omega)
        dsimp only at h2
        rw [if_neg (by omega)] at h2
        exact h2

theorem offAt_tuple (f : Nat → Nat) (l : Fin 4) :
    ScanWire.offAt (f 0, f 1, f 2, f 3) l = f l.val := by
  match l with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl

theorem offAt_tuple' (f : Nat → Nat) (l : Fin D_LAYERS) :
    ScanWire.offAt (f 0, f 1, f 2, f 3) l = f l.val :=
  offAt_tuple f l

theorem htMaxCtr_le (l : Nat) : htMaxCtr l ≤ 2 ^ 24 := by
  unfold htMaxCtr htCtrBits
  split_ifs <;> norm_num

/-- If the scan verifier accepts, `scanFind` returns in-range offsets at which the long
    verifier accepts the expanded signature. -/
theorem scanFind_spec (h : Hash) (msg : Message) (pk : PublicKey) (s : ScanWire.Short)
    (hacc : evalWithAnswerFn h (verifyScanIdeal (msg, pk, s)) = some ()) :
    ∃ j, evalWithAnswerFn h (scanFind (msg, pk, s)) = some j ∧ ScanWire.OffsOk j ∧
      evalWithAnswerFn h (verifyIdeal (msg, pk, ScanWire.expandAt j s)) = some () := by
  simp only [verifyScanIdeal] at hacc
  cases hp : decodeSig (ScanWire.expand0 s) with
  | none => rw [hp] at hacc; simp at hacc
  | some p =>
    rw [hp] at hacc
    dsimp only at hacc
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hacc
    cases hd : decodeHMsg (h (wireHMsg p.ctrFts.toNat p.r msg)) with
    | none => rw [hd] at hacc; simp at hacc
    | some gd =>
      rw [hd] at hacc
      dsimp only at hacc
      simp only [evalWithAnswerFn_bind] at hacc
      generalize hfr : evalWithAnswerFn h (bgsVerifyFtsM gd p.nodes) = fr at hacc
      generalize htop : evalWithAnswerFn h
        (verifyHtScanLoop p.nodes p.ctrsHt D_LAYERS gd.pos.toNat fr) = top at hacc
      rcases top with _ | top
      · simp at hacc
      · dsimp only at hacc
        by_cases hpk : nodeLo top = pk
        · obtain ⟨f, hf, hfb, hver⟩ :=
            scanHtFind_spec h p.nodes p.ctrsHt D_LAYERS le_rfl _ _ top htop
          have hj : ScanWire.OffsOk (f 0, f 1, f 2, f 3) := ⟨hfb 0, hfb 1, hfb 2, hfb 3⟩
          refine ⟨(f 0, f 1, f 2, f 3), ?_, hj, ?_⟩
          · simp only [scanFind, hp, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, hd, hfr, hf,
              evalWithAnswerFn_pure, Option.map_some]
          · have hroom := (ScanWire.decode_expand0 s p hp).2
            have hdj := ScanWire.decodeSig_expandAt s (f 0, f 1, f 2, f 3) hj p hp
            simp only [verifyIdeal, hdj]
            simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, hd, hfr]
            rw [hver]
            · simp [hpk]
            · intro l _
              rw [BitVec.toNat_ofNat, offAt_tuple']
              have hr := (hroom l).2
              have hm := htMaxCtr_le l.val
              have hfl := hfb l.val
              rw [Nat.mod_eq_of_lt (by omega)]
        · simp [hpk] at hacc

end ShrincsGolfCandidate.Bgs4.ScanSecurity
