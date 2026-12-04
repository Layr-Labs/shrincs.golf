import ShrincsGolfCandidate.BigRung.Sec.LabelsHonestForest

namespace ShrincsGolfCandidate.BigRung.Sec.Labels

open ShrincsGolf
open ShrincsGolfCandidate.BigRung.Spec
open Sites Extract.SpecBridge

theorem oslot_read (H : Hash) (sk : SecretKey) (d : BlindDisclosure.Disc) (i : Fin LAYERS)
    (c : Fin (layer i).chains) :
    labOf (honestLabs H sk d) (Site.oslot i (d.key i) c (d.digits i c).rev) =
      LabelsProofs.oval H sk i (d.key i) c (d.digits i c).rev.val := by
  have hmem : Site.oslot i (d.key i) c (d.digits i c).rev ∈ BlindDisclosure.slots d :=
    BlindDisclosure.oslot_mem_slots.mpr ⟨rfl, rfl⟩
  exact (labOf_carried H sk d _ hmem).trans (LabelsProofs.oslot_eq H sk i (d.key i) c _)

theorem render_length (H : Hash) (sk : SecretKey) (idx i : ℕ) (ls : List Row) :
    (renderRows H sk idx i ls).length = ls.length := by
  induction ls generalizing i <;> simp [renderRows, *]

theorem render_ctrs (H : Hash) (sk : SecretKey) (idx i : ℕ) (ls : List Row) :
    (renderRows H sk idx i ls).map Prod.fst = ls.map Prod.fst := by
  induction ls generalizing i <;> simp [renderRows, *]

theorem render_part (H : Hash) (sk : SecretKey) (idx i : ℕ) (ls : List Row) (k : ℕ) (hk : k < ls.length) :
    ((renderRows H sk idx i ls).map Prod.snd).getD k ([], []) =
      (treeAt H sk idx (i + k) (ls.getD k (0, [])).2).2 := by
  induction ls generalizing i k with
  | nil => simp at hk
  | cons row rest ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [renderRows, List.map_cons, List.getD_cons_succ]
      rw [ih (i + 1) k (by simpa using hk), show i + 1 + k = i + (k + 1) by omega]

theorem otsVals_record (H : Hash) (sk : SecretKey) {a : BitVec 256} {f : Gen.DigestFields}
    (hf : frozen.parseDigest a = some f) (ls : List Row) (hr : rows H sk f.idx 0 frozen.d = some ls)
    (i : Fin LAYERS) :
    let d := discOf f (codeFor f) ls
    List.ofFn (fun c : Fin (layer i).chains => labOf (honestLabs H sk d)
      (Site.oslot i (d.key i) c (d.digits i c).rev)) = (treeAt H sk f.idx i.val (ls.getD i.val (0, [])).2).2.1 := by
  let d := discOf f (codeFor f) ls
  let x := (ls.getD i.val (0, [])).2
  have hk : (d.key i).toNat = keyOf f.idx i.val := toNat_addr (key_lt (parsed_idx_lt hf) i.val)
  obtain ⟨hok, _, hdig⟩ := disc_digits_good H sk f ls hr i
  change List.ofFn (fun c => labOf (honestLabs H sk d) (Site.oslot i (d.key i) c (d.digits i c).rev)) =
    (treeAt H sk f.idx i.val x).2.1
  rw [treeAt, otsTree_record frozen H sk i.val (keyOf f.idx i.val) x hok, can_layer_l i, ← ofFn_val]
  apply congrArg List.ofFn
  funext c
  rw [oslot_read H sk d i c]
  have hv : (d.digits i c).val = x.getD c.val 0 := hdig c
  have hp : (d.digits i c).rev.val = (frozen.layer i.val).radix c.val - 1 - x.getD c.val 0 := by
    rw [Fin.val_rev, hv, frozen_radix i _ c.isLt]; omega
  rw [hp]
  change Extract.chainVal (stepFn H (Spec.wordAH 2 i.val 0 (d.key i).toNat) c.val)
    (T129 (H (Spec.seedQuery (Spec.wordAH 1 i.val 0 (d.key i).toNat) c.val sk))) _ = _
  rw [hk]

theorem runL_lparts (H : Hash) (sk : SecretKey) {a : BitVec 256} {f : Gen.DigestFields}
    (hf : frozen.parseDigest a = some f) (ls : List Row) (hr : rows H sk f.idx 0 frozen.d = some ls) :
    let d := discOf f (codeFor f) ls
    runL H sk (lpartsL (honestLabs H sk d) d f.idx) = pure ((renderRows H sk f.idx 0 ls).map Prod.snd) := by
  let d := discOf f (codeFor f) ls
  let parts := (renderRows H sk f.idx 0 ls).map Prod.snd
  have hl := (rows_good H sk f.idx 0 frozen.d (by omega) ls hr).1
  have hlen : parts.length = LAYERS := by rw [List.length_map, render_length, hl]; rfl
  change runL H sk (lpartsL (honestLabs H sk d) d f.idx) = pure parts
  calc _ = pure ((List.finRange LAYERS).map fun i => parts.getD i.val ([], [])) := by
          apply runL_mapM
          intro i _
          let x := (ls.getD i.val (0, [])).2
          have hx := (disc_digits_good H sk f ls hr i).1
          rw [runL_bind, runL_layerPath H sk f.idx (parsed_idx_lt hf) i x hx, pure_bind, runL_pure]
          have hi : i.val < ls.length := by rw [hl]; exact i.isLt
          have hpart : parts.getD i.val ([], []) = (treeAt H sk f.idx i.val x).2 := by
            simpa only [Nat.zero_add] using render_part H sk f.idx 0 ls i.val hi
          rw [hpart]
          exact congrArg (fun p : Part => (pure p : ProbComp _)) (Prod.ext (otsVals_record H sk hf ls hr i) rfl)
       _ = pure parts := congrArg _ (gather_fin _ _ hlen)

end ShrincsGolfCandidate.BigRung.Sec.Labels

#print axioms ShrincsGolfCandidate.BigRung.Sec.Labels.runL_lparts
