import ShrincsGolfCandidate.S2795.CorrectWire

/-!
# Signatures of the ideal signer verify (`CorrectProof.lean`)

`verify_sign_proof`, for every hash, key and message.
-/

namespace ShrincsGolfCandidate.S2795.Correct

open ShrincsGolf OracleComp ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Red

/-! ### A finished signature -/

/-- The few-time edges are sent round by round. -/
theorem edges_getD (f : Nat → Nat → Node) : ∀ r < 15, ∀ d < roundL r,
    ((List.range 15).flatMap fun r => (List.range (roundL r)).map (f r)).getD (ftsEdgeOff r + d) 0 = f r d := by
  have e : ((List.range 15).flatMap fun r => (List.range (roundL r)).map (f r)) =
      ((List.range 15).flatMap fun r => (List.range (roundL r)).map fun d => (r, d)).map fun x => f x.1 x.2 := by
    rw [List.map_flatMap]; simp only [List.map_map]; rfl
  have key : ∀ r < 15, ∀ d < roundL r, ((List.range 15).flatMap fun r => (List.range (roundL r)).map fun d => (r, d))[ftsEdgeOff r + d]? = some (r, d) := by
    decide +kernel
  intro r hr d hd
  rw [e, List.getD_eq_getElem?_getD, List.getElem?_map, key r hr d hd]; rfl

theorem edges_length (f : Nat → Nat → Node) : ((List.range 15).flatMap fun r => (List.range (roundL r)).map (f r)).length = 46 := by
  rw [List.length_flatMap]; simp only [List.length_map, List.length_range]; decide

section
variable {h : Hash} {v : CircuitVals} (hst : ∀ c, InChain (v.st c)) (gd : GoodDigest) (r : RVal) (o : Nat → LayerOut) (msg : Fin 4 → Node × Node)
  (ds : Fin 4 → List Nat) (hm : ∀ l, Made h v gd.pos l (msg l) (o l.val) (ds l))

/-- The signer's output for digest `gd`. -/
def outSig (v : CircuitVals) (gd : GoodDigest) (r : RVal) (o : Nat → LayerOut) : ParsedSig :=
  mkSig r (topSib (rows v 3 gd.pos) gd.pos.lf3.val) (guardVal v (posFin gd.pos) (gd.owner 14) (gd.ch.leaf 14) (19 - (gd.ch.digits 14).getD 2 0)) o
    ((List.range 15).flatMap fun r => (List.range (roundL r)).map (edgeOut v (posFin gd.pos) r (gd.owner r) (gd.ch.leaf r) (gd.ch.digits r)))
    ((List.range gd.pos.uLog).map fun j => ownerVal v (posFin gd.pos) j (gd.owner 0 / 2 ^ j ^^^ 1))

/-- Merkle part, in two regions. -/
def sendS (v : CircuitVals) (gd : GoodDigest) (o : Nat → LayerOut) : List Node :=
  ((List.range gd.pos.uLog).map fun j => ownerVal v (posFin gd.pos) j (gd.owner 0 / 2 ^ j ^^^ 1)) ++ singles 0 (o 0).path ++ singles 1 (o 1).path ++
    singles 2 (o 2).path ++ singles 3 (o 3).path
def sendD (o : Nat → LayerOut) (l : Nat) : List Node := if l = 3 then (doubles 3 (o 3).path).take 6 else doubles l (o l).path

theorem topSib_eq (v : CircuitVals) (p : HTPos) :
    topSib (rows v 3 p) p.lf3.val = pathVal v 3 (treeAt 3 p) (p.leafAt 3) (1 + singleLen p 3 + 6) := by
  have hp := path_len p 3 (by decide)
  have h9 : htHeight 3 = 9 := rfl
  have h7 : htDbl 3 = 7 := rfl
  have e : authPath (rows v 3 p) 3 p.lf3.val = _ := path_eq v 3 p
  unfold topSib
  rw [e, show htHeight (3 : Fin 4).val - shallow (3 : Fin 4).val (p.leafAt (3 : Fin 4).val) = 1 + singleLen p 3 + 6 + 1 by
    change htHeight 3 - shallow 3 (p.leafAt 3) = _; omega, List.range_succ, List.map_append, List.map_singleton, List.getLastD_concat]
  rfl

theorem topSib_in (v : CircuitVals) (p : HTPos) : InMerkle 1 (topSib (rows v 3 p) p.lf3.val) := by
  have hp := path_len p 3 (by decide)
  have h9 : htHeight 3 = 9 := rfl
  have h7 : htDbl 3 = 7 := rfl
  rw [topSib_eq]
  refine htVal_in1 v 3 _ _ ?_ ?_
  · change shallow 3 (p.leafAt 3) + (1 + singleLen p 3 + 6) < htHeight 3; omega
  · change htHeight 3 ≤ shallow 3 (p.leafAt 3) + (1 + singleLen p 3 + 6) + htDbl 3; omega

include hm

theorem made_path (l : Fin 4) : (o l.val).path = (List.range (singleLen gd.pos l.val + htDbl l.val + 1)).map (pathVal v l (treeAt l gd.pos) (gd.pos.leafAt l.val)) := by
  have hp := path_len gd.pos l.val l.isLt
  rw [(hm l).path, show htHeight l.val - shallow l.val (gd.pos.leafAt l.val) = singleLen gd.pos l.val + htDbl l.val + 1 by omega]

theorem made_singles (l : Fin 4) : singles l.val (o l.val).path =
    (List.range (singleLen gd.pos l.val)).map fun j => pathVal v l (treeAt l gd.pos) (gd.pos.leafAt l.val) (1 + j) := by
  rw [made_path gd o msg ds hm l, singles_eq]
theorem made_doubles (l : Fin 4) : doubles l.val (o l.val).path =
    (List.range (htDbl l.val)).map fun j => pathVal v l (treeAt l gd.pos) (gd.pos.leafAt l.val) (1 + singleLen gd.pos l.val + j) := by
  rw [made_path gd o msg ds hm l, doubles_eq]

theorem sendD_eq (l : Fin 4) : sendD o l.val = (List.range (if l.val = 3 then 6 else htDbl l.val)).map fun j =>
    pathVal v l (treeAt l gd.pos) (gd.pos.leafAt l.val) (1 + singleLen gd.pos l.val + j) := by
  have e := made_doubles gd o msg ds hm l
  unfold sendD
  split_ifs with h3
  · obtain rfl : l = 3 := Fin.ext h3
    change (doubles (3 : Fin 4).val (o (3 : Fin 4).val).path).take 6 = _
    rw [e, show htDbl (3 : Fin 4).val = 6 + 1 from rfl, List.range_add, List.map_append, List.take_left' (by rw [List.length_map, List.length_range])]
  · exact e

theorem sendS_length : (sendS v gd o).length = 6 := by
  have hl : ∀ l : Fin 4, (singles l.val (o l.val).path).length = singleLen gd.pos l.val := fun l => by
    rw [made_singles gd o msg ds hm l, List.length_map, List.length_range]
  have h4 := singleOff_four gd.pos
  simp only [singleOff] at h4
  have l0 := hl 0; have l1 := hl 1; have l2 := hl 2; have l3 := hl 3
  change (singles 0 (o 0).path).length = singleLen gd.pos 0 at l0
  change (singles 1 (o 1).path).length = singleLen gd.pos 1 at l1
  change (singles 2 (o 2).path).length = singleLen gd.pos 2 at l2
  change (singles 3 (o 3).path).length = singleLen gd.pos 3 at l3
  unfold sendS
  simp only [List.length_append, List.length_map, List.length_range, l0, l1, l2, l3]
  exact h4

omit hm in
theorem out_node {j : Nat} (hj : j < 36) : (outSig v gd r o).node j = (sendS v gd o ++ sendD o 0 ++ sendD o 1 ++ sendD o 2 ++ sendD o 3).getD j 0 := by
  have e0 : sendD o 0 = doubles 0 (o 0).path := if_neg (by decide)
  have e1 : sendD o 1 = doubles 1 (o 1).path := if_neg (by decide)
  have e2 : sendD o 2 = doubles 2 (o 2).path := if_neg (by decide)
  have e3 : sendD o 3 = (doubles 3 (o 3).path).take (htDbl 3 - 1) := if_pos rfl
  unfold ParsedSig.node; rw [dif_pos hj, e0, e1, e2, e3]
  unfold outSig mkSig sendS
  dsimp only

theorem out_single (l : Fin 4) {j : Nat} (hj : j < singleLen gd.pos l.val) :
    (outSig v gd r o).node (singleOff gd.pos l.val + j) = pathVal v l (treeAt l gd.pos) (gd.pos.leafAt l.val) (1 + j) := by
  have hl : ∀ l < 4, (singles l (o l).path).length = singleLen gd.pos l := fun l hl => by
    rw [made_singles gd o msg ds hm ⟨l, hl⟩, List.length_map, List.length_range]
  have h6 := sendS_length gd o msg ds hm
  have hlt : singleOff gd.pos l.val + j < 6 := by
    have h4 := singleOff_four gd.pos
    have : ∀ l < 4, singleOff gd.pos (l + 1) ≤ singleOff gd.pos 4 := by
      intro l hl; interval_cases l <;> simp only [singleOff] <;> omega
    have := this l.val l.isLt
    rw [singleOff, h4] at this
    exact lt_of_lt_of_le (Nat.add_lt_add_left hj _) this
  rw [out_node gd r o (by omega), List.append_assoc, List.append_assoc, List.append_assoc, getD_left (by rw [h6]; exact hlt)]
  have e := block_getD ((List.range gd.pos.uLog).map fun j => ownerVal v (posFin gd.pos) j (gd.owner 0 / 2 ^ j ^^^ 1)) [] (fun l => singles l (o l).path)
    (singleOff gd.pos) (singleLen gd.pos) (by rw [List.length_map, List.length_range]; rfl) (fun _ _ => rfl) hl l.isLt hj
  rw [List.append_nil] at e
  refine e.trans ?_
  rw [made_singles gd o msg ds hm l, getD_map_range _ _ hj]

theorem out_double (l : Fin 4) {j : Nat} (hj : j < if l.val = 3 then 6 else htDbl l.val) :
    (outSig v gd r o).node (dblOff l.val + j) = pathVal v l (treeAt l gd.pos) (gd.pos.leafAt l.val) (1 + singleLen gd.pos l.val + j) := by
  have hl : ∀ l < 4, (sendD o l).length = if l = 3 then 6 else htDbl l := fun l hl => by
    rw [sendD_eq gd o msg ds hm ⟨l, hl⟩, List.length_map, List.length_range]
  have hoff : ∀ l < 4, dblOff l + (if l = 3 then 6 else htDbl l) ≤ 36 := by decide
  have hlt := hoff l.val l.isLt
  rw [out_node gd r o (lt_of_lt_of_le (Nat.add_lt_add_left hj _) hlt)]
  have e := block_getD (sendS v gd o) [] (sendD o) (fun l => if l = 4 then 36 else dblOff l) (fun l => if l = 3 then 6 else htDbl l)
    (sendS_length gd o msg ds hm) (by decide) hl l.isLt hj
  rw [List.append_nil] at e
  rw [if_neg (by omega)] at e
  rw [e, sendD_eq gd o msg ds hm l, getD_map_range _ _ hj]

theorem out_ftsOk : FtsOk v gd (outSig v gd r o) where
  guard := rfl
  edge := fun q hq d hd => by
    have hlt : ∀ r < 15, ∀ d < roundL r, ftsEdgeOff r + d < 46 := by decide
    have hlt := hlt q hq d hd
    have hn : ftsEdgeOff q + d < N_CHAINS := hlt.trans (by decide)
    unfold ParsedSig.chainLike
    rw [if_neg (by omega), dif_pos (by rw [show 1 + ftsEdgeOff q + d - 1 = ftsEdgeOff q + d by omega]; exact hn)]
    unfold outSig mkSig
    dsimp only
    rw [show 1 + ftsEdgeOff q + d - 1 = ftsEdgeOff q + d by omega, List.append_assoc, List.append_assoc, List.append_assoc,
      getD_left (by rw [edges_length]; exact hlt), edges_getD _ q hq d hd]
  sib := fun j hj => by
    have h6 := sendS_length gd o msg ds hm
    have hj6 : gd.pos.uLog ≤ 6 := by rw [← posULog_nat]; exact posULog_le _
    rw [out_node gd r o (by omega), List.append_assoc, List.append_assoc, List.append_assoc, getD_left (by omega)]
    unfold sendS
    rw [List.append_assoc, List.append_assoc, List.append_assoc, getD_left (by rw [List.length_map, List.length_range]; exact hj), getD_map_range _ _ hj]

theorem out_layerOk (l : Fin 4) : LayerOk h v gd.pos (outSig v gd r o) (topSib (rows v 3 gd.pos) gd.pos.lf3.val) l (msg l) (ds l)
    (auth0Strip l.val (pathVal v l (treeAt l gd.pos) (gd.pos.leafAt l.val) 0)).2 where
  dec := (hm l).dec
  join := by
    have e : (outSig v gd r o).carried (l.val + 1) = (o l.val).a0Rem := by
      unfold ParsedSig.carried; rw [if_neg (Nat.succ_ne_zero _), dif_pos (by simp)]; rfl
    rw [e, (hm l).rem]; exact auth0_join _ (htVal_inA v l _ _ (by unfold shallow; split_ifs <;> omega))
  dig := fun c _ => digits_le l.isLt (hm l).dec c
  chain := fun c hc => by
    have hl : ∀ l < 4, (o l).chains.length = htL l := fun l hl => by rw [(hm ⟨l, hl⟩).chains, opened_length _ _ _ _ (HTPos.leafAt_lt _ hl)]
    have hoff : ∀ l < 4, htChainOff l + htL l ≤ N_CHAINS := by decide
    have hn : htChainOff l.val + c < N_CHAINS := lt_of_lt_of_le (Nat.add_lt_add_left hc _) (hoff l.val l.isLt)
    have e := block_getD ((List.range 15).flatMap fun r => (List.range (roundL r)).map (edgeOut v (posFin gd.pos) r (gd.owner r) (gd.ch.leaf r) (gd.ch.digits r)))
      [] (fun l => (o l).chains) htChainOff htL (edges_length _) (fun _ _ => rfl) hl l.isLt hc
    rw [List.append_nil] at e
    unfold ParsedSig.chainLike
    rw [if_neg (by omega), dif_pos (by rw [show 1 + htChainOff l.val + c - 1 = htChainOff l.val + c by omega]; exact hn)]
    unfold outSig mkSig
    dsimp only
    rw [show 1 + htChainOff l.val + c - 1 = htChainOff l.val + c by omega, ← (hm l).chains]
    exact e
  single := fun j hj => out_single gd r o msg ds hm l hj
  double := fun j hj => by
    split_ifs with h3
    · obtain ⟨h3, hj6⟩ := h3
      obtain rfl : l = 3 := Fin.ext h3
      obtain rfl : j = 6 := by change j + 1 = 7 at hj6; omega
      exact topSib_eq v gd.pos
    · refine out_double gd r o msg ds hm l ?_
      split_ifs with h
      · have : htDbl l.val = 7 := by rw [h]; rfl
        omega
      · exact hj

include hst

theorem out_encodable : Encodable (outSig v gd r o) := by
  refine ⟨fun l => (hm l).ctr, authTop_rem (topSib_in v gd.pos), fun l => ?_, guardVal_in v _ _ _ _, fun i => ?_, fun j => ?_⟩
  · change (o l.val).a0Rem < _
    rw [(hm l).rem]; exact auth0_rem l.isLt (htVal_inA v l _ _ (by unfold shallow; split_ifs <;> omega))
  · refine getD_in zero_chain (fun x hx => ?_) _
    have hc : ∀ l : Fin 4, ∀ x ∈ (o l.val).chains, InChain x := fun l => by rw [(hm l).chains]; exact opened_in hst _ _ _ _
    simp only [List.mem_append] at hx
    rcases hx with (((hx | hx) | hx) | hx) | hx
    · obtain ⟨q, _, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨d, _, rfl⟩ := List.mem_map.1 hx
      exact edgeOut_in v _ _ _ _ _ _
    · exact hc 0 x hx
    · exact hc 1 x hx
    · exact hc 2 x hx
    · exact hc 3 x hx
  · have h6 := sendS_length gd o msg ds hm
    have e := out_node (v := v) gd r o j.isLt
    unfold ParsedSig.node at e
    rw [dif_pos j.isLt] at e
    change (outSig v gd r o).merkle j = _ at e
    rw [e]
    by_cases hj : j.val < 6
    · rw [show wireMerkleExtra j.val = 1 from rfl, List.append_assoc, List.append_assoc, List.append_assoc, getD_left (by omega)]
      refine getD_in (zero_in 1) (fun x hx => ?_) _
      have hc : ∀ l : Fin 4, ∀ x ∈ singles l.val (o l.val).path, InMerkle 1 x := fun l x hx => by
        rw [made_singles gd o msg ds hm l] at hx
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
        have hq := List.mem_range.1 hq
        unfold singleLen at hq
        fin_cases l <;> dsimp at hq
        · have : htHeight 0 = 9 ∧ htDbl 0 = 8 := by decide
          omega
        · have hsh : shallow 1 (gd.pos.leafAt 1) = 0 ∧ q = 0 := by
            have : htHeight 1 = 10 ∧ htDbl 1 = 8 := by decide
            omega
          have hlt : gd.pos.leafAt 1 < htDeep 1 := by
            by_contra hge; simp [shallow, Nat.le_of_not_lt hge] at hsh
          have hi : leafIdx 1 (gd.pos.leafAt 1) / 2 ^ (1 + 0) ^^^ 1 < htCalls (1 : Fin 4).val 0 := by
            have hdeep : htDeep 1 = 896 := rfl
            have hcalls : htCalls (1 : Fin 4).val 0 = 448 := rfl
            have hidx : leafIdx 1 (gd.pos.leafAt 1) = gd.pos.leafAt 1 := if_neg (Nat.not_le.2 hlt)
            rw [hidx, xor_one_eq]; split_ifs <;> omega
          change InMerkle 1 (htVal v 1 (treeAt 1 gd.pos) (shallow 1 (gd.pos.leafAt 1) + (1 + q)) (leafIdx 1 (gd.pos.leafAt 1) / 2 ^ (1 + q) ^^^ 1))
          rw [hsh.1, hsh.2]
          unfold htVal
          split_ifs with hk
          · simp only [htNode, dif_pos hi]
            exact inMerkle_merkleNodeOf 1 _
          · exact zero_in 1
        · have : htHeight 2 = 9 ∧ htDbl 2 = 8 := by decide
          omega
        · have hsh : shallow 3 (gd.pos.leafAt 3) = 0 ∧ q = 0 := by
            have : htHeight 3 = 9 ∧ htDbl 3 = 7 := by decide
            omega
          change InMerkle (htLeafExtra (3 : Fin 4).val) (htVal v 3 (treeAt 3 gd.pos) (shallow 3 (gd.pos.leafAt 3) + (1 + q)) _)
          exact htVal_inA v 3 (treeAt 3 gd.pos) _ (by omega)
      unfold sendS at hx
      simp only [List.mem_append] at hx
      rcases hx with (((hx | hx) | hx) | hx) | hx
      · obtain ⟨q, _, rfl⟩ := List.mem_map.1 hx
        exact ownerVal_in v _ _ _
      · exact hc 0 x hx
      · exact hc 1 x hx
      · exact hc 2 x hx
      · exact hc 3 x hx
    · rw [show wireMerkleExtra j.val = 1 from rfl, List.append_assoc, List.append_assoc, List.append_assoc, getD_right (j := j.val - 6) h6 (by omega)]
      refine getD_in (zero_in 1) (fun x hx => ?_) _
      have hc : ∀ l : Fin 4, ∀ x ∈ sendD o l.val, InMerkle 1 x := fun l x hx => by
        rw [sendD_eq gd o msg ds hm l] at hx
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
        have hq := List.mem_range.1 hq
        have hp := path_len gd.pos l.val l.isLt
        have hq' : q < htDbl l.val := by
          split_ifs at hq with h3
          · have : htDbl l.val = 7 := by rw [h3]; rfl
            omega
          · exact hq
        exact htVal_in1 v l _ _ (by omega) (by omega)
      simp only [List.mem_append] at hx
      rcases hx with hx | hx | hx | hx
      · exact hc 0 x hx
      · exact hc 1 x hx
      · exact hc 2 x hx
      · exact hc 3 x hx

end

/-! ### The signer -/

theorem eval_elimr {h : Hash} {β γ : Type} {n : Nat} {m : OracleComp HashSpec (Option β)} {f : β → OracleComp HashSpec (Nat ⊕ γ)} {o : γ}
    (e : evalWithAnswerFn h (m >>= fun r => r.elim (pure (.inl n)) f) = .inr o) : ∃ x, evalWithAnswerFn h m = some x ∧ evalWithAnswerFn h (f x) = .inr o := by
  rw [evalWithAnswerFn_bind] at e
  rcases hm : evalWithAnswerFn h m with _ | x
  · rw [hm] at e; cases e
  · rw [hm] at e; exact ⟨x, rfl, e⟩

theorem signAttemptM_eq (sk : BitVec 128) (lv3 : List (List Node)) (r : RVal) (gd : GoodDigest) : signAttemptM sk lv3 r gd =
    ftsSignM sk gd >>= fun f => signLayerM sk lv3 gd.pos 0 f.1 >>= fun x => x.elim (pure (.inl 0)) fun o0 =>
      signLayerM sk lv3 gd.pos 1 o0.top >>= fun x => x.elim (pure (.inl 1)) fun o1 =>
      signLayerM sk lv3 gd.pos 2 o1.top >>= fun x => x.elim (pure (.inl 2)) fun o2 =>
      signLayerM sk lv3 gd.pos 3 o2.top >>= fun x => x.elim (pure (.inl 3)) fun o3 =>
      pure (.inr (encodeSig (mkSig r (topSib lv3 gd.pos.lf3.val) f.2.1 (fun l => [o0, o1, o2, o3].getD l o3) f.2.2.1 f.2.2.2))) := by
  unfold signAttemptM
  congr 1; funext f
  dsimp only
  congr 1; funext x; rcases x with _ | o0; · rfl
  dsimp only [Option.elim]
  congr 1; funext x; rcases x with _ | o1; · rfl
  dsimp only
  congr 1; funext x; rcases x with _ | o2; · rfl
  dsimp only
  congr 1; funext x; rcases x with _ | o3 <;> rfl

/-- What a signature for digest `gd` and salt `r` consists of. -/
def Signed (h : Hash) (v : CircuitVals) (gd : GoodDigest) (r : RVal) (sig : Sig) : Prop :=
  ∃ (o : Nat → LayerOut) (msg : Fin 4 → Node × Node) (ds : Fin 4 → List Nat), (∀ l, Made h v gd.pos l (msg l) (o l.val) (ds l)) ∧
    msg 0 = (ownerVal v (posFin gd.pos) (gd.pos.uLog - 1) 0, ownerVal v (posFin gd.pos) (gd.pos.uLog - 1) 1) ∧
    msg 1 = (o 0).top ∧ msg 2 = (o 1).top ∧ msg 3 = (o 2).top ∧ sig = encodeSig (outSig v gd r o)

section
variable {h : Hash} {v : CircuitVals} (ha : SiteAgrees h v) (sk : BitVec 128) (hst : ∀ l tree, TreeStarts h sk v l tree)
  (hg : ∀ pos, GuardStarts h sk v pos)
include ha hst hg

theorem signAttemptM_signed (r : RVal) (gd : GoodDigest) (sig : Sig) (e : evalWithAnswerFn h (signAttemptM sk (rows v 3 gd.pos) r gd) = .inr sig) :
    Signed h v gd r sig := by
  rw [signAttemptM_eq, evalWithAnswerFn_bind, eval_ftsSignM ha sk gd (hg _)] at e
  obtain ⟨o0, e0, e⟩ := eval_elimr e
  obtain ⟨o1, e1, e⟩ := eval_elimr e
  obtain ⟨o2, e2, e⟩ := eval_elimr e
  obtain ⟨o3, e3, e⟩ := eval_elimr e
  rw [evalWithAnswerFn_pure, Sum.inr.injEq] at e
  obtain ⟨d0, m0⟩ := signLayerM_made ha sk hst gd.pos 0 _ o0 e0
  obtain ⟨d1, m1⟩ := signLayerM_made ha sk hst gd.pos 1 _ o1 e1
  obtain ⟨d2, m2⟩ := signLayerM_made ha sk hst gd.pos 2 _ o2 e2
  obtain ⟨d3, m3⟩ := signLayerM_made ha sk hst gd.pos 3 _ o3 e3
  refine ⟨fun l => [o0, o1, o2, o3].getD l o3, ![_, o0.top, o1.top, o2.top], ![d0, d1, d2, d3], fun l => ?_, rfl, rfl, rfl, rfl, e.symm⟩
  match l with
  | 0 => exact m0
  | 1 => exact m1
  | 2 => exact m2
  | 3 => exact m3

omit ha hst hg in
theorem digestTarget {t : Nat → Nat} {a : BitVec 256} {gd : GoodDigest} (e : decodeHMsgTarget t a = some gd) : decodeHMsg a = some (gd, t gd.pos.lf3.val) := by
  unfold decodeHMsgTarget at e
  rcases hd : decodeHMsg a with _ | ⟨g, c⟩
  · rw [hd] at e; cases e
  · rw [hd] at e
    dsimp only at e
    split_ifs at e with hc
    rw [Option.some.injEq] at e
    subst e; rw [hc]

theorem signLoopM_signed (msg : Message) (r0 : RVal) (lv3 : List (List Node)) (hlv : ∀ p, lv3 = rows v 3 p) (sig : Sig) : ∀ fuel trial rej bad3 bad2,
    evalWithAnswerFn h (signLoopM sk msg lv3 r0 fuel trial rej bad3 bad2) = some sig →
    ∃ r gd, decodeHMsg (h (wireHMsg r msg)) = some (gd, (authTopStrip (topSib (rows v 3 gd.pos) gd.pos.lf3.val)).2) ∧ Signed h v gd r sig := by
  intro fuel
  induction fuel with
  | zero => intro trial rej bad3 bad2 e; rw [signLoopM, evalWithAnswerFn_pure] at e; cases e
  | succ fuel ih =>
    intro trial rej bad3 bad2 e
    rw [signLoopM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at e
    rcases hd : decodeHMsgTarget (fun lf3 => (authTopStrip (topSib lv3 lf3)).2) (h (wireHMsg (rAt r0 trial) msg)) with _ | gd
    · rw [hd] at e; exact ih _ _ _ _ e
    · rw [hd] at e
      dsimp only at e
      by_cases hb : (bad3.contains gd.pos.lf3.val || bad2.contains (gd.pos.lf3.val, gd.pos.lf2.val)) = true
      · rw [if_pos hb] at e; exact ih _ _ _ _ e
      · rw [if_neg hb, evalWithAnswerFn_bind] at e
        rcases hs : evalWithAnswerFn h (signAttemptM sk lv3 (rAt r0 trial) gd) with l | s
        · rw [hs] at e
          dsimp only at e
          by_cases hr : rej + 1 > REJ_CAP
          · rw [if_pos hr, evalWithAnswerFn_pure] at e; cases e
          · rw [if_neg hr] at e; exact ih _ _ _ _ e
        · rw [hs] at e
          dsimp only at e
          rw [evalWithAnswerFn_pure, Option.some.injEq] at e
          subst e
          have hd := digestTarget hd
          rw [hlv gd.pos] at hs hd
          exact ⟨_, gd, hd, signAttemptM_signed ha sk hst hg _ gd s hs⟩

end

/-! ### The verifier -/

/-- A run of the verifier in which every step succeeds. -/
theorem verify_run {h : Hash} {pk : PublicKey} {msg : Message} {sig : Sig} {sg : ParsedSig} {r : RVal} {gd : GoodDigest} {c : Nat} {t : Node}
    {m0 m1 m2 m3 m4 : Node × Node} {a0 a1 a2 raw : BitVec 256} (h1 : decodeSig sig = some sg) (h2 : sg.r = r) (h3 : decodeHMsg (h (wireHMsg r msg)) = some (gd, c))
    (h4 : authTopJoin sg.authTopRem c = some t) (h5 : evalWithAnswerFn h (ftsVerifyM gd sg) = m0)
    (l0 : evalWithAnswerFn h (verifyLayerM gd.pos sg t 0 m0) = some (m1, a0)) (l1 : evalWithAnswerFn h (verifyLayerM gd.pos sg t 1 m1) = some (m2, a1))
    (l2 : evalWithAnswerFn h (verifyLayerM gd.pos sg t 2 m2) = some (m3, a2)) (l3 : evalWithAnswerFn h (verifyLayerM gd.pos sg t 3 m3) = some (m4, raw)) :
    evalWithAnswerFn h (verifyIdeal pk msg sig) = (pkRootOf raw == pk) := by
  subst h2
  unfold verifyIdeal
  simp only [h1, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, h3, h4, h5, l0, l1, l2, l3, evalWithAnswerFn_pure]

theorem verify_signed {h : Hash} {v : CircuitVals} (ha : SiteAgrees h v) (hst : ∀ c, InChain (v.st c)) (msg : Message) (r : RVal) (gd : GoodDigest) (sig : Sig)
    (hd : decodeHMsg (h (wireHMsg r msg)) = some (gd, (authTopStrip (topSib (rows v 3 gd.pos) gd.pos.lf3.val)).2)) (hs : Signed h v gd r sig) :
    evalWithAnswerFn h (verifyIdeal (pkRootOf (v.av topRootSite)) msg sig) = true := by
  obtain ⟨o, m, ds, hm, e0, e1, e2, e3, rfl⟩ := hs
  have hl := fun l => eval_verifyLayerM ha gd.pos (outSig v gd r o) _ l (m l) (ds l) _ (out_layerOk gd r o m ds hm l)
  have l0 := hl 0; have l1 := hl 1; have l2 := hl 2; have l3 := hl 3
  rw [if_neg (by decide), ← (hm 0).top (by decide)] at l0
  rw [if_neg (by decide), ← (hm 1).top (by decide)] at l1
  rw [if_neg (by decide), ← (hm 2).top (by decide)] at l2
  rw [if_pos (by decide)] at l3
  rw [e0] at l0; rw [e1] at l1; rw [e2] at l2; rw [e3] at l3
  change evalWithAnswerFn h (verifyLayerM gd.pos (outSig v gd r o) _ 0 _) = some ((o 0).top, _) at l0
  change evalWithAnswerFn h (verifyLayerM gd.pos (outSig v gd r o) _ 1 (o 0).top) = some ((o 1).top, _) at l1
  change evalWithAnswerFn h (verifyLayerM gd.pos (outSig v gd r o) _ 2 (o 1).top) = some ((o 2).top, _) at l2
  change evalWithAnswerFn h (verifyLayerM gd.pos (outSig v gd r o) _ 3 (o 2).top) = _ at l3
  have hf := eval_ftsVerifyM ha gd (outSig v gd r o) (out_ftsOk gd r o m ds hm)
  have hr : (outSig v gd r o).r = r := rfl
  have hj : authTopJoin (outSig v gd r o).authTopRem (authTopStrip (topSib (rows v 3 gd.pos) gd.pos.lf3.val)).2 = some (topSib (rows v 3 gd.pos) gd.pos.lf3.val) :=
    authTop_join (topSib_in v gd.pos)
  have hdec := decode_encode (out_encodable hst gd r o m ds hm)
  generalize encodeSig (outSig v gd r o) = sig at hdec ⊢
  generalize outSig v gd r o = sg at *
  exact (verify_run hdec hr hd hj hf l0 l1 l2 l3).trans (beq_self_eq_true _)

/-- The statement for any number of digests tried. The real number is a big numeral that Lean must not unfold. -/
theorem verify_fuel (fuel : Nat) (h : Hash) (sk : SecretKey) (msg : Message) (sig : Sig) (hs : evalWithAnswerFn h (signWithFuel fuel sk msg) = some sig) :
    evalWithAnswerFn h (verifyIdeal (evalWithAnswerFn h (keygenIdeal sk)) msg sig) = true := by
  have ha : SiteAgrees h (honestVals h (skSeedOf sk)) := circuitOf_agrees h _ _
  have ht := eval_htTreeM ha (skSeedOf sk) 3 ⟨0, by decide⟩ none [] (fun _ _ => rfl) (fun _ _ => Nat.zero_le _) (fun _ hp => by cases hp)
  have hk : signWithFuel fuel sk msg = htTreeM (skSeedOf sk) (3 : Fin 4).val (⟨0, by decide⟩ : TreeN (3 : Fin 4).val).val none [] >>= fun x =>
    hQuery (wirePrfMsg (skPrfOf sk) msg) >>= fun a => signLoopM (skSeedOf sk) msg x.1 (rOfAns a) fuel 0 0 [] [] := rfl
  rw [hk, evalWithAnswerFn_bind, ht, evalWithAnswerFn_bind] at hs
  obtain ⟨r, gd, hd, hsig⟩ := signLoopM_signed ha (skSeedOf sk) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) msg _ _
    (fun p => by unfold rows; rw [tree3]) sig _ _ _ _ _ hs
  rw [keygenIdeal_eq_circuit]
  exact verify_signed ha (fun c => inChain_startOf _ _ _) msg r gd sig hd hsig

/-- **Whenever the signer returns a signature, the verifier accepts it**, for every hash, key and message. -/
theorem verify_sign_proof (h : Hash) (sk : SecretKey) (msg : Message) (sig : Sig) (hs : evalWithAnswerFn h (signIdeal sk msg) = some sig) :
    evalWithAnswerFn h (verifyIdeal (evalWithAnswerFn h (keygenIdeal sk)) msg sig) = true := by
  unfold signIdeal at hs
  exact verify_fuel _ h sk msg sig hs

end ShrincsGolfCandidate.S2795.Correct
