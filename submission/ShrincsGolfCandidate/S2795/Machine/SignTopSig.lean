import ShrincsGolfCandidate.S2795.Machine.SignTopInv

/-! # Lane S0: the signature of a successful attempt, in memory and encodable -/

namespace ShrincsGolfCandidate.S2795.Machine.SgTop

set_option linter.unusedSectionVars false

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Correct
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

/-! ### Layers -/

theorem search_in {β : Type} (inp : Nat → Query) (dec : BitVec 256 → Option β) (ok : β → Bool) : ∀ fuel ctr k,
    Leaves (fun r => ∀ x, r = some x → x.1 < ctr + fuel) (searchSkipM inp dec ok fuel ctr k)
  | 0, _, _ => lv_pure fun _ h => by cases h
  | fuel + 1, ctr, k => by
    have ih := fun k => lv_mono (search_in inp dec ok fuel (ctr + 1) k) (Q := fun r => ∀ x, r = some x → x.1 < ctr + (fuel + 1)) fun r h x hx => by have := h x hx; omega
    refine lv_bind (lv_true _) fun a _ => ?_
    cases dec a with
    | none => exact ih k
    | some v =>
      dsimp only
      split
      · exact lv_pure fun x hx => by cases hx; dsimp only; omega
      · cases k with
        | zero => exact lv_pure fun _ h => by cases h
        | succ k => exact ih k

/-- What a successful layer returns. -/
structure Fine (p : HTPos) (l : Nat) (o : LayerOut) : Prop where
  ctr : o.ctr < htMaxCtr l
  rem : o.a0Rem < htAuth0HiRadix l * 2 ^ 104
  ch : ChOk l o.chains
  path : ∃ lv, TreeOk l lv ∧ o.path = authPath lv l (p.leafAt l)

theorem row_in {l k : Nat} {r : List Node} (h : RowOk l k r) (i : Nat) : InMerkle 0 (r.getD i 0) ∧ (htHeight l ≤ k + htDbl l → InMerkle 1 (r.getD i 0)) :=
  getD_in (P := fun x => InMerkle 0 x ∧ (htHeight l ≤ k + htDbl l → InMerkle 1 x)) ⟨zero_in 0, fun _ => zero_in 1⟩ h i

theorem path_in {l : Nat} {lv : List (List Node)} (h : TreeOk l lv) (lf : Nat) : ∀ x ∈ authPath lv l lf, InMerkle 0 x := fun x hx => by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
  exact (row_in (h _ (by have := List.mem_range.1 hj; omega)) _).1

theorem elim_in {β γ : Type} {P : β → Prop} {Q : γ → Prop} {m : OracleComp HashSpec (Option β)} {f : β → OracleComp HashSpec (Option γ)}
    (h : Leaves (fun r => ∀ x, r = some x → P x) m) (hf : ∀ x, P x → Leaves (fun r => ∀ o, r = some o → Q o) (f x)) :
    Leaves (fun r => ∀ o, r = some o → Q o) (m >>= fun r => r.elim (pure none) f) :=
  lv_bind h fun r hr => by
    cases r with
    | none => exact lv_pure fun _ h => by cases h
    | some x => exact hf x (hr x rfl)

theorem leafAt_lt (p : HTPos) : ∀ l < 4, p.leafAt l < htN l := fun l hl => by have := p.lt; interval_cases l <;> simp only [HTPos.leafAt, htN] <;> omega

theorem layer_in (seed : BitVec 128) (lv3 : List (List Node)) (h3 : TreeOk 3 lv3) (p : HTPos) (l : Nat) (hl : l < 4) (msg : Node × Node) :
    Leaves (fun r => ∀ o, r = some o → Fine p l o) (signLayerM seed lv3 p l msg) := by
  by_cases h : l = 3
  · subst h
    rw [signLayerM_top]
    refine elim_in (search_in _ _ _ _ _ _) fun x hx => lv_bind (lv_true _) fun co _ =>
      lv_bind (lv_seq' 0 _ _ fun c => htChain_in _ _ _ _ _ _ _ (inChain_startOf _ _ _)) fun cs hcs => lv_pure ?_
    rintro _ ⟨⟩
    exact ⟨by simpa using hx, auth0_rem (by decide) (getD_in (zero_in 0) (path_in h3 _) 0), hcs, lv3, h3, rfl⟩
  · rw [signLayerM_low _ _ _ h]
    refine lv_bind (lv_true _) fun co _ => lv_bind (htLeaf_in _ _ _ _ _) fun s hs => elim_in (search_in _ _ _ _ _ _) fun x hx =>
      lv_bind (htTree_in seed l _ hl _ _ fun q hq => by cases hq; exact hs.1) fun t ht => lv_pure ?_
    rintro _ ⟨⟩
    exact ⟨by simpa using hx, auth0_rem hl hs.1, ht.2 _ (leafAt_lt p l hl) fun q hq => by cases hq; exact Red.xor_one_ne _, t.1, ht.1, rfl⟩

theorem layers_in (seed : BitVec 128) (lv3 : List (List Node)) (h3 : TreeOk 3 lv3) (p : HTPos) : ∀ n l msg, l + n ≤ 4 →
    Leaves (fun r => ∀ os, r = .inr os → ∀ j < n, Fine p (l + j) (os.getD j ⟨0, 0, [], [], (0, 0)⟩)) (signLayersM seed lv3 p n l msg)
  | 0, _, _, _ => lv_pure fun _ _ _ h => absurd h (Nat.not_lt_zero _)
  | n + 1, l, msg, hn => by
    refine lv_bind (layer_in seed lv3 h3 p l (by omega) msg) fun r hr => ?_
    cases r with
    | none => exact lv_pure fun _ h => by cases h
    | some o =>
      refine lv_bind (layers_in seed lv3 h3 p n (l + 1) o.top (by omega)) fun r' hr' => ?_
      cases r' with
      | inl k => exact lv_pure fun _ h => by cases h
      | inr os =>
        refine lv_pure fun os' h j hj => ?_
        cases h
        cases j with
        | zero => exact hr o rfl
        | succ j => have := hr' os rfl j (by omega); rwa [show l + 1 + j = l + (j + 1) by omega] at this

/-! ### The parsed signature -/

theorem ChOk.len {l : Nat} {c : List Node} (h : ChOk l c) : c.length = htL l := h.1

section
variable {gd : GoodDigest} {r : RVal} {tsb g : Node} {eds fp : List Node} {o : Nat → LayerOut}
  (hf : FtsFine gd.pos g eds fp) (ho : ∀ l < 4, Fine gd.pos l (o l))
include hf ho

theorem sig_edge {i : Nat} (hi : i < 46) : (mkSig r tsb g o eds fp).chainLike (1 + i) = eds.getD i 0 := by
  unfold ParsedSig.chainLike
  rw [if_neg (by omega), dif_pos (show 1 + i - 1 < N_CHAINS by unfold N_CHAINS; omega)]
  change (eds ++ _ ++ _ ++ _ ++ _).getD (1 + i - 1) 0 = _
  rw [Nat.add_sub_cancel_left, List.append_assoc, List.append_assoc, List.append_assoc, getD_left (by rw [hf.el]; exact hi)]

theorem sig_chain {l c : Nat} (hl : l < 4) (hc : c < htL l) : (mkSig r tsb g o eds fp).chainLike (1 + htChainOff l + c) = (o l).chains.getD c 0 := by
  have hb : htChainOff l + c < 132 := by
    have : ∀ l < 4, htChainOff l + htL l ≤ 132 := by decide
    have := this l hl; omega
  unfold ParsedSig.chainLike
  rw [if_neg (by omega), dif_pos (show 1 + htChainOff l + c - 1 < N_CHAINS by unfold N_CHAINS; omega)]
  have e := block_getD eds [] (fun l => (o l).chains) htChainOff htL hf.el (fun _ _ => rfl) (fun l hl => (ho l hl).ch.1) hl hc
  rw [List.append_nil] at e
  rw [← e]
  change (eds ++ _ ++ _ ++ _ ++ _).getD (1 + htChainOff l + c - 1) 0 = _
  rw [show 1 + htChainOff l + c - 1 = htChainOff l + c by omega]

omit hf in
theorem paths {l : Nat} (hl : l < 4) : ∃ F : Nat → Node, (o l).path = (List.range (singleLen gd.pos l + htDbl l + 1)).map F ∧
    (∀ j < singleLen gd.pos l + htDbl l + 1, InMerkle 0 (F j)) ∧ ∀ j < htDbl l, InMerkle 1 (F (1 + singleLen gd.pos l + j)) := by
  obtain ⟨lv, h1, h2⟩ := (ho l hl).path
  have hp := path_len gd.pos l hl
  refine ⟨fun j => (lv.getD (shallow l (gd.pos.leafAt l) + j) []).getD (leafIdx l (gd.pos.leafAt l) / 2 ^ j ^^^ 1) 0, ?_, fun j hj => ?_, fun j hj => ?_⟩
  · rw [h2, authPath, show htHeight l - shallow l (gd.pos.leafAt l) = singleLen gd.pos l + htDbl l + 1 by omega]
  · exact (row_in (h1 _ (by omega)) _).1
  · exact (row_in (h1 _ (by omega)) _).2 (by omega)

omit ho in
theorem fp_sh : fp.length - 4 = gd.pos.sh := by rw [hf.pl]; unfold HTPos.uLog; omega

/-- The 2 single nodes, then the 4 doubled BGS nodes, then the 30 doubled HT nodes. -/
theorem head_len : (fp.take gd.pos.sh ++ singles 0 (o 0).path ++ singles 1 (o 1).path ++ singles 2 (o 2).path ++ singles 3 (o 3).path).length = 2 := by
  have hl : ∀ l < 4, (singles l (o l).path).length = singleLen gd.pos l := fun l hl => by
    obtain ⟨F, h, -⟩ := paths ho hl
    rw [h, singles_eq, List.length_map, List.length_range]
  have h4 := singleOff_four gd.pos
  simp only [singleOff, N_SINGLE] at h4
  have hsh : (fp.take gd.pos.sh).length = gd.pos.sh := by rw [List.length_take, hf.pl]; unfold HTPos.uLog; omega
  simp only [List.length_append, hl 0 (by decide), hl 1 (by decide), hl 2 (by decide), hl 3 (by decide), hsh]
  exact h4

theorem head6_len : (fp.take gd.pos.sh ++ singles 0 (o 0).path ++ singles 1 (o 1).path ++ singles 2 (o 2).path ++ singles 3 (o 3).path ++ fp.drop gd.pos.sh).length = 6 := by
  rw [List.length_append, head_len hf ho, List.length_drop, hf.pl]; unfold HTPos.uLog; omega

def dbls (o : Nat → LayerOut) (l : Nat) : List Node := if l = 3 then (doubles 3 (o 3).path).take (htDbl 3 - 1) else doubles l (o l).path

omit ho in
theorem sig_node {j : Nat} (hj : j < 36) : (mkSig r tsb g o eds fp).node j =
    (fp.take gd.pos.sh ++ singles 0 (o 0).path ++ singles 1 (o 1).path ++ singles 2 (o 2).path ++ singles 3 (o 3).path ++
      fp.drop gd.pos.sh ++ dbls o 0 ++ dbls o 1 ++ dbls o 2 ++ dbls o 3).getD j 0 := by
  have e0 : dbls o 0 = doubles 0 (o 0).path := if_neg (by decide)
  have e1 : dbls o 1 = doubles 1 (o 1).path := if_neg (by decide)
  have e2 : dbls o 2 = doubles 2 (o 2).path := if_neg (by decide)
  have e3 : dbls o 3 = (doubles 3 (o 3).path).take (htDbl 3 - 1) := if_pos rfl
  unfold ParsedSig.node; rw [dif_pos hj, e0, e1, e2, e3]
  change (let sh := fp.length - 4; (fp.take sh ++ _ ++ _ ++ _ ++ _ ++ fp.drop sh ++ _ ++ _ ++ _ ++ _).getD j 0) = _
  rw [fp_sh hf]

theorem sig_low {j : Nat} (hj : j < 2) : (mkSig r tsb g o eds fp).node j =
    (fp.take gd.pos.sh ++ singles 0 (o 0).path ++ singles 1 (o 1).path ++ singles 2 (o 2).path ++ singles 3 (o 3).path).getD j 0 := by
  have := head_len hf ho
  rw [sig_node hf (by omega), List.append_assoc _ (fp.drop gd.pos.sh), List.append_assoc _ (fp.drop gd.pos.sh ++ _),
    List.append_assoc _ (fp.drop gd.pos.sh ++ _ ++ _), List.append_assoc _ (fp.drop gd.pos.sh ++ _ ++ _ ++ _), getD_left (by omega)]

theorem sig_fp_sng {j : Nat} (hj : j < gd.pos.sh) : (mkSig r tsb g o eds fp).node j = fp.getD j 0 := by
  have hsh2 : gd.pos.sh ≤ 2 := by unfold HTPos.sh shallow; split_ifs <;> omega
  have hlen : (fp.take gd.pos.sh).length = gd.pos.sh := by rw [List.length_take, hf.pl]; unfold HTPos.uLog; omega
  rw [sig_low hf ho (by omega), List.append_assoc, List.append_assoc, List.append_assoc, getD_left (by omega)]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj]

theorem sig_fp_dbl {j : Nat} (h1 : 2 ≤ j) (h2 : j < 6) : (mkSig r tsb g o eds fp).node j = fp.getD (gd.pos.sh + (j - 2)) 0 := by
  have h6 := head6_len hf ho
  have h2' := head_len hf ho
  rw [sig_node hf (by omega), List.append_assoc _ (dbls o 0), List.append_assoc _ (dbls o 0 ++ _), List.append_assoc _ (dbls o 0 ++ _ ++ _),
    getD_left (by omega), getD_right h2' (show j = 2 + (j - 2) by omega)]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem sOff_lt {l j : Nat} (hl : l < 4) (hj : j < singleLen gd.pos l) : singleOff gd.pos l + j < 2 := by
  have h4 := singleOff_four gd.pos
  simp only [singleOff, N_SINGLE] at h4
  interval_cases l <;> simp only [singleOff] <;> omega

theorem sig_single {l j : Nat} (hl : l < 4) (hj : j < singleLen gd.pos l) : (mkSig r tsb g o eds fp).node (singleOff gd.pos l + j) = (o l).path.getD (1 + j) 0 := by
  have hl' : ∀ l < 4, (singles l (o l).path).length = singleLen gd.pos l := fun l hl => by
    obtain ⟨F, h, -⟩ := paths ho hl
    rw [h, singles_eq, List.length_map, List.length_range]
  have hsh : (fp.take gd.pos.sh).length = gd.pos.sh := by rw [List.length_take, hf.pl]; unfold HTPos.uLog; omega
  rw [sig_low hf ho (sOff_lt hf ho hl hj)]
  have e := block_getD (fp.take gd.pos.sh) [] (fun l => singles l (o l).path) (singleOff gd.pos) (singleLen gd.pos) hsh (fun _ _ => rfl) hl' hl hj
  rw [List.append_nil] at e
  obtain ⟨F, h, -⟩ := paths ho hl
  refine e.trans ?_
  rw [h, singles_eq, Red.getD_map_range _ _ hj, Red.getD_map_range _ _ (by omega)]

omit hf in
theorem dbls_eq {l : Nat} (hl : l < 4) : ∃ F : Nat → Node, (∀ j < htDbl l, InMerkle 1 (F j) ∧ (o l).path.getD (1 + singleLen gd.pos l + j) 0 = F j) ∧
    dbls o l = (List.range (if l = 3 then 6 else htDbl l)).map F := by
  obtain ⟨F, h, h0, h1⟩ := paths ho hl
  refine ⟨fun j => F (1 + singleLen gd.pos l + j), fun j hj => ⟨h1 j hj, ?_⟩, ?_⟩
  · rw [h, Red.getD_map_range _ _ (by omega)]
  · unfold dbls
    split
    · rename_i h3; subst h3
      rw [h, doubles_eq, ← List.map_take, List.take_range]; rfl
    · rw [h, doubles_eq]

theorem sig_dbl {l j : Nat} (hl : l < 4) (hj : j < if l = 3 then 6 else htDbl l) :
    (mkSig r tsb g o eds fp).node (dblOff l + j) = (o l).path.getD (1 + singleLen gd.pos l + j) 0 := by
  have hl' : ∀ l < 4, (dbls o l).length = if l = 3 then 6 else htDbl l := fun l hl => by
    obtain ⟨F, -, h⟩ := dbls_eq ho hl
    rw [h, List.length_map, List.length_range]
  have hoff : ∀ l < 4, dblOff l + (if l = 3 then 6 else htDbl l) ≤ 36 := by decide
  have hlt := hoff l hl
  rw [sig_node hf (lt_of_lt_of_le (Nat.add_lt_add_left hj _) hlt)]
  have e := block_getD _ [] (dbls o) (fun l => if l = 4 then 36 else dblOff l) (fun l => if l = 3 then 6 else htDbl l) (head6_len hf ho) (by decide) hl' hl hj
  rw [List.append_nil, if_neg (by omega)] at e
  obtain ⟨F, h1, h2⟩ := dbls_eq ho hl
  have h6 : (if l = 3 then 6 else htDbl l) ≤ htDbl l := by interval_cases l <;> decide
  rw [e, h2, Red.getD_map_range _ _ hj, (h1 j (by omega)).2]

omit hf ho in
/-- Where a path node comes from. -/
theorem node_cases (p : HTPos) {j : Nat} (hj : j < 36) : j < p.sh ∨ (∃ l < 4, ∃ i < singleLen p l, j = singleOff p l + i) ∨
    (2 ≤ j ∧ j < 6) ∨ ∃ l < 4, ∃ i < (if l = 3 then 6 else htDbl l), j = dblOff l + i := by
  by_cases h2 : j < 2
  · have h4 := singleOff_four p
    simp only [N_SINGLE] at h4
    by_cases h0 : j < singleOff p 0
    · exact Or.inl h0
    · refine Or.inr (Or.inl ?_)
      simp only [singleOff] at h4 h0
      by_cases h1 : j < singleOff p 1
      · exact ⟨0, by decide, j - singleOff p 0, by simp only [singleOff] at *; omega, by simp only [singleOff] at *; omega⟩
      by_cases h2' : j < singleOff p 2
      · exact ⟨1, by decide, j - singleOff p 1, by simp only [singleOff] at *; omega, by simp only [singleOff] at *; omega⟩
      by_cases h3 : j < singleOff p 3
      · exact ⟨2, by decide, j - singleOff p 2, by simp only [singleOff] at *; omega, by simp only [singleOff] at *; omega⟩
      · exact ⟨3, by decide, j - singleOff p 3, by simp only [singleOff] at *; omega, by simp only [singleOff] at *; omega⟩
  · by_cases h6 : j < 6
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, h6⟩))
    · refine Or.inr (Or.inr (Or.inr ?_))
      have : ∀ j < 36, ¬ j < 6 → ∃ l < 4, ∃ i < (if l = 3 then 6 else htDbl l), j = dblOff l + i := by decide
      exact this j hj h6

omit hf ho in
theorem chain_cases : ∀ i < 132, i < 46 ∨ ∃ l < 4, ∃ c < htL l, i = htChainOff l + c := by decide +kernel

theorem sig_encodable (ht : InMerkle 1 tsb) : Encodable (mkSig r tsb g o eds fp) := by
  refine ⟨fun l => (ho _ l.isLt).ctr, authTop_rem ht, fun l => (ho _ l.isLt).rem, hf.g, fun i => ?_, fun j => ?_⟩
  · have e : (mkSig r tsb g o eds fp).chains i = (mkSig r tsb g o eds fp).chainLike (1 + i.val) := by
      unfold ParsedSig.chainLike
      rw [if_neg (by omega), dif_pos (show 1 + i.val - 1 < N_CHAINS by have := i.isLt; omega)]
      exact congrArg _ (Fin.ext (by simp))
    rw [e]
    rcases chain_cases i.val i.isLt with h | ⟨l, hl, c, hc, h⟩
    · rw [sig_edge hf ho h]; exact getD_in zero_chain hf.e _
    · rw [h, ← Nat.add_assoc, sig_chain hf ho hl hc]; exact getD_in zero_chain (ho l hl).ch.2 _
  · have e : (mkSig r tsb g o eds fp).merkle j = (mkSig r tsb g o eds fp).node j.val := by unfold ParsedSig.node; rw [dif_pos j.isLt]
    have hx : ∀ {x : Node}, InMerkle 1 x → InMerkle (wireMerkleExtra j.val) x := fun h => by
      unfold wireMerkleExtra; split
      · exact lt_of_lt_of_le h (merkleRadix_le 1)
      · exact h
    have hs : j.val < 2 → ∀ {x : Node}, InMerkle 0 x → InMerkle (wireMerkleExtra j.val) x := fun h _ h' => by rw [wireMerkleExtra, if_pos h]; exact h'
    rw [e]
    rcases node_cases gd.pos j.isLt with h | ⟨l, hl, i, hi, h⟩ | ⟨h1, h2⟩ | ⟨l, hl, i, hi, h⟩
    · have hsh2 : gd.pos.sh ≤ 2 := by unfold HTPos.sh shallow; split_ifs <;> omega
      rw [sig_fp_sng hf ho h]; exact hs (by omega) (hf.p0 j.val (by unfold HTPos.uLog; omega))
    · refine hs (h ▸ sOff_lt hf ho hl hi) ?_
      obtain ⟨F, h1, h2, -⟩ := paths ho hl
      rw [h, sig_single hf ho hl hi, h1, Red.getD_map_range _ _ (by omega)]
      exact h2 _ (by omega)
    · rw [sig_fp_dbl hf ho h1 h2]
      exact hx (hf.p1 (gd.pos.sh + (j.val - 2)) (by unfold HTPos.uLog; omega) (by omega))
    · refine hx ?_
      obtain ⟨F, h1, -⟩ := dbls_eq ho hl
      have h6 : (if l = 3 then 6 else htDbl l) ≤ htDbl l := by interval_cases l <;> decide
      have := h1 i (by omega)
      rw [h, sig_dbl hf ho hl hi, this.2]; exact this.1

/-- Memory of a successful attempt. -/
theorem sig_inMem {s : MachineState} (h0 : s.getMem ADDR_R97 = r.extractLsb' 0 64) (h1 : s.getMem (ADDR_R97 + 8#64) = (r.extractLsb' 64 32).setWidth 64)
    (hc : W2At s ADDR_CARRY (authTopStrip tsb).1) (hg : NodeAt s (BitVec.ofNat 64 (slotA 0)) g)
    (he : ∀ i < 46, NodeAt s (BitVec.ofNat 64 (slotA (1 + i))) (eds.getD i 0))
    (hp : ∀ k < gd.pos.uLog, NodeAt s (BitVec.ofNat 64 (mnodeA (if k < gd.pos.sh then k else 2 + (k - gd.pos.sh)))) (fp.getD k 0))
    (hl : ∀ l < 4, LayerInMem s gd.pos l (o l)) : SigInMem s (mkSig r tsb g o eds fp) where
  r0 := h0
  r1 := h1
  ctr l := (hl _ l.isLt).ctr
  carried c hc' := by
    cases c with
    | zero => exact hc
    | succ l =>
      have := (hl l (by omega)).rem
      unfold ParsedSig.carried
      rw [if_neg (by omega), dif_pos (by omega)]
      exact this
  chains i hi := by
    cases i with
    | zero => exact hg
    | succ i =>
      rw [Nat.add_comm i 1]
      rcases chain_cases i (by omega) with h | ⟨l, hl', c, hc, h⟩
      · rw [sig_edge hf ho h]; exact he i h
      · rw [h, ← Nat.add_assoc, sig_chain hf ho hl' hc]; exact (hl l hl').chains c hc
  nodes j hj := by
    rcases node_cases gd.pos hj with h | ⟨l, hl', i, hi, h⟩ | ⟨h1, h2⟩ | ⟨l, hl', i, hi, h⟩
    · rw [sig_fp_sng hf ho h]
      have := hp j (by unfold HTPos.uLog; omega)
      rwa [if_pos h] at this
    · rw [h, sig_single hf ho hl' hi]; exact (hl l hl').single i hi
    · rw [sig_fp_dbl hf ho h1 h2]
      have := hp (gd.pos.sh + (j - 2)) (by unfold HTPos.uLog; omega)
      rwa [if_neg (by omega), show 2 + (gd.pos.sh + (j - 2) - gd.pos.sh) = j by omega] at this
    · have h6 : (if l = 3 then 6 else htDbl l) ≤ htDbl l := by interval_cases l <;> decide
      rw [h, sig_dbl hf ho hl' hi]; exact (hl l hl').double i (by omega)

end

end ShrincsGolfCandidate.S2795.Machine.SgTop
