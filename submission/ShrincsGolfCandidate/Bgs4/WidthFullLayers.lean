import ShrincsGolfCandidate.Bgs4.WidthFullDefs

/-! Addressed finite-table reprogramming for the variable-width BGS circuit.
The proof is adapted from the five-layer argument in competition entry #167.
Every stored circuit answer is raw and uniformly distributed on 256 bits. -/
namespace ShrincsGolfCandidate.Bgs4.WidthFull
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Wire Codebook Scheme Security Security.FiniteTable Security.Circuit Security.BlindGame
open scoped BigOperators ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1600000
theorem uniform_combinePrfAns :
    𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun lo =>
        ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun hi => pure (combinePrfAns lo hi)] =
      𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256))] := by
  apply evalSPMF_ext; intro y
  rw [probOutput_bind_eq_tsum, probOutput_uniformSample, card_bitVec_any 256]
  have hlo : ∀ lo : BitVec 128,
      Pr[= y | ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun hi => pure (combinePrfAns lo hi)] =
      if lo = y.extractLsb' 0 128 then ((2 ^ 128 : Nat) : ENNReal)⁻¹ else 0 := by
    intro lo
    rw [probOutput_bind_eq_tsum]
    by_cases h : lo = y.extractLsb' 0 128
    · subst h
      rw [if_pos rfl, tsum_eq_single (y.extractLsb' 128 128)]
      · have hre : combinePrfAns (y.extractLsb' 0 128) (y.extractLsb' 128 128) = y := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi'
          simp only [combinePrfAns, BitVec.getLsbD_append]
          by_cases h128 : i < 128
          · simp [h128]
          · simp [h128, show i - 128 < 128 by omega, show 128 + (i - 128) = i by omega]
        simp [hre, probOutput_uniformSample, card_bitVec_any 128]
      · intro hi hne
        have hne' : y ≠ combinePrfAns (y.extractLsb' 0 128) hi := fun heq => by
          have := congrArg (fun a => a.extractLsb' 128 128) heq
          simp at this
          exact hne this.symm
        simp [hne']
    · rw [if_neg h]
      refine ENNReal.tsum_eq_zero.mpr fun hi => ?_
      have hne' : y ≠ combinePrfAns lo hi := fun heq => by
        have := congrArg (fun a => a.extractLsb' 0 128) heq
        simp at this
        exact h this.symm
      simp [hne']
  simp_rw [hlo]
  rw [tsum_eq_single (y.extractLsb' 0 128) (fun lo hne => by simp [hne])]
  simp only [↓reduceIte, probOutput_uniformSample, card_bitVec_any 128]
  rw [← ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by finiteness))]
  congr 1; norm_cast

/-- Replacing the low 128 bits of a uniform 256-bit word with an independent uniform 128-bit word
    keeps the 256-bit word uniform. -/
theorem uniform_combinePrfAns_lo :
    𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun lo =>
        ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
        pure (combinePrfAns lo (y.extractLsb' 128 128))] =
      𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256))] := by
  have h1 : 𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun lo =>
      ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
      pure (combinePrfAns lo (y.extractLsb' 128 128))] =
      𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun lo =>
        ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun _lo0 =>
        ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun hi =>
        pure (combinePrfAns lo hi)] := by
    apply evalSPMF_bind_congr' _; intro lo
    simpa only [bind_assoc, pure_bind, extractHi_combinePrfAns] using
      evalSPMF_bind_left uniform_combinePrfAns.symm (fun y => pure (combinePrfAns lo (y.extractLsb' 128 128)))
  rw [h1]
  have h2 : 𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun lo =>
      ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun _lo0 =>
      ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun hi =>
      pure (combinePrfAns lo hi)] =
      𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun lo =>
        ($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun hi =>
        pure (combinePrfAns lo hi)] := by
    apply evalSPMF_bind_congr' _; intro lo
    exact evalSPMF_bind_const_of_probFailure_zero ($ᵗ BitVec 128) (by simp) _
  rw [h2]
  exact uniform_combinePrfAns

/-- Single-coordinate absorption into `tableDraw D`. -/
theorem tableDraw_update_absorb {α : Type} (D : Finset Query) (q : Query) (hq : q ∈ D)
    (k : (D → BitVec 256) → ProbComp α) :
    𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun v => tableDraw D >>= fun g =>
      k (Function.update g ⟨q, hq⟩ v)] =
      𝒮[tableDraw D >>= k] := by
  classical
  unfold tableDraw
  let _ : SampleableType (D → BitVec 256) := FiniteTable.tableSampler D
  have h := evalSPMF_uniformSample_bind_update (R := BitVec 256) (⟨q, hq⟩ : D)
  have he := congrArg (fun m => m >>= fun t => 𝒮[k t]) h
  simpa only [evalSPMF_bind, evalSPMF_pure, bind_assoc, pure_bind] using he

/-- Low-128-bit single-coordinate absorption into `tableDraw D`. -/
theorem tableDraw_update_lo_absorb {α : Type} (D : Finset Query) (q : Query) (hq : q ∈ D)
    (k : (D → BitVec 256) → ProbComp α) :
    𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun lo => tableDraw D >>= fun g =>
      k (Function.update g ⟨q, hq⟩ (combinePrfAns lo ((g ⟨q, hq⟩).extractLsb' 128 128)))] =
      𝒮[tableDraw D >>= k] := by
  have h1 : 𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun lo => tableDraw D >>= fun g =>
      k (Function.update g ⟨q, hq⟩ (combinePrfAns lo ((g ⟨q, hq⟩).extractLsb' 128 128)))] =
      𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun lo =>
        ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
        tableDraw D >>= fun g =>
        k (Function.update g ⟨q, hq⟩ (combinePrfAns lo (y.extractLsb' 128 128)))] := by
    apply evalSPMF_bind_congr' _; intro lo
    symm
    have hab := tableDraw_update_absorb D q hq (fun g =>
      k (Function.update g ⟨q, hq⟩ (combinePrfAns lo ((g ⟨q, hq⟩).extractLsb' 128 128))))
    have heq : ∀ (y : BitVec 256) (g : D → BitVec 256),
        Function.update (Function.update g ⟨q, hq⟩ y) ⟨q, hq⟩
          (combinePrfAns lo (((Function.update g ⟨q, hq⟩ y) ⟨q, hq⟩).extractLsb' 128 128)) =
        Function.update g ⟨q, hq⟩ (combinePrfAns lo (y.extractLsb' 128 128)) := by
      intro y g
      simp only [Function.update_self, Function.update_idem]
    simpa only [heq] using hab
  rw [h1]
  have h2 : 𝒮[($ᵗ BitVec 128 : ProbComp (BitVec 128)) >>= fun lo =>
      ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
      tableDraw D >>= fun g =>
      k (Function.update g ⟨q, hq⟩ (combinePrfAns lo (y.extractLsb' 128 128)))] =
      𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun v =>
        tableDraw D >>= fun g => k (Function.update g ⟨q, hq⟩ v)] := by
    simpa only [bind_assoc, pure_bind] using
      evalSPMF_bind_left uniform_combinePrfAns_lo (fun v => tableDraw D >>= fun g => k (Function.update g ⟨q, hq⟩ v))
  rw [h2]
  exact tableDraw_update_absorb D q hq k

def layer1 (D : Finset Query) (skSeed : BitVec 128) (sv : Seed → BitVec 128)
    (Q1 : List Query) (g : D → BitVec 256) : D → BitVec 256 :=
  match Q1 with
  | [] => g
  | q :: rest =>
      let g1 := layer1 D skSeed sv rest g
      if hq : q ∈ D then
        match prfFrame skSeed q with
        | some (s0, some s1) => Function.update g1 ⟨q, hq⟩ (combinePrfAns (sv s0) (sv s1))
        | some (s0, none) => Function.update g1 ⟨q, hq⟩ (combinePrfAns (sv s0) ((g1 ⟨q, hq⟩).extractLsb' 128 128))
        | none => g1
      else g1
def layer2 (D : Finset Query) (skPrf : BitVec 128)
    (rLo rHi : Message → BitVec 128) (L : List Message) (g : D → BitVec 256) : D → BitVec 256 :=
  match L with
  | [] => g
  | msg :: rest =>
      let g2 := layer2 D skPrf rLo rHi rest g
      let q := wirePrfMsg skPrf msg
      if hq : q ∈ D then Function.update g2 ⟨q, hq⟩ (combinePrfAns (rLo msg) (rHi msg)) else g2

def layer3 (mFts : Nat) (D : Finset Query) (rLo : Message → BitVec 128)
    (ftsRaw : Message → Fin mFts → BitVec 256) (L : List Message) (g : D → BitVec 256) :
    D → BitVec 256 :=
  match L with
  | [] => g
  | msg :: rest =>
      overlaySearchAux decodeHMsg (fun c => wireHMsg c (rLo msg) msg) D mFts 0 (ftsRaw msg)
        (layer3 mFts D rLo ftsRaw rest g)

def layer4 (mWots : Nat) (D : Finset Query) (nv : Site → Node)
    (wotsRaw : WotsLeaf → Fin mWots → BitVec 256) (L : List WotsLeaf) (g : D → BitVec 256) :
    D → BitVec 256 :=
  match L with
  | [] => g
  | w :: rest =>
      overlaySearchAux (WidthBook.decode w.l.val)
        (fun c => wireHWots w.l.val w.tree.val w.leaf.val c (nv (honestMsgSite w)))
        D (htSearchCap mWots w.l.val) 0
        (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) (wotsRaw w))
        (layer4 mWots D nv wotsRaw rest g)

theorem wireHMsg_inj_on_fuel {mFts : Nat} (hmFts : mFts < 2 ^ 32)
    (r : BitVec 128) (msg : Message)
    (i j : Fin mFts) (heq : wireHMsg (0 + i.val) r msg = wireHMsg (0 + j.val) r msg) : i = j := by
  simp only [Nat.zero_add] at heq
  have hi : i.val < 2 ^ 32 := lt_trans i.isLt hmFts
  have hj : j.val < 2 ^ 32 := lt_trans j.isLt hmFts
  exact Fin.ext (wireHMsg_inj hi hj heq).1

theorem wireHWots_inj_on_fuel {mWots k : Nat} (hmWots : mWots ≤ 2 ^ 24) (hk : k ≤ mWots)
    (w : WotsLeaf) (nd : Node)
    (i j : Fin k)
    (heq : wireHWots w.l.val w.tree.val w.leaf.val (0 + i.val) nd =
           wireHWots w.l.val w.tree.val w.leaf.val (0 + j.val) nd) : i = j := by
  simp only [Nat.zero_add] at heq
  have hi : i.val < 2 ^ 24 := lt_of_lt_of_le (lt_of_lt_of_le i.isLt hk) hmWots
  have hj : j.val < 2 ^ 24 := lt_of_lt_of_le (lt_of_lt_of_le j.isLt hk) hmWots
  have htr : w.tree.val < 2 ^ 64 :=
    lt_of_lt_of_le w.tree.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (le_trans (htTreeBits_le_27 w.l.val) (by decide)))
  have hlf : w.leaf.val < 4096 :=
    lt_of_lt_of_le w.leaf.isLt (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (htHeight_le_ten w.l.val)) (by decide))
  have hl : w.l.val < 16 := lt_trans w.l.isLt (by decide)
  exact Fin.ext (wireHWots_inj hl hl htr htr hlf hlf hi hj heq).2.2.2.1

theorem layer4_apply_eq {mWots : Nat} (hmWots : mWots ≤ 2 ^ 24)
    (D : Finset Query) (nv : Site → Node)
    (wotsRaw : WotsLeaf → Fin mWots → BitVec 256) (L : List WotsLeaf) (g : D → BitVec 256) (q : D) :
    layer4 mWots D nv wotsRaw L g q =
      match wotsFrame q.val with
      | some (w, c, nd) =>
          letI := Classical.propDecidable
          if h : w ∈ L ∧ nd = nv (honestMsgSite w) ∧
              inSearchPrefix (WidthBook.decode w.l.val) (htSearchCap mWots w.l.val)
                (vecPrefix (htSearchCap mWots w.l.val) (htSearchCap_le mWots w.l.val) (wotsRaw w)) c then
            wotsRaw w ⟨c, lt_of_lt_of_le h.2.2.1 (htSearchCap_le mWots w.l.val)⟩
          else g q
      | none => g q := by
  classical
  induction L with
  | nil =>
    unfold layer4
    cases wotsFrame q.val <;> simp
  | cons w rest ih =>
    unfold layer4
    let kw := htSearchCap mWots w.l.val
    have hkw : kw ≤ mWots := htSearchCap_le mWots w.l.val
    rw [overlaySearchAux_apply_eq (WidthBook.decode w.l.val) _ D kw 0
      (vecPrefix kw hkw (wotsRaw w)) _ (wireHWots_inj_on_fuel hmWots hkw w _) q]
    cases hw : wotsFrame q.val with
    | none =>
      have hnot : ¬ ∃ c : Fin kw, inSearchPrefix (WidthBook.decode w.l.val) kw (vecPrefix kw hkw (wotsRaw w)) c.val ∧
          q.val = wireHWots w.l.val w.tree.val w.leaf.val (0 + c.val) (nv (honestMsgSite w)) := by
        rintro ⟨c, _, heq⟩
        simp only [Nat.zero_add] at heq
        rw [heq, wotsFrame_wireHWots w] at hw
        cases hw
      rw [dif_neg hnot, ih, hw]
    | some p =>
      rcases p with ⟨w', c', nd'⟩
      dsimp only
      by_cases hhit : w' = w ∧ nd' = nv (honestMsgSite w) ∧
          inSearchPrefix (WidthBook.decode w.l.val) kw (vecPrefix kw hkw (wotsRaw w)) c'
      · rcases hhit with ⟨rfl, rfl, hcPref⟩
        have hqEq : q.val = wireHWots w'.l.val w'.tree.val w'.leaf.val c' (nv (honestMsgSite w')) :=
          (wireHWots_of_wotsFrame hw).1
        have hex : ∃ c : Fin kw, inSearchPrefix (WidthBook.decode w'.l.val) kw (vecPrefix kw hkw (wotsRaw w')) c.val ∧
            q.val = wireHWots w'.l.val w'.tree.val w'.leaf.val (0 + c.val) (nv (honestMsgSite w')) :=
          ⟨⟨c', hcPref.1⟩, hcPref, by simpa using hqEq⟩
        rw [dif_pos hex, dif_pos ⟨List.mem_cons_self, rfl, hcPref⟩]
        have hch : Classical.choose hex = ⟨c', hcPref.1⟩ :=
          wireHWots_inj_on_fuel hmWots hkw w' _ _ _ ((Classical.choose_spec hex).2.symm.trans (by simpa using hqEq))
        rw [hch]; rfl
      · have hnot : ¬ ∃ c : Fin kw, inSearchPrefix (WidthBook.decode w.l.val) kw (vecPrefix kw hkw (wotsRaw w)) c.val ∧
            q.val = wireHWots w.l.val w.tree.val w.leaf.val (0 + c.val) (nv (honestMsgSite w)) := by
          rintro ⟨c, hcPref, heq⟩
          simp only [Nat.zero_add] at heq
          have hc24 : c.val < 2 ^ 24 := lt_of_lt_of_le (lt_of_lt_of_le c.isLt hkw) hmWots
          rw [heq, wotsFrame_wireHWots w, Nat.mod_eq_of_lt hc24] at hw
          injection hw with hp; rcases Prod.mk.inj hp with ⟨rfl, hp2⟩
          rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
          exact hhit ⟨rfl, rfl, hcPref⟩
        rw [dif_neg hnot, ih, hw]; dsimp only
        by_cases hrest : w' ∈ rest ∧ nd' = nv (honestMsgSite w') ∧
            inSearchPrefix (WidthBook.decode w'.l.val) (htSearchCap mWots w'.l.val)
              (vecPrefix (htSearchCap mWots w'.l.val) (htSearchCap_le mWots w'.l.val) (wotsRaw w')) c'
        · rw [dif_pos hrest, dif_pos ⟨List.mem_cons_of_mem w hrest.1, hrest.2⟩]
        · have hnot' : ¬ (w' ∈ w :: rest ∧ nd' = nv (honestMsgSite w') ∧
              inSearchPrefix (WidthBook.decode w'.l.val) (htSearchCap mWots w'.l.val)
                (vecPrefix (htSearchCap mWots w'.l.val) (htSearchCap_le mWots w'.l.val) (wotsRaw w')) c') := by
            rintro ⟨hwm, hnd, hcp⟩
            rcases List.mem_cons.mp hwm with rfl | hwr
            · exact hhit ⟨rfl, hnd, hcp⟩
            · exact hrest ⟨hwr, hnd, hcp⟩
          rw [dif_neg hrest, dif_neg hnot']

theorem layer3_apply_eq {mFts : Nat} (hmFts : mFts < 2 ^ 32)
    (D : Finset Query) (rLo : Message → BitVec 128)
    (ftsRaw : Message → Fin mFts → BitVec 256) (L : List Message) (g : D → BitVec 256) (q : D) :
    layer3 mFts D rLo ftsRaw L g q =
      match hMsgFrame q.val with
      | some (c, r, msg) =>
          letI := Classical.propDecidable
          if h : msg ∈ L ∧ r = rLo msg ∧ inSearchPrefix decodeHMsg mFts (ftsRaw msg) c then
            ftsRaw msg ⟨c, h.2.2.1⟩
          else g q
      | none => g q := by
  classical
  induction L with
  | nil =>
    unfold layer3
    cases hMsgFrame q.val <;> simp
  | cons msg rest ih =>
    unfold layer3
    rw [overlaySearchAux_apply_eq decodeHMsg _ D mFts 0 (ftsRaw msg) _ (wireHMsg_inj_on_fuel hmFts _ _) q]
    cases hm : hMsgFrame q.val with
    | none =>
      have hnot : ¬ ∃ c : Fin mFts, inSearchPrefix decodeHMsg mFts (ftsRaw msg) c.val ∧
          q.val = wireHMsg (0 + c.val) (rLo msg) msg := by
        rintro ⟨c, _, heq⟩
        simp only [Nat.zero_add] at heq
        rw [heq, hMsgFrame_wireHMsg] at hm
        cases hm
      rw [dif_neg hnot, ih, hm]
    | some p =>
      rcases p with ⟨c', r', msg'⟩
      dsimp only
      by_cases hhit : msg' = msg ∧ r' = rLo msg ∧ inSearchPrefix decodeHMsg mFts (ftsRaw msg) c'
      · rcases hhit with ⟨rfl, rfl, hcPref⟩
        have hqEq : q.val = wireHMsg c' (rLo msg') msg' := (wireHMsg_of_hMsgFrame hm).1
        have hex : ∃ c : Fin mFts, inSearchPrefix decodeHMsg mFts (ftsRaw msg') c.val ∧
            q.val = wireHMsg (0 + c.val) (rLo msg') msg' :=
          ⟨⟨c', hcPref.1⟩, hcPref, by simpa using hqEq⟩
        rw [dif_pos hex, dif_pos ⟨List.mem_cons_self, rfl, hcPref⟩]
        have hch : Classical.choose hex = ⟨c', hcPref.1⟩ :=
          wireHMsg_inj_on_fuel hmFts _ _ _ _ ((Classical.choose_spec hex).2.symm.trans (by simpa using hqEq))
        rw [hch]
      · have hnot : ¬ ∃ c : Fin mFts, inSearchPrefix decodeHMsg mFts (ftsRaw msg) c.val ∧
            q.val = wireHMsg (0 + c.val) (rLo msg) msg := by
          rintro ⟨c, hcPref, heq⟩
          simp only [Nat.zero_add] at heq
          have hc32 : c.val < 2 ^ 32 := lt_trans c.isLt hmFts
          rw [heq, hMsgFrame_wireHMsg, Nat.mod_eq_of_lt hc32] at hm
          injection hm with hp; rcases Prod.mk.inj hp with ⟨rfl, hp2⟩
          rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
          exact hhit ⟨rfl, rfl, hcPref⟩
        rw [dif_neg hnot, ih, hm]; dsimp only
        by_cases hrest : msg' ∈ rest ∧ r' = rLo msg' ∧ inSearchPrefix decodeHMsg mFts (ftsRaw msg') c'
        · rw [dif_pos hrest, dif_pos ⟨List.mem_cons_of_mem msg hrest.1, hrest.2⟩]
        · have hnot' : ¬ (msg' ∈ msg :: rest ∧ r' = rLo msg' ∧ inSearchPrefix decodeHMsg mFts (ftsRaw msg') c') := by
            rintro ⟨hmm, hr, hcp⟩
            rcases List.mem_cons.mp hmm with rfl | hmr
            · exact hhit ⟨rfl, hr, hcp⟩
            · exact hrest ⟨hmr, hr, hcp⟩
          rw [dif_neg hrest, dif_neg hnot']

theorem layer2_apply_eq (D : Finset Query) (skPrf : BitVec 128)
    (rLo rHi : Message → BitVec 128) (L : List Message) (g : D → BitVec 256) (q : D) :
    layer2 D skPrf rLo rHi L g q =
      match prfMsgFrame skPrf q.val with
      | some msg => if msg ∈ L then combinePrfAns (rLo msg) (rHi msg) else g q
      | none => g q := by
  induction L with
  | nil =>
    unfold layer2
    cases prfMsgFrame skPrf q.val <;> simp
  | cons msg rest ih =>
    unfold layer2; dsimp only
    by_cases hq : q.val = wirePrfMsg skPrf msg
    · have hmem : wirePrfMsg skPrf msg ∈ D := hq ▸ q.property
      have hqSub : q = ⟨wirePrfMsg skPrf msg, hmem⟩ := Subtype.ext hq
      have h1 : prfMsgFrame skPrf q.val = some msg := by rw [hq, prfMsgFrame_wirePrfMsg]
      rw [dif_pos hmem, h1]; dsimp only; rw [if_pos List.mem_cons_self, hqSub, Function.update_self]
    · have hupd : (if h : wirePrfMsg skPrf msg ∈ D then
          Function.update (layer2 D skPrf rLo rHi rest g) ⟨wirePrfMsg skPrf msg, h⟩ (combinePrfAns (rLo msg) (rHi msg))
          else layer2 D skPrf rLo rHi rest g) q = layer2 D skPrf rLo rHi rest g q := by
        by_cases hmem : wirePrfMsg skPrf msg ∈ D
        · rw [dif_pos hmem]
          exact Function.update_of_ne (fun he : q = ⟨wirePrfMsg skPrf msg, hmem⟩ => hq (congrArg Subtype.val he)) _ _
        · rw [dif_neg hmem]
      rw [hupd, ih]
      cases hp : prfMsgFrame skPrf q.val with
      | none => rfl
      | some msg' =>
        have hne : msg' ≠ msg := fun heq => by
          subst heq; exact hq (wirePrfMsg_of_prfMsgFrame hp)
        simp [hne]

theorem layer1_apply_eq (D : Finset Query) (skSeed : BitVec 128) (sv : Seed → BitVec 128)
    (Q1 : List Query) (hnd : Q1.Nodup) (g : D → BitVec 256) (q : D) :
    layer1 D skSeed sv Q1 g q =
      if q.val ∈ Q1 then
        match prfFrame skSeed q.val with
        | some (s0, some s1) => combinePrfAns (sv s0) (sv s1)
        | some (s0, none) => combinePrfAns (sv s0) ((g q).extractLsb' 128 128)
        | none => g q
      else g q := by
  induction Q1 with
  | nil => simp [layer1]
  | cons q0 rest ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hq0Not, hndRest⟩
    unfold layer1; dsimp only
    by_cases heq : q.val = q0
    · have hmem : q0 ∈ D := heq ▸ q.property
      have hqSub : q = ⟨q0, hmem⟩ := Subtype.ext heq
      have hrestVal : layer1 D skSeed sv rest g q = g q := by
        rw [ih hndRest, if_neg (by rwa [heq])]
      rw [dif_pos hmem, if_pos (by rw [heq]; exact List.mem_cons_self)]
      cases hp : prfFrame skSeed q0 with
      | none =>
        rw [heq, hp]; exact hrestVal
      | some p =>
        rcases p with ⟨s0, os1⟩
        cases os1 with
        | none =>
          dsimp only
          have hpq : prfFrame skSeed q.val = some (s0, none) := by rw [heq, hp]
          rw [hpq]; dsimp only
          rw [hqSub, Function.update_self]
          have hrv : layer1 D skSeed sv rest g ⟨q0, hmem⟩ = g ⟨q0, hmem⟩ := by rwa [← hqSub]
          rw [hrv]
        | some s1 =>
          dsimp only
          have hpq : prfFrame skSeed q.val = some (s0, some s1) := by rw [heq, hp]
          rw [hpq]; dsimp only
          rw [hqSub, Function.update_self]
    · have hstep : (if hq : q0 ∈ D then
          match prfFrame skSeed q0 with
          | some (s0, some s1) => Function.update (layer1 D skSeed sv rest g) ⟨q0, hq⟩ (combinePrfAns (sv s0) (sv s1))
          | some (s0, none) => Function.update (layer1 D skSeed sv rest g) ⟨q0, hq⟩
              (combinePrfAns (sv s0) ((layer1 D skSeed sv rest g ⟨q0, hq⟩).extractLsb' 128 128))
          | none => layer1 D skSeed sv rest g
          else layer1 D skSeed sv rest g) q = layer1 D skSeed sv rest g q := by
        by_cases hmem : q0 ∈ D
        · rw [dif_pos hmem]
          have hqne : q ≠ ⟨q0, hmem⟩ := fun h => heq (congrArg Subtype.val h)
          cases prfFrame skSeed q0 with
          | none => rfl
          | some p => rcases p with ⟨s0, os1⟩; cases os1 <;> exact Function.update_of_ne hqne _ _
        · rw [dif_neg hmem]
      rw [hstep, ih hndRest]
      simp [heq]

theorem layer4_of_none {mWots : Nat} (hmWots : mWots ≤ 2 ^ 24)
    (D : Finset Query) (nv : Site → Node) (wotsRaw : WotsLeaf → Fin mWots → BitVec 256)
    (L : List WotsLeaf) (g : D → BitVec 256) {q : D} (h : wotsFrame q.val = none) :
    layer4 mWots D nv wotsRaw L g q = g q := by
  rw [layer4_apply_eq hmWots, h]

theorem layer3_of_none {mFts : Nat} (hmFts : mFts < 2 ^ 32)
    (D : Finset Query) (rLo : Message → BitVec 128) (ftsRaw : Message → Fin mFts → BitVec 256)
    (L : List Message) (g : D → BitVec 256) {q : D} (h : hMsgFrame q.val = none) :
    layer3 mFts D rLo ftsRaw L g q = g q := by
  rw [layer3_apply_eq hmFts, h]

theorem layer2_of_none (D : Finset Query) (skPrf : BitVec 128)
    (rLo rHi : Message → BitVec 128) (L : List Message) (g : D → BitVec 256)
    {q : D} (h : prfMsgFrame skPrf q.val = none) :
    layer2 D skPrf rLo rHi L g q = g q := by
  rw [layer2_apply_eq, h]

theorem layer0_of_none (D : Finset Query) (sv : Seed → BitVec 128) (nv : Site → Node)
    (nh : Site → BitVec 127) (L : List Site) (g : D → BitVec 256)
    {q : D} (h : frame q.val = none) :
    WidthPeel.layer0 D sv nv nh L g q = g q := by
  rw [WidthPeel.layer0_apply_eq, h]

theorem layer1_of_none (D : Finset Query) (skSeed : BitVec 128) (sv : Seed → BitVec 128)
    (Q1 : List Query) (hnd : Q1.Nodup) (g : D → BitVec 256)
    {q : D} (h : prfFrame skSeed q.val = none) :
    layer1 D skSeed sv Q1 g q = g q := by
  rw [layer1_apply_eq D skSeed sv Q1 hnd, h]
  split_ifs <;> rfl

end ShrincsGolfCandidate.Bgs4.WidthFull
