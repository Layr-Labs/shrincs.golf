-- Modified 2026-12-18 by Kasimir to use paired digest selections and owner-dependent digits.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.SignFacts
import ShrincsGolfCandidate.Match.Bind2Wire
import ShrincsGolfCandidate.Match.Bind2Fts
set_option debug.skipKernelTC true

/-!
# Binding of a whole signature (`Bind2.lean`)

The form of `S2795/RedHtMain.lean`. `verify_extract`: if a signature verifies under the honest public key, then a call of the verifier is a strike, or
the message hash gives a digest `g` that the signed digests cover, and the signature is `honestSig r g` byte for byte.
`forge_extract` is the strong form: a signature that the signer did not send gives a strike, or a covered digest from a new pair of salt and message.

`honestSig` is written with `mkSig`, as in `signAttemptM`. Left for the port: that the signer's search finds the values in `Vals`.
-/

namespace ShrincsGolfCandidate.S2769.Bind2

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Bind (SWords SCtrs lvls sibOf leafAt_lt leafIdx_top)
open ShrincsGolfCandidate.S2795.Wire (wireHMsg wireHMsg_inj)
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery ftsEdgeOff)
open ShrincsGolfCandidate.S2795.Red (asked Within within_bind within_hQuery getD_map_range)

/-! ### The honest signature -/

/-- Path node `j` above the sibling leaf, layer `l`, on the route of `p`. -/
def Vals.sib (v : Vals) (p : HTPos) (l j : Nat) : Node :=
  v.nd l (htTree l p.nat) (shallow l (p.leafAt l) + 1 + j) (leafIdx l (p.leafAt l) / 2 ^ (j + 1) ^^^ 1)

/-- Layer `l` as the signer sends it on the route of `p`. -/
def honestLayer (v : Vals) (sw : SWords) (sc : SCtrs) (p : HTPos) (l : Nat) : LayerOut where
  ctr := sc l (htTree l p.nat) (p.leafAt l)
  nonce := v.nc l (htTree l p.nat) (shallow l (p.leafAt l)) (leafIdx l (p.leafAt l))
  chains := (List.range (htL l)).map fun c =>
    v.cv l (htTree l p.nat) (p.leafAt l) c (PairedVerify.NewRow.width l c - 1 - ((sw l (htTree l p.nat) (p.leafAt l)).getD []).getD c 0)
  path := v.auth0 p l :: (List.range (lvls l (p.leafAt l) + 1)).map (v.sib p l)
  top := if l = 3 then (0, 0) else v.msg p (l + 1)

/-- Few-time part as the signer sends it. -/
def honestFts (v : Vals) (g : PairedVerify.Item) : FtsOut where
  top := v.msg g.pos 0
  guard := v.gv g.pos.nat (g.owner 14) (g.ch.leaf 14) (17 - g.c.digitAt g.pos.U 14 2)
  edges := (List.range 15).flatMap fun r => (List.range (roundL r)).map fun d =>
    v.ed g.pos.nat r (g.owner r) d (g.ch.leaf r / 2 ^ (roundL r - 1 - d) ^^^ 1) (CodeW.capAt g.pos.U (g.owner r) r d - g.c.digitAt g.pos.U r d)
  path := (List.range g.pos.uLog).map fun j => v.tr g.pos.nat j (g.owner 0 / 2 ^ j ^^^ 1)
  nonce := v.rn g.pos.nat (g.owner 0) (g.ch.leaf 0 / 2)

/-- **The signature of digest `g` with salt `r`.** -/
def honestSig (v : Vals) (sw : SWords) (sc : SCtrs) (r : MRVal) (g : PairedVerify.Item) : ParsedSig :=
  mkSig r g.pos (honestFts v g) fun l => [honestLayer v sw sc g.pos 0, honestLayer v sw sc g.pos 1, honestLayer v sw sc g.pos 2,
    honestLayer v sw sc g.pos 3].getD l (honestLayer v sw sc g.pos 3)

/-- Top sibling of leaf `lf3` of the top tree, and its part that the digest must carry. -/
def Vals.topSib (v : Vals) (lf3 : Nat) : Node := v.nd 3 0 8 (leafIdx 3 lf3 / 2 ^ (lvls 3 lf3 + 1) ^^^ 1)
def carryOf (v : Vals) (lf3 : Nat) : Nat := (authTopStrip (v.topSib lf3)).2

theorem sib_top (v : Vals) (p : HTPos) : v.sib p 3 (lvls 3 (p.leafAt 3)) = v.topSib p.lf3.val := by
  unfold Vals.sib Vals.topSib
  rw [(leafIdx_top 3 (by decide) _ (leafAt_lt p 3 (by decide))).2, tree_three]; rfl

/-! ### Lists -/

theorem range_map_add {α : Type} (f : Nat → α) (a b : Nat) : (List.range a).map f ++ (List.range b).map (fun j => f (a + j)) = (List.range (a + b)).map f := by
  rw [List.range_add, List.map_append, List.map_map]; rfl
theorem range_map_five {α : Type} (f : Nat → α) (a b c d e : Nat) : (List.range a).map f ++ (List.range b).map (fun j => f (a + j)) ++
    (List.range c).map (fun j => f (a + b + j)) ++ (List.range d).map (fun j => f (a + b + c + j)) ++ (List.range e).map (fun j => f (a + b + c + d + j)) =
      (List.range (a + b + c + d + e)).map f := by simp only [range_map_add]
theorem edgeOff_list : (List.range 15).flatMap (fun r => (List.range (roundL r)).map fun d => ftsEdgeOff r + d) = List.range 46 := by decide +kernel

/-- The entries of `L` satisfy `P` at the places `a`, `a + 1`, ... -/
def At (P : Nat → Node → Prop) (a n : Nat) (L : List Node) : Prop := L.length = n ∧ ∀ i < n, P (a + i) (L.getD i 0)
theorem At.append {P : Nat → Node → Prop} {a n m : Nat} {A B : List Node} (h1 : At P a n A) (h2 : At P (a + n) m B) : At P a (n + m) (A ++ B) := by
  refine ⟨by rw [List.length_append, h1.1, h2.1], fun i hi => ?_⟩
  by_cases h : i < n
  · rw [List.getD_append _ _ _ _ (by rw [h1.1]; exact h)]; exact h1.2 i h
  · rw [List.getD_append_right _ _ _ _ (by rw [h1.1]; omega), h1.1]
    have := h2.2 (i - n) (by omega)
    rwa [show a + n + (i - n) = a + i by omega] at this
theorem At.range {P : Nat → Node → Prop} {a n : Nat} {f : Nat → Node} (h : ∀ i < n, P (a + i) (f i)) : At P a n ((List.range n).map f) :=
  ⟨by simp, fun i hi => by rw [getD_map_range f 0 hi]; exact h i hi⟩

/-! ### The parts fix the signature -/

/-- The top sibling from its matched bits: nothing else joins to it. -/
theorem top_strip {pkSum rem c t : Nat} {cur y : Node} (hc : c < WIRE_T)
    (hj : PairedVerify.authTopJoin rem c = some t) (e : topJoin pkSum t cur = y) : authTopStrip y = (rem, c) :=
  top_strip_r5 hc hj e


section
variable {h : Hash} {v : Vals} {sd : List PairedVerify.Item} {sw : SWords} {sc : SCtrs} {Q : Query → Prop}

/-- The path nodes of `sg` are those that the signer sends. -/
theorem sent_at {g : PairedVerify.Item} {sg : ParsedSig} {authTop : Nat} {m : Nat → Node × Node} (hf : FtsOk v sd g sg)
    (ho : ∀ l < 4, LayerOk v sw sc g.pos sg authTop l (m l)) :
    At (fun j x => ∃ cur, sibAt g.pos sg j cur = x) 0 N_MERKLE (sentNodes (honestFts v g) fun l => [honestLayer v sw sc g.pos 0,
      honestLayer v sw sc g.pos 1, honestLayer v sw sc g.pos 2, honestLayer v sw sc g.pos 3].getD l (honestLayer v sw sc g.pos 3)) := by
  have seg : ∀ l < 4, At (fun j x => ∃ cur, sibAt g.pos sg j cur = x) (laySlot g.pos l) (layLen g.pos l) ((List.range (layLen g.pos l)).map (v.sib g.pos l)) :=
    fun l hl => At.range fun j hj => by
      have e := lvls_len l (g.pos.leafAt l)
      unfold layLen at hj
      rw [e] at hj
      have := (ho l hl).path j (by omega)
      rw [sibOf, if_neg (by rintro ⟨rfl, rfl⟩; rw [if_pos rfl] at hj; omega)] at this
      exact ⟨_, this⟩
  have low : ∀ l < 3, (honestLayer v sw sc g.pos l).path.drop 1 = (List.range (layLen g.pos l)).map (v.sib g.pos l) := fun l hl => by
    unfold layLen; rw [lvls_len, if_neg (by omega)]; rfl
  have last : ((honestLayer v sw sc g.pos 3).path.drop 1).dropLast = (List.range (layLen g.pos 3)).map (v.sib g.pos 3) := by
    unfold layLen; rw [lvls_len, if_pos rfl]
    change ((List.range (lvls 3 (g.pos.leafAt 3) + 1)).map (v.sib g.pos 3)).dropLast = _
    rw [List.range_succ, List.map_append, List.map_singleton, List.dropLast_concat]; rfl
  have h0 : At (fun j x => ∃ cur, sibAt g.pos sg j cur = x) 0 g.pos.uLog (honestFts v g).path :=
    At.range fun j hj => by rw [Nat.zero_add]; exact ⟨_, hf.path j hj⟩
  have key := (((h0.append (by rw [Nat.zero_add]; exact seg 0 (by decide))).append (by rw [Nat.zero_add]; exact seg 1 (by decide))).append
    (by rw [Nat.zero_add]; exact seg 2 (by decide))).append (by rw [Nat.zero_add]; exact seg 3 (by decide))
  rw [show g.pos.uLog + layLen g.pos 0 + layLen g.pos 1 + layLen g.pos 2 + layLen g.pos 3 = N_MERKLE from laySlot_four g.pos, ← low 0 (by decide),
    ← low 1 (by decide), ← low 2 (by decide), ← last] at key
  exact key

/-- **All parts honest: the signature is `honestSig`.** Here the sent bits are fixed: top digits, stream, canonical salt and remainders. -/
theorem sig_eq {g : PairedVerify.Item} {sg : ParsedSig} {authTop c : Nat} {m : Nat → Node × Node} (he : Encodable sg) (hp : padOK g.pos sg = true)
    (hc : c < WIRE_T) (hj : PairedVerify.authTopJoin sg.authTopRem c = some authTop) (hf : FtsOk v sd g sg) (ho : ∀ l < 4, LayerOk v sw sc g.pos sg authTop l (m l)) :
    sg = honestSig v sw sc sg.r g ∧ carryOf v g.pos.lf3.val = c := by
  have hst := top_strip hc hj (show topJoin (pkUnpackSum v.pk) authTop _ = v.topSib g.pos.lf3.val by
    have := (ho 3 (by decide)).path _ le_rfl
    rw [sibOf, if_pos ⟨rfl, rfl⟩] at this
    exact this.trans (sib_top v g.pos))
  refine ⟨?_, congrArg Prod.snd hst⟩
  obtain ⟨hhi, hstream⟩ := wire_back he.2.2.2.2.2.2.1 hp fun j hj => by have := (sent_at hf ho).2 j hj; rwa [Nat.zero_add] at this
  have hch : ∀ l < 4, (honestLayer v sw sc g.pos l).chains = (List.range (htL l)).map fun c => sg.chainLike (1 + (htChainOff l + c)) := fun l hl => by
    obtain ⟨ds, e, hc⟩ := (ho l hl).word
    refine List.map_congr_left fun c hc' => ?_
    rw [← Nat.add_assoc, hc c (List.mem_range.1 hc'), e]; rfl
  have hed : (honestFts v g).edges = (List.range 46).map fun i => sg.chainLike (1 + i) := by
    rw [← edgeOff_list, List.map_flatMap]
    change List.flatMap _ _ = _
    simp only [List.flatMap_def]
    congr 1
    refine List.map_congr_left fun r hr => ?_
    rw [List.map_map]
    refine List.map_congr_left fun d hd => ?_
    rw [Function.comp_apply, ← Nat.add_assoc, hf.edge r (List.mem_range.1 hr) d (List.mem_range.1 hd)]
  have hC : (honestFts v g).edges ++ (honestLayer v sw sc g.pos 0).chains ++ (honestLayer v sw sc g.pos 1).chains ++
      (honestLayer v sw sc g.pos 2).chains ++ (honestLayer v sw sc g.pos 3).chains = (List.range 132).map fun i => sg.chainLike (1 + i) := by
    rw [hed, hch 0 (by decide), hch 1 (by decide), hch 2 (by decide), hch 3 (by decide)]
    exact range_map_five (fun i => sg.chainLike (1 + i)) 46 21 22 21 22
  have hctr : sg.ctr = (honestSig v sw sc sg.r g).ctr := by
    funext l
    have := (ho l.val l.isLt).ctr
    rw [dif_pos l.isLt] at this
    rw [this]; fin_cases l <;> rfl
  have hnon : sg.nonce = (honestSig v sw sc sg.r g).nonce := by
    funext t
    have e : sg.nonce t = sg.non t.val := by unfold ParsedSig.non; rw [dif_pos t.isLt]
    rw [e]
    fin_cases t
    exacts [(ho 0 (by decide)).nonce, (ho 1 (by decide)).nonce, (ho 2 (by decide)).nonce, (ho 3 (by decide)).nonce, hf.nonce]
  have hrem : sg.auth0Rem = (honestSig v sw sc sg.r g).auth0Rem := by
    funext l
    have e : sg.auth0Rem l = sg.carried l.val := by unfold ParsedSig.carried; rw [dif_pos l.isLt]
    rw [e, (ho l.val l.isLt).rem]; fin_cases l <;> rfl
  have htop : sg.authTopRem = (honestSig v sw sc sg.r g).authTopRem := by
    have e : (honestLayer v sw sc g.pos 3).path.getLastD 0 = v.topSib g.pos.lf3.val := by
      unfold honestLayer
      rw [List.range_succ, List.map_append, List.map_singleton, ← List.cons_append, List.getLastD_concat, sib_top]
    change _ = (authTopStrip ((honestLayer v sw sc g.pos 3).path.getLastD 0)).1
    rw [e, hst]
  have hchains : sg.chains = (honestSig v sw sc sg.r g).chains := by
    funext i
    refine (chainLike_succ sg i).symm.trans (Eq.trans ?_ (congrArg (fun L => L.getD i.val 0) hC).symm)
    exact (getD_map_range (fun i => sg.chainLike (1 + i)) 0 i.isLt).symm
  have key : ∀ a b : ParsedSig, a.r = b.r → a.ctr = b.ctr → a.nonce = b.nonce → a.authTopRem = b.authTopRem → a.auth0Rem = b.auth0Rem → a.guard = b.guard →
      a.chains = b.chains → a.hi = b.hi → a.stream = b.stream → a = b := by
    rintro ⟨⟩ ⟨⟩ h1 h2 h3 h4 h5 h6 h7 h8 h9
    dsimp only at *
    subst h1 h2 h3 h4 h5 h6 h7 h8 h9; rfl
  exact key _ _ rfl hctr hnon htop hrem hf.guard hchains hhi hstream

/-! ### The whole verifier -/

/-- Keep the programs abstract while splitting the results of their runs. -/
def verifyBody (decoded : Option ParsedSig) (query : RVal → Message → Query) (msg : Message)
    (digest : BitVec 256 → Option (PairedVerify.Item × Nat)) (join : Nat → Nat → Option Nat)
    (pad : HTPos → ParsedSig → Bool)
    (fts : PairedVerify.Item → ParsedSig → OracleComp HashSpec (Node × Node))
    (ps : Nat) (lay : HTPos → ParsedSig → Nat → Nat → Nat → Node × Node →
      OracleComp HashSpec (Option ((Node × Node) × PublicKey))) (pk : PublicKey) : OracleComp HashSpec Bool := do
  match decoded with
  | none => pure false
  | some sg => do
    let a ← hQuery (query (widen sg.r) msg)
    match digest a with
    | none => pure false
    | some (gd, carry) => match join sg.authTopRem carry with
      | none => pure false
      | some authTop =>
        if !pad gd.pos sg then pure false
        else do
          let m0 ← fts gd sg
          match ← lay gd.pos sg ps authTop 0 m0 with
          | none => pure false
          | some (m1, _) => match ← lay gd.pos sg ps authTop 1 m1 with
            | none => pure false
            | some (m2, _) => match ← lay gd.pos sg ps authTop 2 m2 with
              | none => pure false
              | some (m3, _) => match ← lay gd.pos sg ps authTop 3 m3 with
                | none => pure false
                | some (_, pk') => pure (pk' == pk)

theorem verifyBody_extract (decoded : Option ParsedSig) (query : RVal → Message → Query) (msg : Message)
    (digest : BitVec 256 → Option (PairedVerify.Item × Nat)) (join : Nat → Nat → Option Nat)
    (pad : HTPos → ParsedSig → Bool)
    (fts : PairedVerify.Item → ParsedSig → OracleComp HashSpec (Node × Node))
    (ps : Nat) (lay : HTPos → ParsedSig → Nat → Nat → Nat → Node × Node →
      OracleComp HashSpec (Option ((Node × Node) × PublicKey))) (pk : PublicKey)
    (hver : evalWithAnswerFn h (verifyBody decoded query msg digest join pad fts ps lay pk) = true)
    (hw : Within h Q (verifyBody decoded query msg digest join pad fts ps lay pk)) :
    ∃ sg g c t m0 m1 m2 m3 m4 r1 r2 r3 pk',
      decoded = some sg ∧ Q (query (widen sg.r) msg) ∧ digest (h (query (widen sg.r) msg)) = some (g, c) ∧
      join sg.authTopRem c = some t ∧ pad g.pos sg = true ∧
      evalWithAnswerFn h (fts g sg) = m0 ∧
      evalWithAnswerFn h (lay g.pos sg ps t 0 m0) = some (m1, r1) ∧
      evalWithAnswerFn h (lay g.pos sg ps t 1 m1) = some (m2, r2) ∧
      evalWithAnswerFn h (lay g.pos sg ps t 2 m2) = some (m3, r3) ∧
      evalWithAnswerFn h (lay g.pos sg ps t 3 m3) = some (m4, pk') ∧ pk' = pk ∧
      Within h Q (fts g sg) ∧ Within h Q (lay g.pos sg ps t 0 m0) ∧
      Within h Q (lay g.pos sg ps t 1 m1) ∧ Within h Q (lay g.pos sg ps t 2 m2) ∧ Within h Q (lay g.pos sg ps t 3 m3) := by
  unfold verifyBody at hver hw
  rcases hdec : decoded with _ | sg
  · rw [hdec] at hver; cases hver
  rw [hdec] at hver hw
  dsimp only at hver hw
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hver
  rw [within_bind, within_hQuery, evalWithAnswerFn_hQuery] at hw
  obtain ⟨hq, hw⟩ := hw
  rcases hm : digest (h (query (widen sg.r) msg)) with _ | ⟨g, c⟩
  · rw [hm] at hver; cases hver
  rw [hm] at hver hw
  dsimp only at hver hw
  rcases hj : join sg.authTopRem c with _ | authTop
  · rw [hj] at hver; cases hver
  rw [hj] at hver hw
  dsimp only at hver hw
  rcases hpad : pad g.pos sg with _ | _
  · rw [hpad] at hver; cases hver
  rw [hpad, Bool.not_true, if_neg (by decide)] at hver hw
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind] at hver
  rw [within_bind, within_bind] at hw
  obtain ⟨hwf, hw0, hw⟩ := hw
  generalize hm0 : evalWithAnswerFn h (fts g sg) = m0 at hver hw hw0
  rcases h0 : evalWithAnswerFn h (lay g.pos sg ps authTop 0 m0) with _ | ⟨m1, r1⟩
  · rw [h0] at hver; cases hver
  rw [h0] at hver hw
  dsimp only at hver hw
  rw [evalWithAnswerFn_bind] at hver
  rw [within_bind] at hw
  obtain ⟨hw1, hw⟩ := hw
  rcases h1 : evalWithAnswerFn h (lay g.pos sg ps authTop 1 m1) with _ | ⟨m2, r2⟩
  · rw [h1] at hver; cases hver
  rw [h1] at hver hw
  dsimp only at hver hw
  rw [evalWithAnswerFn_bind] at hver
  rw [within_bind] at hw
  obtain ⟨hw2, hw⟩ := hw
  rcases h2 : evalWithAnswerFn h (lay g.pos sg ps authTop 2 m2) with _ | ⟨m3, r3⟩
  · rw [h2] at hver; cases hver
  rw [h2] at hver hw
  dsimp only at hver hw
  rw [evalWithAnswerFn_bind] at hver
  rw [within_bind] at hw
  obtain ⟨hw3, _⟩ := hw
  rcases h3 : evalWithAnswerFn h (lay g.pos sg ps authTop 3 m3) with _ | ⟨m4, pk'⟩
  · rw [h3] at hver; cases hver
  rw [h3] at hver
  have hpk : pk' = pk := beq_iff_eq.1 hver
  exact ⟨sg, g, c, authTop, m0, m1, m2, m3, m4, r1, r2, r3, pk',
    rfl, hq, hm, hj, hpad, hm0, h0, h1, h2, h3, hpk, hwf, hw0, hw1, hw2, hw3⟩

/-- Compare the two sets of generated matchers with their inputs abstract.
Keep the reflexivity proof separate so the kernel checks it before specialization. -/
theorem verifyBody_eq (pk : PublicKey) (msg : Message) (sig : Sig) :
    PairedVerify.verifyIdeal pk msg sig =
    verifyBody (decodeSig sig) wireHMsg msg PairedVerify.read PairedVerify.authTopJoin padOK (PairedVerify.verifyM PairedVerify.books)
      (pkUnpackSum pk) PairedVerify.verifyLayerM pk := by
  unfold PairedVerify.verifyIdeal verifyBody
  generalize decodeSig sig = decoded, PairedVerify.read = digest, PairedVerify.authTopJoin = join
  as_aux_lemma => rfl

/-- **Extraction.** `sw` and `sc` are the words and counters of the signed leaves, `sd` the signed digests with owner-dependent coverage. -/
theorem verify_extract (hv : ∀ l tree lf ds, sw l tree lf = some ds → PairedVerify.WotsOK l ds) {msg : Message} {sig : Sig}
    (hver : evalWithAnswerFn h (PairedVerify.verifyIdeal v.pk msg sig) = true) :
    Strike h v sd sw sc (· ∈ asked h (PairedVerify.verifyIdeal v.pk msg sig)) ∨
    ∃ r : MRVal, ∃ g, wireHMsg (widen r) msg ∈ asked h (PairedVerify.verifyIdeal v.pk msg sig) ∧ PairedVerify.target (carryOf v) (h (wireHMsg (widen r) msg)) = some g ∧
      CodeW.View.Route.covered g.pos.U (signedAt sd g.pos) g.c ∧ (∀ l < 4, (sw l (htTree l g.pos.nat) (g.pos.leafAt l)).isSome) ∧
      decodeSig sig = some (honestSig v sw sc r g) ∧ sig = encodeSig (honestSig v sw sc r g) := by
  refine or_iff_not_imp_left.2 fun hn => ?_
  let queries : Query → Prop := (· ∈ asked h (PairedVerify.verifyIdeal v.pk msg sig))
  have hw : Within h queries (PairedVerify.verifyIdeal v.pk msg sig) := fun _ hq => hq
  rw [verifyBody_eq] at hver hw
  obtain ⟨sg, g, c, authTop, m0, m1, m2, m3, m4, r1, r2, r3, pk',
    hdec, hq, hm, hj, hpad, hm0, h0, h1, h2, h3, hpk, hwf, hw0, hw1, hw2, hw3⟩ :=
    verifyBody_extract (decodeSig sig) wireHMsg msg PairedVerify.read PairedVerify.authTopJoin padOK (PairedVerify.verifyM PairedVerify.books)
      (pkUnpackSum v.pk) PairedVerify.verifyLayerM v.pk hver hw
  obtain ⟨henc, hsig⟩ := encode_decode hdec
  -- from the root down
  have o3 := layer_back2 hn hv g.pos henc authTop (l := 3) (by decide) m3 hw3 h3 hpk
  have o2 := layer_back2 hn hv g.pos henc authTop (l := 2) (by decide) m2 hw2 h2 o3.pair
  have o1 := layer_back2 hn hv g.pos henc authTop (l := 1) (by decide) m1 hw1 h1 o2.pair
  have o0 := layer_back2 hn hv g.pos henc authTop (l := 0) (by decide) m0 hw0 h0 o1.pair
  have hf := fts_back hn g henc hwf (hm0.trans o0.pair)
  have ho : ∀ l < 4, LayerOk v sw sc g.pos sg authTop l ([m0, m1, m2, m3].getD l m3) := by
    intro l hl; interval_cases l
    exacts [o0, o1, o2, o3]
  have hct : c < WIRE_T := PairedVerify.read_bound hm
  obtain ⟨e, hcar⟩ := sig_eq henc hpad hct hj hf ho
  refine ⟨sg.r, g, hq, ?_, hf.cov, fun l hl => ?_, hdec.trans (congrArg some e), hsig.symm.trans (congrArg encodeSig e)⟩
  · unfold PairedVerify.target
    rw [hm]
    exact if_pos hcar.symm
  · obtain ⟨ds, e, _⟩ := (ho l hl).word
    rw [e]; rfl

/-- **Strong form.** `log` lists what was signed: message, salt, digest. A verifying pair that the signer did not send gives a strike, or a covered
digest from a call of the message hash that no signature used. A second signature of a signed message needs another salt. -/
theorem forge_extract (hv : ∀ l tree lf ds, sw l tree lf = some ds → PairedVerify.WotsOK l ds) {log : List (Message × MRVal × PairedVerify.Item)}
    (hlog : ∀ x ∈ log, PairedVerify.target (carryOf v) (h (wireHMsg (widen x.2.1) x.1)) = some x.2.2) {msg : Message} {sig : Sig}
    (hver : evalWithAnswerFn h (PairedVerify.verifyIdeal v.pk msg sig) = true) (hnew : ∀ x ∈ log, (x.1, encodeSig (honestSig v sw sc x.2.1 x.2.2)) ≠ (msg, sig)) :
    Strike h v sd sw sc (· ∈ asked h (PairedVerify.verifyIdeal v.pk msg sig)) ∨
    ∃ r : MRVal, ∃ g, wireHMsg (widen r) msg ∈ asked h (PairedVerify.verifyIdeal v.pk msg sig) ∧ PairedVerify.target (carryOf v) (h (wireHMsg (widen r) msg)) = some g ∧
      CodeW.View.Route.covered g.pos.U (signedAt sd g.pos) g.c ∧ ∀ x ∈ log, wireHMsg (widen x.2.1) x.1 ≠ wireHMsg (widen r) msg := by
  refine (verify_extract hv hver).imp id fun ⟨r, g, hq, hd, hcov, _, _, e⟩ => ⟨r, g, hq, hd, hcov, fun x hx he => hnew x hx ?_⟩
  obtain ⟨e1, e2⟩ := wireHMsg_inj he
  replace e1 := widen_inj e1
  have e3 := hlog x hx
  rw [e1, e2, hd] at e3
  rw [e, e1, e2, Option.some.inj e3]

end

end ShrincsGolfCandidate.S2769.Bind2
