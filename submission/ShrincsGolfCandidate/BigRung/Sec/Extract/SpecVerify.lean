/-
EXT stream (extraction / classification). The verify bridge (obligation V1): SPEC-B's verifier program
`Spec.verify`, under one hash function, is the abstract verifier of `Scheme.lean` for the instance
`schemeOf` of `SpecInstance.lean`, and its oracle inputs are the framed calls of the abstract trace.

Forest half. `Spec.groupsFromSig` walks the list form of a codeword and consumes the child-signature
values in order (`s` per revealed group, one per hidden group). `groupEndsL` / `groupTraceL` are its value
and its oracle inputs as pure functions; for the list form of a codeword `c` they are the abstract
`ChildHash.recGroupEnd` / `ChildHash.groupCalls` of the view `childView c vals` (`groupEndsL_listForm`,
`groupTraceL_listForm`). Then `childFromSig`, `verifyTree`.

Top level. `verify_eval`, `verify_qtrace`: for a signature that parses to `p` and a conversion `conv`
under which the unranked words of the digest are list forms (`listForm (conv ws) = ws`),
`Spec.verify G msg pk sig` accepts iff the abstract layers map the recomputed few-time public key to `pk`,
and `Spec.qtrace hash (Spec.verify G msg pk sig) = (S.trace msg (sigView ..)).map (frame G)`.
-/
import ShrincsGolfCandidate.BigRung.Sec.Extract.SpecInstance

namespace ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge

open ShrincsGolf

/-! ### List helpers -/

theorem getD_drop_add {α : Type*} (l : List α) (n i : ℕ) (d : α) :
    (l.drop n).getD i d = l.getD (n + i) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem headD_drop {α : Type*} (l : List α) (n : ℕ) (d : α) : (l.drop n).headD d = l.getD n d := by
  have h := getD_drop_add l n 0 d
  rw [Nat.add_zero] at h
  rw [← h]
  cases l.drop n <;> rfl

theorem getD_ofFn_val {α : Type*} {n : ℕ} (f : Fin n → α) (i : Fin n) (d : α) :
    (List.ofFn f).getD i.val d = f i := by
  simp [List.getD_eq_getElem?_getD]

/-! ### The groups of a child from the transmitted values, as pure functions -/

section Groups

variable (hash : Hash) (ch : Cover.Params) (idx gc : ℕ)

/-- The chain ends the verifier recomputes for a revealed entry at group index `g`. -/
def entryChainEnds (g : ℕ) (a : List ℕ) (vals : List (BitVec 129)) : List (BitVec 129) :=
  (List.range ch.s).map fun c =>
    walk (stepFn hash (Spec.wordAF 7 gc g idx) c) (ch.w - 1 - a.getD c 0) (a.getD c 0) (vals.getD c 0)

/-- The group-chain end the verifier recomputes for the entry at group index `g`, from the values that
remain when it is reached. -/
def entryEnd (g : ℕ) : Spec.GroupW → List (BitVec 129) → BitVec 129
  | .revealed a, vals =>
      walk (stepFn hash (Spec.wordAF 9 gc g idx) 0) 0 (ch.w2 - 1)
        (Spec.T129 (hash (Spec.packQuery (Spec.wordAF 8 gc g idx) (entryChainEnds hash ch idx gc g a vals))))
  | .hidden b, vals => walk (stepFn hash (Spec.wordAF 9 gc g idx) 0) (ch.w2 - 1 - b) b (vals.headD 0)

/-- The oracle inputs of the entry at group index `g`. -/
def entryTrace (g : ℕ) : Spec.GroupW → List (BitVec 129) → List Query
  | .revealed a, vals =>
      ((List.range ch.s).map fun c =>
          (walkCalls (stepFn hash (Spec.wordAF 7 gc g idx) c) (ch.w - 1 - a.getD c 0) (a.getD c 0)
            (vals.getD c 0)).map (stepFrame (Spec.wordAF 7 gc g idx) c)).flatten ++
        Spec.packQuery (Spec.wordAF 8 gc g idx) (entryChainEnds hash ch idx gc g a vals) ::
          (walkCalls (stepFn hash (Spec.wordAF 9 gc g idx) 0) 0 (ch.w2 - 1)
            (Spec.T129 (hash (Spec.packQuery (Spec.wordAF 8 gc g idx)
              (entryChainEnds hash ch idx gc g a vals))))).map (stepFrame (Spec.wordAF 9 gc g idx) 0)
  | .hidden b, vals =>
      (walkCalls (stepFn hash (Spec.wordAF 9 gc g idx) 0) (ch.w2 - 1 - b) b (vals.headD 0)).map
        (stepFrame (Spec.wordAF 9 gc g idx) 0)

/-- The group-chain ends of the entries `ws` from group index `g` on. -/
def groupEndsL : ℕ → List Spec.GroupW → List (BitVec 129) → List (BitVec 129)
  | _, [], _ => []
  | g, e :: rest, vals =>
      entryEnd hash ch idx gc g e vals :: groupEndsL (g + 1) rest (vals.drop (Spec.rlen ch e))

/-- The oracle inputs of the entries `ws` from group index `g` on. -/
def groupTraceL : ℕ → List Spec.GroupW → List (BitVec 129) → List Query
  | _, [], _ => []
  | g, e :: rest, vals =>
      entryTrace hash ch idx gc g e vals ++ groupTraceL (g + 1) rest (vals.drop (Spec.rlen ch e))

/-- SPEC-B's `groupsFromSig` computes `groupEndsL`. -/
theorem eval_groupsFromSig : ∀ (ws : List Spec.GroupW) (g : ℕ) (vals : List (BitVec 129)),
    Spec.eval hash (Spec.groupsFromSig ch idx gc g ws vals) = groupEndsL hash ch idx gc g ws vals
  | [], _, _ => rfl
  | .revealed a :: rest, g, vals => by
    simp only [Spec.groupsFromSig, Spec.eval_bind, Spec.eval_ask, Spec.eval_mapM, Spec.eval_pure,
      eval_walk, eval_groupsFromSig rest]
    rfl
  | .hidden b :: rest, g, vals => by
    simp only [Spec.groupsFromSig, Spec.eval_bind, Spec.eval_pure, eval_walk, eval_groupsFromSig rest]
    rw [← List.drop_one]
    rfl

/-- The oracle inputs of SPEC-B's `groupsFromSig` are `groupTraceL`. -/
theorem qtrace_groupsFromSig : ∀ (ws : List Spec.GroupW) (g : ℕ) (vals : List (BitVec 129)),
    Spec.qtrace hash (Spec.groupsFromSig ch idx gc g ws vals) = groupTraceL hash ch idx gc g ws vals
  | [], _, _ => rfl
  | .revealed a :: rest, g, vals => by
    simp only [Spec.groupsFromSig, Spec.qtrace_bind, Spec.qtrace_ask, Spec.qtrace_mapM, Spec.qtrace_pure,
      Spec.eval_ask, Spec.eval_mapM, eval_walk, qtrace_walk, qtrace_groupsFromSig rest, groupTraceL,
      entryTrace, entryChainEnds, Spec.rlen, List.append_nil, List.append_assoc, List.cons_append,
      List.nil_append]
  | .hidden b :: rest, g, vals => by
    simp only [Spec.groupsFromSig, Spec.qtrace_bind, Spec.qtrace_pure, eval_walk, qtrace_walk,
      qtrace_groupsFromSig rest, List.append_nil]
    rw [← List.drop_one]
    rfl

/-- Values consumed by the first `u` entries. -/
def offs (ws : List Spec.GroupW) (u : ℕ) : ℕ := ((ws.take u).map (Spec.rlen ch)).sum

theorem offs_zero (ws : List Spec.GroupW) : offs ch ws 0 = 0 := by simp [offs]

theorem offs_cons_succ (e : Spec.GroupW) (rest : List Spec.GroupW) (u : ℕ) :
    offs ch (e :: rest) (u + 1) = Spec.rlen ch e + offs ch rest u := by
  simp [offs]

/-- `groupEndsL`, entry by entry: entry `u` sees the values from offset `offs ws u` on. -/
theorem groupEndsL_eq : ∀ (ws : List Spec.GroupW) (g : ℕ) (vals : List (BitVec 129)),
    groupEndsL hash ch idx gc g ws vals = (List.range ws.length).map fun u =>
      entryEnd hash ch idx gc (g + u) (ws.getD u default) (vals.drop (offs ch ws u))
  | [], _, _ => rfl
  | e :: rest, g, vals => by
    rw [groupEndsL, groupEndsL_eq rest (g + 1), List.length_cons, List.range_succ_eq_map, List.map_cons,
      List.map_map]
    congr 1
    apply List.map_congr_left
    intro u _
    simp only [Function.comp, Nat.succ_eq_add_one, offs_cons_succ, List.drop_drop, List.getD_cons_succ]
    rw [show g + 1 + u = g + (u + 1) by omega]

/-- `groupTraceL`, entry by entry. -/
theorem groupTraceL_eq : ∀ (ws : List Spec.GroupW) (g : ℕ) (vals : List (BitVec 129)),
    groupTraceL hash ch idx gc g ws vals = ((List.range ws.length).map fun u =>
      entryTrace hash ch idx gc (g + u) (ws.getD u default) (vals.drop (offs ch ws u))).flatten
  | [], _, _ => rfl
  | e :: rest, g, vals => by
    rw [groupTraceL, groupTraceL_eq rest (g + 1), List.length_cons, List.range_succ_eq_map, List.map_cons,
      List.map_map, List.flatten_cons]
    congr 2
    apply List.map_congr_left
    intro u _
    simp only [Function.comp, Nat.succ_eq_add_one, offs_cons_succ, List.drop_drop, List.getD_cons_succ]
    rw [show g + 1 + u = g + (u + 1) by omega]

end Groups

/-! ### For the list form of a codeword: the abstract child -/

theorem listForm_length {P : Cover.Params} (c : Cover.Codeword P) : (listForm c).length = P.k := by
  simp [listForm]

theorem listForm_getD {P : Cover.Params} (c : Cover.Codeword P) (g : Fin P.k) :
    (listForm c).getD g.val default = gwOf (c.1 g) :=
  getD_ofFn_val _ g default

section Codeword

variable (G : Spec.Gen) (hash : Hash) (sk : SecretKey) (conv : List Spec.GroupW → Cover.Codeword G.child)
  (octr : ℕ → ℕ → ℕ) (idx gc : ℕ)

/-- The chain ends of a revealed group, list form against the abstract `recChainEnds`. -/
theorem entryChainEnds_listForm (c : Cover.Codeword G.child) (vals : List (BitVec 129))
    (g : Fin G.child.k) (a : Cover.ChainTuple G.child) :
    entryChainEnds hash G.child idx gc g.val (List.ofFn fun i => (a.1 i : ℕ)) (vals.drop (voff c g.val)) =
      List.ofFn (((schemeOf G hash sk conv octr).child idx gc).recChainEnds (childView c vals) g a) := by
  rw [entryChainEnds, ← ofFn_val]
  congr 1
  funext i
  simp only [getD_ofFn_val, getD_drop_add]
  rfl

/-- One group: the pure list-form value is the abstract recomputed group-chain end of the view. -/
theorem entryEnd_listForm (c : Cover.Codeword G.child) (vals : List (BitVec 129)) (g : Fin G.child.k) :
    entryEnd hash G.child idx gc g.val (gwOf (c.1 g)) (vals.drop (voff c g.val)) =
      ((schemeOf G hash sk conv octr).child idx gc).recGroupEnd c (childView c vals) g := by
  cases hc : c.1 g with
  | inl a =>
    rw [ChildHash.recGroupEnd_inl hc]
    show walk _ 0 (G.child.w2 - 1) (Spec.T129 (hash (Spec.packQuery _
      (entryChainEnds hash G.child idx gc g.val (List.ofFn fun i => (a.1 i : ℕ))
        (vals.drop (voff c g.val)))))) = _
    rw [entryChainEnds_listForm G hash sk conv octr idx gc c vals g a]
    rfl
  | inr b =>
    rw [ChildHash.recGroupEnd_inr hc]
    show walk _ (G.child.w2 - 1 - (b : ℕ)) b ((vals.drop (voff c g.val)).headD 0) = _
    rw [headD_drop]
    rfl

/-- All groups: SPEC-B's list of group-chain ends is the abstract `recGroupEnd` of the view. -/
theorem groupEndsL_listForm (c : Cover.Codeword G.child) (vals : List (BitVec 129)) :
    groupEndsL hash G.child idx gc 0 (listForm c) vals =
      List.ofFn (((schemeOf G hash sk conv octr).child idx gc).recGroupEnd c (childView c vals)) := by
  rw [groupEndsL_eq, listForm_length, ← ofFn_val]
  congr 1
  funext g
  simp only [Nat.zero_add, listForm_getD]
  exact entryEnd_listForm G hash sk conv octr idx gc c vals g

/-- One group: the oracle inputs are the framed abstract calls of the group. -/
theorem entryTrace_listForm (c : Cover.Codeword G.child) (vals : List (BitVec 129)) (g : Fin G.child.k) :
    entryTrace hash G.child idx gc g.val (gwOf (c.1 g)) (vals.drop (voff c g.val)) =
      (((schemeOf G hash sk conv octr).child idx gc).groupCalls c (childView c vals) g).map
        fun x => frame G (Call.ofChild idx gc x) := by
  cases hc : c.1 g with
  | inl a =>
    show ((List.range G.child.s).map fun c' =>
        (walkCalls (stepFn hash (Spec.wordAF 7 gc g.val idx) c')
          (G.child.w - 1 - (List.ofFn fun i => (a.1 i : ℕ)).getD c' 0)
          ((List.ofFn fun i => (a.1 i : ℕ)).getD c' 0) ((vals.drop (voff c g.val)).getD c' 0)).map
            (stepFrame (Spec.wordAF 7 gc g.val idx) c')).flatten ++
        Spec.packQuery (Spec.wordAF 8 gc g.val idx)
            (entryChainEnds hash G.child idx gc g.val (List.ofFn fun i => (a.1 i : ℕ))
              (vals.drop (voff c g.val))) ::
          (walkCalls (stepFn hash (Spec.wordAF 9 gc g.val idx) 0) 0 (G.child.w2 - 1)
            (Spec.T129 (hash (Spec.packQuery (Spec.wordAF 8 gc g.val idx)
              (entryChainEnds hash G.child idx gc g.val (List.ofFn fun i => (a.1 i : ℕ))
                (vals.drop (voff c g.val))))))).map (stepFrame (Spec.wordAF 9 gc g.val idx) 0) = _
    rw [entryChainEnds_listForm G hash sk conv octr idx gc c vals g a, ← flatMap_finRange_val]
    simp only [ChildHash.groupCalls, hc, List.map_append, List.map_flatMap, List.map_map, List.map_cons,
      getD_ofFn_val, getD_drop_add]
    rfl
  | inr b =>
    show (walkCalls (stepFn hash (Spec.wordAF 9 gc g.val idx) 0) (G.child.w2 - 1 - (b : ℕ)) b
        ((vals.drop (voff c g.val)).headD 0)).map (stepFrame (Spec.wordAF 9 gc g.val idx) 0) = _
    rw [headD_drop]
    simp only [ChildHash.groupCalls, hc, List.map_map]
    rfl

/-- All groups: the oracle inputs are the framed abstract group calls. -/
theorem groupTraceL_listForm (c : Cover.Codeword G.child) (vals : List (BitVec 129)) :
    groupTraceL hash G.child idx gc 0 (listForm c) vals =
      ((List.finRange G.child.k).flatMap
        (((schemeOf G hash sk conv octr).child idx gc).groupCalls c (childView c vals))).map
          fun x => frame G (Call.ofChild idx gc x) := by
  rw [groupTraceL_eq, listForm_length, ← flatMap_finRange_val, List.map_flatMap]
  congr 1
  funext g
  simp only [Nat.zero_add, listForm_getD]
  exact entryTrace_listForm G hash sk conv octr idx gc c vals g

/-- **The child**: SPEC-B's `childFromSig` on the list form of a codeword computes the abstract `recPk` of
the view. -/
theorem eval_childFromSig (c : Cover.Codeword G.child) (vals : List (BitVec 129)) :
    Spec.eval hash (Spec.childFromSig G.child idx gc (listForm c) vals) =
      ((schemeOf G hash sk conv octr).child idx gc).recPk c (childView c vals) := by
  simp only [Spec.childFromSig, Spec.eval_bind, Spec.eval_ask, Spec.eval_pure, eval_groupsFromSig,
    groupEndsL_listForm G hash sk conv octr]
  rfl

/-- The oracle inputs of `childFromSig` are the framed abstract calls of the child. -/
theorem qtrace_childFromSig (c : Cover.Codeword G.child) (vals : List (BitVec 129)) :
    Spec.qtrace hash (Spec.childFromSig G.child idx gc (listForm c) vals) =
      (((schemeOf G hash sk conv octr).child idx gc).calls c (childView c vals)).map
        fun x => frame G (Call.ofChild idx gc x) := by
  simp only [Spec.childFromSig, Spec.qtrace_bind, Spec.qtrace_ask, Spec.qtrace_pure, eval_groupsFromSig,
    qtrace_groupsFromSig, groupEndsL_listForm G hash sk conv octr,
    groupTraceL_listForm G hash sk conv octr, ChildHash.calls, List.map_append, List.map_cons,
    List.map_nil, List.append_nil]
  rfl

end Codeword

/-! ### Trees and the top level -/

section Top

variable (G : Spec.Gen) (hash : Hash) (sk : SecretKey) (conv : List Spec.GroupW → Cover.Codeword G.child)
  (octr : ℕ → ℕ → ℕ)

/-- SPEC-B's `verifyTree` on the list form of a codeword: the abstract climb from the abstract child
public key. -/
theorem eval_verifyTree (idx t c' : ℕ) (c : Cover.Codeword G.child)
    (part : List (BitVec 129) × List (BitVec 128)) :
    Spec.eval hash (Spec.verifyTree G idx t c' (listForm c) part) =
      climb (nodeFn hash (Spec.fnodeWord idx)) (fun e => part.2.getD e 0) 0 (t * 2 ^ G.a + c') G.a
        (((schemeOf G hash sk conv octr).child idx (t * 2 ^ G.a + c')).recPk c (childView c part.1)) := by
  simp only [Spec.verifyTree, Spec.Gen.n, Spec.eval_bind, eval_climb,
    eval_childFromSig G hash sk conv octr, pow_zero, Nat.div_one]

theorem qtrace_verifyTree (idx t c' : ℕ) (c : Cover.Codeword G.child)
    (part : List (BitVec 129) × List (BitVec 128)) :
    Spec.qtrace hash (Spec.verifyTree G idx t c' (listForm c) part) =
      (((schemeOf G hash sk conv octr).child idx (t * 2 ^ G.a + c')).calls c (childView c part.1)).map
          (fun x => frame G (Call.ofChild idx (t * 2 ^ G.a + c') x)) ++
        (climbCalls (nodeFn hash (Spec.fnodeWord idx)) (fun e => part.2.getD e 0) 0 (t * 2 ^ G.a + c') G.a
          (((schemeOf G hash sk conv octr).child idx (t * 2 ^ G.a + c')).recPk c (childView c part.1))).map
            (nodeFrame (Spec.fnodeWord idx)) := by
  simp only [Spec.verifyTree, Spec.Gen.n, Spec.qtrace_bind, qtrace_climb,
    qtrace_childFromSig G hash sk conv octr, eval_childFromSig G hash sk conv octr, pow_zero, Nat.div_one]

/-- The selection that the fields of an admissible digest give. -/
def selOfFields (f : Spec.Gen.DigestFields) : Selection (shapeOf G) G.child :=
  ⟨f.idx, fun t => f.cs.getD t.val 0, fun t => conv (G.unrankCodeword (f.ranks.getD t.val 0))⟩

theorem select_schemeOf (d : BitVec 256) :
    (schemeOf G hash sk conv octr).select d = (G.parseDigest d).map (selOfFields G conv) := rfl

variable {G hash conv}

theorem rankOf_of_parse {msg : Message} {p : Spec.SigParts} {f : Spec.Gen.DigestFields}
    (hf : G.parseDigest (hash (Spec.digestInput p.R msg p.dctr)) = some f) (t : ℕ) :
    rankOf G hash msg p t = f.ranks.getD t 0 := by
  simp [rankOf, hf]

variable (G hash conv)

/-- Tree `t` of the verifier is the abstract `recRoot` of the view. -/
theorem recRoot_eq {msg : Message} {p : Spec.SigParts} {f : Spec.Gen.DigestFields}
    (hf : G.parseDigest (hash (Spec.digestInput p.R msg p.dctr)) = some f) (t : Fin G.kt)
    (hw : G.unrankCodeword (f.ranks.getD t.val 0) =
      listForm (conv (G.unrankCodeword (f.ranks.getD t.val 0)))) :
    Spec.eval hash (Spec.verifyTree G f.idx t.val (f.cs.getD t.val 0)
        (G.unrankCodeword (f.ranks.getD t.val 0)) (p.fparts.getD t.val ([], []))) =
      (schemeOf G hash sk conv octr).recRoot (selOfFields G conv f) (sigView G hash conv msg p) t := by
  rw [hw, eval_verifyTree G hash sk conv octr]
  simp only [Scheme.recRoot, Scheme.recChildPk, sigView, viewOf, selOfFields, Shape.gc,
    rankOf_of_parse hf]
  rfl

/-- The oracle inputs of tree `t` of the verifier are the framed abstract `treeCalls`. -/
theorem qtrace_tree_eq {msg : Message} {p : Spec.SigParts} {f : Spec.Gen.DigestFields}
    (hf : G.parseDigest (hash (Spec.digestInput p.R msg p.dctr)) = some f) (t : Fin G.kt)
    (hw : G.unrankCodeword (f.ranks.getD t.val 0) =
      listForm (conv (G.unrankCodeword (f.ranks.getD t.val 0)))) :
    Spec.qtrace hash (Spec.verifyTree G f.idx t.val (f.cs.getD t.val 0)
        (G.unrankCodeword (f.ranks.getD t.val 0)) (p.fparts.getD t.val ([], []))) =
      ((schemeOf G hash sk conv octr).treeCalls (selOfFields G conv f)
        (sigView G hash conv msg p) t).map (frame G) := by
  rw [hw, qtrace_verifyTree G hash sk conv octr]
  simp only [Scheme.treeCalls, Scheme.recChildPk, sigView, viewOf, selOfFields, Shape.gc,
    rankOf_of_parse hf, List.map_append, List.map_map]
  rfl

/-- The roots the verifier recomputes are the abstract `recRoot`s of the view. -/
theorem roots_eq {msg : Message} {p : Spec.SigParts} {f : Spec.Gen.DigestFields}
    (hf : G.parseDigest (hash (Spec.digestInput p.R msg p.dctr)) = some f)
    (hw : ∀ t, t < G.kt → G.unrankCodeword (f.ranks.getD t 0) =
      listForm (conv (G.unrankCodeword (f.ranks.getD t 0)))) :
    ((List.range G.kt).map fun t => Spec.eval hash (Spec.verifyTree G f.idx t (f.cs.getD t 0)
        (G.unrankCodeword (f.ranks.getD t 0)) (p.fparts.getD t ([], [])))) =
      List.ofFn ((schemeOf G hash sk conv octr).recRoot (selOfFields G conv f)
        (sigView G hash conv msg p)) := by
  rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
  apply List.map_congr_left
  intro t _
  exact recRoot_eq G hash sk conv octr hf t (hw t.val t.isLt)

/-- The oracle inputs of the trees of the verifier are the framed abstract tree calls. -/
theorem trees_qtrace_eq {msg : Message} {p : Spec.SigParts} {f : Spec.Gen.DigestFields}
    (hf : G.parseDigest (hash (Spec.digestInput p.R msg p.dctr)) = some f)
    (hw : ∀ t, t < G.kt → G.unrankCodeword (f.ranks.getD t 0) =
      listForm (conv (G.unrankCodeword (f.ranks.getD t 0)))) :
    ((List.range G.kt).map fun t => Spec.qtrace hash (Spec.verifyTree G f.idx t (f.cs.getD t 0)
        (G.unrankCodeword (f.ranks.getD t 0)) (p.fparts.getD t ([], [])))).flatten =
      ((List.finRange (shapeOf G).kt).flatMap ((schemeOf G hash sk conv octr).treeCalls
        (selOfFields G conv f) (sigView G hash conv msg p))).map (frame G) := by
  rw [List.map_flatMap]
  refine (flatMap_finRange_val G.kt (fun t => Spec.qtrace hash (Spec.verifyTree G f.idx t
    (f.cs.getD t 0) (G.unrankCodeword (f.ranks.getD t 0)) (p.fparts.getD t ([], []))))).symm.trans ?_
  show List.flatMap _ (List.finRange (shapeOf G).kt) = _
  congr 1
  funext t
  exact qtrace_tree_eq G hash sk conv octr hf t (hw t.val t.isLt)

/-- **The verifier's verdict.** For a signature that parses to `p` with an admissible digest of fields
`f`, `Spec.verify` returns `true` iff the abstract layers of the instance map the recomputed few-time
public key to `pk`. -/
theorem verify_eval {msg : Message} {pk : BitVec 128} {sig : Bytes G.S} {p : Spec.SigParts}
    {f : Spec.Gen.DigestFields} (hdec : Spec.decodeSig G sig = some p)
    (hf : G.parseDigest (hash (Spec.digestInput p.R msg p.dctr)) = some f)
    (hw : ∀ t, t < G.kt → G.unrankCodeword (f.ranks.getD t 0) =
      listForm (conv (G.unrankCodeword (f.ranks.getD t 0)))) :
    Spec.eval hash (Spec.verify G msg pk sig) =
      ((schemeOf G hash sk conv octr).layersFrom f.idx (sigView G hash conv msg p) 0 G.d
        ((schemeOf G hash sk conv octr).recFKey (selOfFields G conv f)
          (sigView G hash conv msg p))).elim false (fun top => top == pk) := by
  have hroots := roots_eq G hash sk conv octr hf hw
  have hlay := eval_verifyLayers G hash sk conv octr f.idx p (sigView G hash conv msg p).fsig
  simp only [Spec.verify, hdec]
  rw [Spec.eval_ask_bind]
  simp only [hf, Spec.eval_bind, Spec.eval_mapM, Spec.eval_ask, hroots, hlay]
  split
  · rename_i h
    have h' : (schemeOf G hash sk conv octr).layersFrom f.idx (sigView G hash conv msg p) 0 G.d
        ((schemeOf G hash sk conv octr).recFKey (selOfFields G conv f)
          (sigView G hash conv msg p)) = none := h
    rw [h']
    rfl
  · rename_i top h
    have h' : (schemeOf G hash sk conv octr).layersFrom f.idx (sigView G hash conv msg p) 0 G.d
        ((schemeOf G hash sk conv octr).recFKey (selOfFields G conv f)
          (sigView G hash conv msg p)) = some top := h
    rw [h']
    rfl

/-- **The verifier's oracle inputs.** For a signature that parses to `p` with an admissible digest, the
oracle inputs of `Spec.verify`, in order, are the frames of the abstract trace of the view. -/
theorem verify_qtrace {msg : Message} {pk : BitVec 128} {sig : Bytes G.S} {p : Spec.SigParts}
    {f : Spec.Gen.DigestFields} (hdec : Spec.decodeSig G sig = some p)
    (hf : G.parseDigest (hash (Spec.digestInput p.R msg p.dctr)) = some f)
    (hw : ∀ t, t < G.kt → G.unrankCodeword (f.ranks.getD t 0) =
      listForm (conv (G.unrankCodeword (f.ranks.getD t 0)))) :
    Spec.qtrace hash (Spec.verify G msg pk sig) =
      ((schemeOf G hash sk conv octr).trace msg (sigView G hash conv msg p)).map (frame G) := by
  have hroots := roots_eq G hash sk conv octr hf hw
  have htrees := trees_qtrace_eq G hash sk conv octr hf hw
  have hlayE := eval_verifyLayers G hash sk conv octr f.idx p (sigView G hash conv msg p).fsig
  have hlayQ := qtrace_verifyLayers G hash sk conv octr f.idx p (sigView G hash conv msg p).fsig
  have hsel : (schemeOf G hash sk conv octr).select ((schemeOf G hash sk conv octr).mdig
      (sigView G hash conv msg p).dctr (sigView G hash conv msg p).R msg) =
      some (selOfFields G conv f) := by
    show (G.parseDigest (hash (Spec.digestInput p.R msg p.dctr))).map (selOfFields G conv) = _
    rw [hf]
    rfl
  rw [Scheme.trace_of_select _ hsel]
  simp only [Spec.verify, hdec]
  rw [Spec.qtrace_ask_bind]
  simp only [hf, Spec.qtrace_bind, Spec.qtrace_mapM, Spec.qtrace_ask, Spec.eval_mapM,
    Spec.eval_ask, hroots, hlayE, hlayQ, htrees, Scheme.forestCalls, List.map_cons, List.map_append,
    List.append_assoc, List.cons_append, List.nil_append]
  split <;> simp only [Spec.qtrace_pure, List.append_nil] <;> rfl

/-- **An accepting run of `Spec.verify`**: the signature parses (padding bits zero), its digest is
admissible, and the abstract layers of the instance map the recomputed few-time public key to `pk`. `hW`:
the unranked words of an admissible digest are list forms of the codewords `conv` returns (V2). -/
theorem verify_accepts {msg : Message} {pk : BitVec 128} {sig : Bytes G.S}
    (hW : ∀ d f, G.parseDigest d = some f → ∀ t, t < G.kt →
      G.unrankCodeword (f.ranks.getD t 0) = listForm (conv (G.unrankCodeword (f.ranks.getD t 0))))
    (h : Spec.eval hash (Spec.verify G msg pk sig) = true) :
    ∃ p f, Spec.decodeSig G sig = some p ∧
      G.parseDigest (hash (Spec.digestInput p.R msg p.dctr)) = some f ∧
      (schemeOf G hash sk conv octr).layersFrom f.idx (sigView G hash conv msg p) 0 G.d
        ((schemeOf G hash sk conv octr).recFKey (selOfFields G conv f)
          (sigView G hash conv msg p)) = some pk := by
  cases hdec : Spec.decodeSig G sig with
  | none =>
    simp only [Spec.verify, hdec] at h
    exact absurd h (by simp)
  | some p =>
    cases hf : G.parseDigest (hash (Spec.digestInput p.R msg p.dctr)) with
    | none =>
      simp only [Spec.verify, hdec] at h
      rw [Spec.eval_ask_bind] at h
      simp only [hf] at h
      exact absurd h (by simp)
    | some f =>
      rw [verify_eval G hash sk conv octr hdec hf (hW _ f hf)] at h
      cases hl : (schemeOf G hash sk conv octr).layersFrom f.idx (sigView G hash conv msg p) 0 G.d
          ((schemeOf G hash sk conv octr).recFKey (selOfFields G conv f)
            (sigView G hash conv msg p)) with
      | none =>
        rw [hl] at h
        exact absurd h (by simp)
      | some top =>
        rw [hl] at h
        have hh : (top == pk) = true := h
        have htop : top = pk := beq_iff_eq.mp hh
        exact ⟨p, f, rfl, hf, by rw [htop] at hl; exact hl⟩

end Top

end ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge

#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge.verify_eval
#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge.verify_qtrace
#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge.verify_accepts
