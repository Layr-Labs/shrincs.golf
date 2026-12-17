import ShrincsGolfCandidate.Match.UnsentGame

/-! Closed calls either agree with the refreshed table or
are bad checks for every reply. The two root repetitions are handled separately
from the search and are always open at their planted inputs. -/
namespace ShrincsGolfCandidate.S2769.Red.PkG
open ShrincsGolf OracleComp
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Red (decodeBy_spec decodeBy_eq decodeBy_none prfMsgFrame
  queryTag_of_prfMsgFrame prfMsgFrame_wirePrfMsg)
open ShrincsGolfCandidate.S2769.BudU (tkl adr_circ)

theorem frame_siteQuery (s : Site) (xs : List Node) (h : xs.length = (parents s).length)
    (hv : s.virtual = false) (hs : s.inSearch = false) :
    frame (siteQuery s xs) = some (s,xs) := by
  rw [frame_site s xs h,hv,hs]; rfl

theorem node_kind {c : NodeCall} (hc : c.Ok) :
    tkl c.q % 4096 = 512 ∨ tkl c.q % 4096 = 1280 ∨ tkl c.q % 4096 = 1536 := by
  obtain ⟨t,k,i,n,a,b⟩ := c
  cases t with
  | ht l tr =>
    left
    change tkl ((STree.ht l tr).ask k i n a b) % 4096 = 512
    rw [PkACD.ht_ask hc.1,wireHN,(adr_circ ..).1]
    change (2 % 16 * 2^8 + l.val % 16 * 2^12) % 4096 = 512
    omega
  | fts p =>
    simp only [NodeCall.q, PkACD.fts_ask hc, (adr_circ ..).1, PkACD.nodeKind]
    split <;> decide

theorem frame_node {c : NodeCall} (hc : c.Ok) : frame c.q = none := by
  refine decodeBy_none fun ⟨s,xs⟩ hs e => ?_
  rcases PkACD.site_plain hs.2.2 xs with hp | ⟨l,tr,lf,n,rfl⟩
  · exact PkACD.inside_not_plain (e.symm ▸ PkACD.node_inside c) hp
  · have hh := node_kind hc
    have he := congrArg tkl e
    dsimp only [siteQuery,Fold.wireFoldLeaf] at he
    rw [(adr_circ ..).1] at he
    change 1 % 16 * 2^8 + l.val % 16 * 2^12 = tkl c.q at he
    omega

theorem guard_apart (g : GuardRead) :
    nodeFrame g.q = none ∧ rootFrame g.q = none ∧ wotsFrame g.q = none ∧ rootRepFrame g.q = none := by
  have he : tkl g.q = 768 := (adr_circ 1 (by decide) _ _ _ _ _ _ _).1.trans (by rfl)
  refine ⟨decodeBy_none fun c hc e => ?_, decodeBy_none fun p _ e => ?_,
    decodeBy_none fun p _ e => ?_,decodeBy_none fun p _ e => ?_⟩
  · have hk := node_kind hc
    rw [e,he] at hk; omega
  · have hh := (PkACD.root_header p.1 p.2).1
    rw [e,he] at hh; omega
  · exact absurd (((tag_wots _ _ _ _).symm.trans (congrArg queryTag e)).trans (tag_guard _)) (by decide)
  · exact PkACD.rootRep_ne_site g.site [g.x] p.1 p.2 (g.physical.symm.trans e.symm)

theorem no_circuit {q : Query} (hn : queryTag q ≠ TAG_CIRCUIT) :
    frame q = none ∧ nodeFrame q = none ∧ rootFrame q = none := by
  refine ⟨?_,?_,?_⟩ <;> refine Option.eq_none_iff_forall_ne_some.2 fun a ha => hn ?_ <;> rw [← (decodeBy_spec ha).2]
  exacts [PkACD.queryTag_siteQuery _ _,tag_node _,PkACD.queryTag_root _ _]

theorem no_prf {q : Query} (hn : queryTag q ≠ TAG_PRF) : prfAny q = none :=
  decodeBy_none fun _ _ e => hn ((congrArg queryTag e.symm).trans (PkACD.queryTag_prfQuery ..))

theorem no_msg {q : Query} (hn : queryTag q ≠ TAG_PRF_MSG) : prfMsgFrame q = none :=
  Option.eq_none_iff_forall_ne_some.2 fun _ ha => hn (queryTag_of_prfMsgFrame ha)

theorem prfAny_query (sk : BitVec 128) (c : PrfCall) :
    prfAny (prfQuery sk c) = some (sk,c) :=
  decodeBy_eq (a := (sk,c)) (f := fun a : BitVec 128 × PrfCall => prfQuery a.1 a.2)
    (fun _ _ _ _ e => Prod.ext_iff.2 (PkACD.prfQuery_inj e)) trivial

variable {w : Plant} {raw : CtrTab} {sd : List GoodDigest} {sw : Words} {q : Query}

theorem closed_node {c : NodeCall} (hc : c.Ok)
    (hm : c.q ∈ callsOf w.vals (w.sr c.t) c.t)
    (h : openAns w raw sd sw c.q = none) (T : Words) (y : BitVec 256) :
    queryBad T sd sw c.q y w := by
  simp only [openAns,queryBad,frame_node hc,nodeFrame_q hc] at h ⊢
  exact .inl (Classical.byContradiction (masked hm h))

theorem closed_guard (g : GuardRead) (hm : g.q ∈ callsOf w.vals (w.sr (.fts g.pos)) (.fts g.pos))
    (h : openAns w raw sd sw g.q = none) (T : Words) (y : BitVec 256) :
    queryBad T sd sw g.q y w := by
  obtain ⟨hn,hr,hw,he⟩ := guard_apart g
  have hp := no_prf (q:=g.q) (by rw [tag_guard];decide)
  have hmsg := no_msg (q:=g.q) (by rw [tag_guard];decide)
  simp only [openAns,queryBad,g.frame_none,hn,hr,hw,he,hp,hmsg,guardFrame_q] at h ⊢
  exact ⟨g,rfl,.inl (Classical.byContradiction (masked hm h))⟩

theorem closed_offer (f : WotsLeaf) (a b : Node)
    (hm : msgQ f a b ∈ callsOf w.vals (w.sr f.sub) f.sub)
    (h : openAns w raw sd sw (msgQ f a b) = none) (T : Words) (y : BitVec 256) :
    queryBad T sd sw (msgQ f a b) y w := by
  have tag := Unsent4.msg_tag f a b
  obtain ⟨hf,hn,hr⟩ := no_circuit (q:=msgQ f a b) (by rw [tag];decide)
  have hp := no_prf (q:=msgQ f a b) (by rw [tag];decide)
  have hmsg := no_msg (q:=msgQ f a b) (by rw [tag];decide)
  have hw : wotsFrame (msgQ f a b) = some (f,0,a,b) := wotsFrame_wotsQuery _ (by decide) _ _
  simp only [openAns,queryBad,hf,hn,hr,hw,hp,hmsg,Option.map_eq_none_iff] at h ⊢
  exact .inl ⟨Option.not_isSome_iff_eq_none.mp (masked hm h),hm⟩

theorem closed_search {t : STree} (hm : q ∈ callsOf w.vals (w.sr t) t)
    (h : openAns w raw sd sw q = none) (T : Words) (y : BitVec 256) : queryBad T sd sw q y w := by
  rcases mem_calls hm with ⟨c,hc,rfl,rfl⟩ | ⟨g,rfl,rfl⟩ | ⟨f,a,b,hu,rfl⟩
  · exact closed_node hc hm h T y
  · exact closed_guard g hm h T y
  · obtain rfl := up_some hu
    exact closed_offer f a b hm h T y

theorem closed_site {s : Site} (hv : s.virtual = false) (hs : s.inSearch = false)
    (used : Examined w s) (h : openAns w raw sd sw (canonicalQuery w.vals s) = none) (T : Words) (y : BitVec 256) :
    queryBad T sd sw (canonicalQuery w.vals s) y w := by
  have he := frame_siteQuery s ((parents s).map (labelNode w.vals)) (List.length_map _) hv hs
  simp only [openAns,queryBad,canonicalQuery,he] at h ⊢
  refine .inl ⟨?_,fun i u hi _ => by rw [List.getElem?_map,hi];rfl⟩
  by_contra hd
  push Not at hd
  rw [if_pos ⟨rfl,hd,used⟩] at h
  cases h

theorem always_root (w : Plant) (raw : CtrTab) (sd : List GoodDigest) (sw : Words) :
    let p := rootPair w.vals w.sr
    openAns w raw sd sw (rootQuery p.1 p.2) = some w.rt.first := by
  intro p
  have hn : nodeFrame (rootQuery p.1 p.2) = none :=
    decodeBy_none fun _ hc => J8.node_ne_root hc _ _
  simp only [openAns,J8.frame_root,hn,J8.rootFrame_rootQuery p,if_pos (show p = rootPair w.vals w.sr from rfl)]

theorem closed_key {pa : PrfTab} (hpa : pa ∈ support (prfGiven w)) {pm : MsgTab} {k : HKey}
    (hk : keyLoc w.key (w.tab pa pm raw) k = some q) (hu : unused w q = none)
    (h : openAns w raw sd sw q = none) (T : Words) (y : BitVec 256) : queryBad T sd sw q y w := by
  have hv := Plant.tab_vals hpa pm raw
  cases k with
  | prf c =>
    have e : prfQuery (skSeedOf w.key) c = q := Option.some.inj hk
    subst q
    obtain ⟨hf,hn,hr⟩ := no_circuit (q:=prfQuery (skSeedOf w.key) c)
      (by rw [PkACD.queryTag_prfQuery];decide)
    simp only [queryBad,hf,hn,hr,prfAny_query]
  | msg m =>
    have e : wirePrfMsg (skPrfOf w.key) m = q := Option.some.inj hk
    subst q
    obtain ⟨hf,hn,hr⟩ := no_circuit (q:=wirePrfMsg (skPrfOf w.key) m)
      (by rw [queryTag_wirePrfMsg];decide)
    have hp := no_prf (q:=wirePrfMsg (skPrfOf w.key) m) (by rw [queryTag_wirePrfMsg];decide)
    simp only [queryBad,hf,hn,hr,hp,prfMsgFrame_wirePrfMsg]
  | site s =>
    obtain ⟨hvir,hse,e⟩ := PkACD.site_loc hk
    rw [HTab.siteQ,hv] at e
    subst q
    apply closed_site hvir hse _ h T y
    by_contra hn
    rw [unused,canonicalQuery,frame_siteQuery _ _ (List.length_map _) hvir hse] at hu
    simp [hn] at hu
  | srch x i =>
    have hm : q ∈ callsOf w.vals (w.sr x) x := by
      rw [keyLoc,hv] at hk
      exact List.mem_of_getElem? hk
    exact closed_search hm h T y
  | root =>
    rw [keyLoc,hv,show (w.tab pa pm raw).sr = w.sr from rfl] at hk
    obtain rfl := Option.some.inj hk
    rw [always_root] at h
    cases h
  | rootRep j =>
    have e : rootRepQuery j (w.rt.input j) = q := Option.some.inj hk
    rw [← e,openRep_eq,if_pos rfl] at h
    cases h
  | wots => cases hk

/-- The mask touches precisely the canonical HT sites outside the tape. -/
theorem unused_spec {s : Site} (hu : unused w q = some s) :
    canonicalQuery w.vals s = q ∧ ¬ Examined w s ∧ s.virtual = false ∧ s.inSearch = false := by
  unfold unused at hu
  split at hu
  · rename_i r xs he
    split at hu
    · rename_i hc
      obtain rfl := Option.some.inj hu
      exact ⟨by rw [canonicalQuery,← hc.1]; exact (decodeBy_spec he).2,
        hc.2,(decodeBy_spec he).1.2⟩
    · cases hu
  · cases hu

theorem unused_eq (w : Plant) (s : Site) (h : ¬ Examined w s) :
    unused w (canonicalQuery w.vals s) = some s := by
  cases s <;> try exact (h trivial).elim
  rw [unused,canonicalQuery,frame_siteQuery _ _ (List.length_map _) rfl rfl]
  exact if_pos ⟨rfl,h⟩

theorem refresh_msg (w : Plant) (base : Hash) (r : MRVal) (m : Message) :
    refresh w base (wireHMsg (widen r) m) = base (wireHMsg (widen r) m) := by
  have hf := (no_circuit (q:=wireHMsg (widen r) m) (by rw [queryTag_wireHMsg];decide)).1
  rw [refresh,unused,hf]
  rfl

theorem closed_ans {pa : PrfTab} (hpa : pa ∈ support (prfGiven w))
    (pm : MsgTab) (raw : CtrTab) (base : Hash) (_hc : SignedConsistent sd sw)
    (h : openAns w raw sd sw q = none) (T : Words) :
    planted w.key (w.tab pa pm raw) base q = refresh w base q ∨ ∀ y, queryBad T sd sw q y w := by
  cases hu : unused w q with
  | none =>
    rw [refresh,hu,Option.map_none,Option.getD_none]
    by_cases hk : ∃ k, keyLoc w.key (w.tab pa pm raw) k = some q
    · obtain ⟨k,hk⟩ := hk
      exact .inr (closed_key hpa hk hu h T)
    · exact .inl ((plan w.key).plant_none (fun k he => hk ⟨k,he⟩) base)
  | some s =>
    obtain ⟨rfl,_,hv,hs⟩ := unused_spec hu
    have he := PlantU.site w.key (w.tab pa pm raw) base s hv hs
    rw [Plant.tab_vals hpa] at he
    rw [refresh,hu]
    exact .inl he

section
variable {a b : Plant}

theorem offer_lookup (w : Plant) {f : WotsLeaf} {c : Nat} {x y : Node}
    (hf : wotsFrame q = some (f,c,x,y)) :
    w.readAt f.sub q = if c = 0 then w.readAt f.sub (msgQ f x y) else none := by
  by_cases hc : c = 0
  · rw [if_pos hc,← (decodeBy_spec hf).2,hc]; rfl
  · have hn : q ∉ callsOf w.vals (w.sr f.sub) f.sub := by
      intro hm
      have e := msg_frame hf hm
      exact hc (wotsQuery_inj (decodeBy_spec hf).1 (by decide : 0 < 2^24)
        ((decodeBy_spec hf).2.trans e)).2.1
    rw [if_neg hc,Plant.readAt,if_neg hn]

theorem offer_seen (h : Seen sd sw a b) {f : WotsLeaf} {c : Nat} {x y : Node}
    (hf : wotsFrame q = some (f,c,x,y)) :
    (openRead b f.sub q (sw f).isSome).map (shiftAns f.l (parentCarry b.vals b.sr f)) =
      (openRead a f.sub q (sw f).isSome).map (shiftAns f.l (parentCarry a.vals a.sr f)) := by
  unfold openRead
  split
  · rename_i hs
    have hp : Pub sd sw (.ht f.l f.tree) := .inr ⟨f.leaf,hs⟩
    rw [offer_lookup b hf,offer_lookup a hf,h.offers f hs,parentCarry,parentCarry,h.htPair _ _ hp]
  · simp only [Option.map_none]

theorem node_seen (h : Seen sd sw a b) {c : NodeCall} (hc : c.Ok) :
    openRead b c.t c.q (¬ EarlyNode sd sw c b) = openRead a c.t c.q (¬ EarlyNode sd sw c a) := by
  have e := congrFun (h.records sd sw (fun _ hg => hg) (fun _ _ hz => hz)) (.inl c)
  dsimp only [publicReads] at e
  unfold openRead
  by_cases hb : EarlyNode sd sw c b <;> by_cases ha : EarlyNode sd sw c a <;> simp [hc,hb,ha] at e ⊢ <;> exact e

theorem guard_seen (h : Seen sd sw a b) (g : GuardRead) :
    openRead b (.fts g.pos) g.q (¬ g.hidden sd b) =
    openRead a (.fts g.pos) g.q (¬ g.hidden sd a) := by
  have e := congrFun (h.records sd sw (fun _ hg => hg) (fun _ _ hz => hz)) (.inr g)
  dsimp only [publicReads] at e
  unfold openRead
  by_cases hb : g.hidden sd b <;> by_cases ha : g.hidden sd a <;> simp [hb,ha] at e ⊢ <;> exact e

theorem top_values (w : Plant) (p : PosN) :
    let t := STree.fts p
    let atTop := fun i => (w.selected t (posULog p.val+1) i).map VT.val
    topA w.vals (w.sr t) t = (atTop 0).bind fun x => (atTop 1).map fun y => (x,y) := by
  dsimp only [Plant.selected,chosenA,topA]
  cases pairA w.vals (w.sr (.fts p)) (.fts p) with
  | none => rfl
  | some t =>
    rw [Option.bind_some,Option.bind_some,STree.height,PkH.sub_top _ (by omega),PkH.sub_top _ (by omega)]
    rfl

theorem tops_seen (h : Seen sd sw a b) {t : STree} (hp : Pub sd sw t) :
    topA b.vals (b.sr t) t = topA a.vals (a.sr t) t := by
  cases t with
  | ht l tr => rw [topA,topA,h.htPair l tr hp]
  | fts p =>
    have hi : 2 ≤ posULog p.val+1 := by unfold posULog; omega
    rw [top_values,top_values]
    dsimp only
    rw [(h.fts p hp).1 _ 0 hi,(h.fts p hp).1 _ 1 hi]

theorem word_read (w : Plant) (f : WotsLeaf) :
    wordU (skipOK f.l.val) w.vals (stream (w.sr f.sub)) f =
    (topA w.vals (w.sr f.sub) f.sub).bind fun p =>
      (w.readAt f.sub (msgQ f p.1 p.2)).bind (decodeHWotsTarget f.l.val 0) := by
  rw [wordU,topA,pairA_some (sub_up f)]
  cases he : pairU (skipOK f.l.val) w.vals (stream (w.sr f.sub)) f with
  | none => rfl
  | some p =>
    have hm : msgQ f p.1.val p.2.val ∈ callsOf w.vals (w.sr f.sub) f.sub := by
      rw [callsOf_some (sub_up f)];exact (Memo.accepted he).1
    simp only [Option.bind_some,Option.map_some,nodesOf,Plant.readAt,if_pos hm]
    rw [Memo.answer,← callsOf_some (sub_up f),Memo.callsOf_fresh hm]
    rfl

theorem signed_word (h : Seen sd sw a b) (raw : CtrTab) {f : WotsLeaf}
    (hs : (sw f).isSome) (hp : Pub sd sw f.sub) :
    wordsOf b.vals b.sr raw f = wordsOf a.vals a.sr raw f := by
  rw [wordsOf,wordsOf,word_read,word_read,tops_seen h hp]
  simp only [h.offers f hs]

theorem words_seen (raw : CtrTab) (h : Seen sd sw a b) (f : WotsLeaf) :
    (wordsOf b.vals b.sr raw f).isSome = (wordsOf a.vals a.sr raw f).isSome ∧
    ((sw f).isSome → SignedConsistent sd sw → wordsOf b.vals b.sr raw f = wordsOf a.vals a.sr raw f) := by
  rw [SignU.word_some,SignU.word_some]
  exact ⟨h.al f, fun hs hc => signed_word h raw hs ((pub_sub hc f).mpr hs)⟩

end
end ShrincsGolfCandidate.S2769.Red.PkG
