import ShrincsGolfCandidate.Match.SkelCorrOut
import ShrincsGolfCandidate.Match.Bind2Dec
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2769.Corr
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Wire (wireHMsg wirePrfMsg wireHWots)
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2769.Bind (leafAt_lt)
attribute [local irreducible] decodeHMsg decodeHMsgTarget authTopJoin decodeSig encodeSig wireHMsg wireHN merkleNodeOf
def Signed (h : Hash) (seed : BitVec 128) (q3 : VT × VT) (gd : GoodDigest) (r : MRVal) (sig : Sig) : Prop :=
  ∃ (f : FtsOut) (q : VT × VT) (o : Nat → LayerOut) (msg : Nat → Node × Node) (ds : Nat → List Nat) (w : Nat → VT × VT), FMade h seed gd f q ∧
    (∀ l < 4, Made h seed gd.pos l (msg l) (o l) (ds l) (w l)) ∧ w 3 = q3 ∧ msg 0 = f.top ∧ msg 1 = (o 0).top ∧ msg 2 = (o 1).top ∧ msg 3 = (o 2).top ∧
    sig = encodeSig (mkSig r gd.pos f o)
attribute [local irreducible] decodeHWotsTarget wireHWots evalWithAnswerFn fullU
theorem offer_good (h : Hash) (c : Ctx) (t : Tr) (k : Nat) (hk : 0 < k) (p : HTPos)
    {l : Nat} (hl : l < 4) (up q : VT × VT)
    (e : evalWithAnswerFn h (fullU (upCtx c k l (htTree l p.nat) (p.leafAt l))
      (accU (skipOK l) l (auth0Strip l (sibling p l up)).2) t k) = some q) :
    PairGood h c t k q ∧
    WordAt h p l up (nodesOf q) 0 ((decodeHWotsTarget l (auth0Strip l (sibling p l up)).2
      (h (wireHWots l (htTree l p.nat) (p.leafAt l) 0 q.1.val q.2.val))).getD []) := by
  obtain ⟨g, a⟩ := Signer.fullU_good h _ _ _ _ _ e
  refine ⟨Signer.pair_congr h (c' := c) (c := upCtx c k l (htTree l p.nat) (p.leafAt l)) rfl rfl hk
    (fun j hj => by funext i n x y; exact if_neg hj.ne) g, ?_⟩
  rw [show (upCtx c k l (htTree l p.nat) (p.leafAt l)).ask k 0 0 q.1.val q.2.val =
    wireHWots l (htTree l p.nat) (p.leafAt l) 0 q.1.val q.2.val from if_pos rfl] at a
  obtain ⟨ds, hd, ho⟩ := accU_some a
  rw [hd]
  exact ⟨by interval_cases l <;> decide, skipOK_rule ho, decodeTarget hd⟩
theorem same_parent {l : Nat} (hl : l < 3) {p r : HTPos} (e : htTree l p.nat = htTree l r.nat) :
    htTree (l+1) p.nat = htTree (l+1) r.nat ∧ p.leafAt (l+1) = r.leafAt (l+1) := by
  have hp0 : p.lf0.val < 512 := p.lf0.isLt
  have hp1 : p.lf1.val < 992 := p.lf1.isLt
  have hp2 : p.lf2.val < 512 := p.lf2.isLt
  have hr0 : r.lf0.val < 512 := r.lf0.isLt
  have hr1 : r.lf1.val < 992 := r.lf1.isLt
  have hr2 : r.lf2.val < 512 := r.lf2.isLt
  interval_cases l <;> norm_num [htTree, htBitOffset, htHeight, HTPos.nat, HTPos.leafAt] at e ⊢ <;> omega
abbrev Wins := List ((Nat × Nat) × Selected)
def parent (q3 : VT × VT) (ws : Wins) (p : HTPos) (l : Nat) : Option (VT × VT) :=
  if l = 3 then some q3 else (ws.lookup (l,htTree l p.nat)).map Selected.pair
def GoodWin (h : Hash) (seed : BitVec 128) (p : HTPos) (l : Nat) (w : Selected) : Prop :=
  PairGood h (htCtx l (htTree l p.nat) (nodesL h seed l (htTree l p.nat))) (htShape l) (htHeight l) w.pair
def CacheOK (h : Hash) (seed : BitVec 128) (q3 : VT × VT) (ws : Wins) : Prop :=
  ∀ (p : HTPos) (l : Nat), l < 3 → ∀ w, ws.lookup (l,htTree l p.nat) = some w →
    GoodWin h seed p l w ∧ ∃ up, parent q3 ws p (l+1) = some up ∧ WordAt h p (l+1) up (nodesOf w.pair) 0 w.word
theorem parent_keep {ws : Wins} {key : Nat × Nat} (miss : ws.lookup key = none) (w : Selected)
    {q3 up : VT × VT} {p : HTPos} {l : Nat} (e : parent q3 ws p l = some up) :
    parent q3 ((key,w)::ws) p l = some up := by
  unfold parent at *
  split_ifs at * with h
  · exact e
  rw [List.lookup_cons]
  cases he : (l, htTree l p.nat) == key with
  | false => exact e
  | true => rw [eq_of_beq he, miss] at e; cases e
theorem cache_add {h : Hash} {seed : BitVec 128} {q3 up : VT × VT} {ws : Wins} {l : Nat}
    {p : HTPos} {w : Selected} (hc : CacheOK h seed q3 ws) (hl : l < 3)
    (miss : ws.lookup (l,htTree l p.nat) = none) (hp : parent q3 ws p (l+1) = some up)
    (g : GoodWin h seed p l w) (hw : WordAt h p (l+1) up (nodesOf w.pair) 0 w.word) :
    CacheOK h seed q3 (((l,htTree l p.nat),w)::ws) := by
  intro r j hj v hv
  rw [List.lookup_cons] at hv
  cases he : (j,htTree j r.nat) == (l,htTree l p.nat) with
  | false =>
    rw [he] at hv
    obtain ⟨g',u,hu,hw'⟩ := hc r j hj v hv
    exact ⟨g',u,parent_keep miss w hu,hw'⟩
  | true =>
    rw [he] at hv
    obtain rfl := Option.some.inj hv
    obtain ⟨rfl,et⟩ := Prod.mk.inj (eq_of_beq he)
    obtain ⟨et',ef⟩ := same_parent hj et
    refine ⟨?_,up,parent_keep miss w ?_,hw.lim,hw.rule,?_⟩
    · unfold GoodWin; rw [et]; exact g
    · unfold parent; rw [et']; exact hp
    · unfold sibling; rw [et',ef]; exact hw.dec
theorem signTreeM_made {h : Hash} {seed : BitVec 128} {q3 : VT × VT}
    (p : HTPos) {l : Nat} (hl : l < 3) {c c' : PrefixCache} (hc : CacheOK h seed q3 c.wins)
    {up : VT × VT} (hp : parent q3 c.wins p (l+1) = some up) {w : Selected} {a : Active}
    (e : evalWithAnswerFn h (signTreeM seed p l (sibling p (l+1) up) c) = some (w,a,c')) :
    CacheOK h seed q3 c'.wins ∧ parent q3 c'.wins p l = some w.pair ∧ GoodWin h seed p l w ∧
      WordAt h p (l+1) up (nodesOf w.pair) 0 w.word ∧ a = activeAt h seed l (htTree l p.nat) (p.leafAt l) := by
  have hl4 : l < 4 := by omega
  rw [signTreeM] at e
  dsimp only at e
  cases hit : c.wins.lookup (l,htTree l p.nat) with
  | some v =>
    rw [hit] at e
    dsimp only at e
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, ← coef, eval_leaf, evalWithAnswerFn_pure] at e
    obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e) |>.imp_right Prod.mk.inj
    obtain ⟨g,u,hu,hw⟩ := hc p l hl v hit
    rw [hp] at hu
    cases hu
    exact ⟨hc,by rw [parent, if_neg hl.ne, hit]; rfl,g,hw,rfl⟩
  | none =>
    rw [hit] at e
    dsimp only at e
    rw [evalWithAnswerFn_bind, eval_leaves h seed hl4 _ _ (by rintro i ⟨⟩; exact leafAt_lt p l hl4),
      evalWithAnswerFn_bind] at e
    dsimp only at e
    generalize hq : evalWithAnswerFn h (fullU _ _ _ _) = s at e
    rcases s with _ | q
    · rw [evalWithAnswerFn_pure] at e; cases e
    obtain ⟨g,hw⟩ := offer_good h _ _ (htHeight l) (by interval_cases l <;> decide) p (l := l+1) (by omega) up q hq
    dsimp only at e
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure] at e
    rw [Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    refine ⟨cache_add hc hl hit hp g ?_, ?_, g, ?_, rfl⟩
    · dsimp only [upCtx]; rw [if_pos rfl]; exact hw
    · simp [parent, hl.ne]
    · dsimp only [upCtx]; rw [if_pos rfl]; exact hw
def AttemptOK (h : Hash) (seed : BitVec 128) (q3 : VT × VT) (gd : GoodDigest) (r : MRVal) :
    PrefixCache ⊕ Sig → Prop
  | .inl c => CacheOK h seed q3 c.wins
  | .inr sig => Signed h seed q3 gd r sig
section
variable {h : Hash} {seed : BitVec 128} {q3 : VT × VT} (h3 : PairGood h (htCtx 3 0 (nodesL h seed 3 0)) (htShape 3) (htHeight 3) q3)
include h3
end
section
attribute [local irreducible] htShape searchM signLoopM htTreeM nodesL pkRootOf
theorem keygen_eq {h : Hash} {sk : SecretKey} {t : TreeOut} {q3 : VT × VT} (ht : evalWithAnswerFn h (htTreeM (skSeedOf sk) 3 0) = t) (hq : t.top = some q3) :
    evalWithAnswerFn h (keygenIdeal sk) = evalWithAnswerFn h (pkChainM (nodesOf q3)) := by
  unfold keygenIdeal
  simp only [evalWithAnswerFn_bind, ht, hq, Option.map_some, Option.getD_some]
end
end ShrincsGolfCandidate.S2769.Corr
