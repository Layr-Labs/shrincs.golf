-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Security.OfferFresh
import ShrincsGolfCandidate.CamusA156.Scheme.Security.HardPath
import ShrincsGolfCandidate.CamusA156.Scheme.Security.OfferTailRates
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
set_option exponentiation.threshold 22000
section
noncomputable section
namespace A156.Supply
open A156.Flow A156.Window A156.Trace A156.Frequency A156.Sampling
open A156.Support A156.OfferFresh A156.OfferCheck A156.Frozen A156.Detach
open A156.Leaves A156.Pools A156.Retire
open scoped Classical
def kindOf (q : Query) : Nat:=value q / 2^8 % 16
def layerOf (q : Query) : Nat:=value q / 2^12 % 16
def treeOf (q : Query) : Nat:=value q / 2^64 % 2^64
def posOf (q : Query) : Nat:=value q / 2^64 % 2^40
theorem hdr_lt (tg k l i j s m : Nat) : hdr tg k l i j s m < 2^64:=by
 unfold hdr
 omega
theorem circuit_low128 (k l t i j s : Nat) (ns : List Node) :
   value (circuit k l t i j s ns) % 2^128 =
     hdr 0 k l i j s (hi ns) + t % 2^64 * 2^64:=by
 have hh:=hdr_lt 0 k l i j s (hi ns)
 unfold circuit
 split
 · simp only [value,BitVec.toNat_ofNat]
   have hdvd : (2^128 : Nat) ∣ 2^1024:=Nat.pow_dvd_pow 2 (by decide)
   rw [Nat.mod_mod_of_dvd _ hdvd]
   omega
 · simp only [value,Flow.one,BitVec.toNat_ofNat]
   have hdvd : (2^128 : Nat) ∣ 2^512:=Nat.pow_dvd_pow 2 (by decide)
   rw [Nat.mod_mod_of_dvd _ hdvd]
   omega
theorem circuit_fst_ne_two {k : Nat} (hk : k ≠ 2) (l t i j s : Nat) (ns : List Node) :
    (circuit k l t i j s ns).1=0:=by
  rw [circuit_length,if_neg hk]
theorem circuit_kind (k l t i j s : Nat) (ns : List Node) :
  kindOf (circuit k l t i j s ns)=k % 16:=by
 have hlow:=circuit_low128 k l t i j s ns
 have hh:=hdr_lt 0 k l i j s (hi ns)
 unfold kindOf
 have h1 : value (circuit k l t i j s ns) / 2^8 % 16 =
   (value (circuit k l t i j s ns) % 2^128) / 2^8 % 16:=by omega
 rw [h1,hlow]
 unfold hdr
 omega
theorem circuit_layer (k l t i j s : Nat) (ns : List Node) :
  layerOf (circuit k l t i j s ns)=l % 16:=by
 have hlow:=circuit_low128 k l t i j s ns
 have hh:=hdr_lt 0 k l i j s (hi ns)
 unfold layerOf
 have h1 : value (circuit k l t i j s ns) / 2^12 % 16 =
   (value (circuit k l t i j s ns) % 2^128) / 2^12 % 16:=by omega
 rw [h1,hlow]
 unfold hdr
 omega
theorem circuit_tree (k l t i j s : Nat) (ns : List Node) :
  treeOf (circuit k l t i j s ns)=t % 2^64:=by
 have hlow:=circuit_low128 k l t i j s ns
 have hh:=hdr_lt 0 k l i j s (hi ns)
 unfold treeOf
 have h1 : value (circuit k l t i j s ns) / 2^64 % 2^64 =
   (value (circuit k l t i j s ns) % 2^128) / 2^64 % 2^64:=by omega
 rw [h1,hlow]
 omega
theorem circuit_pos (k l t i j s : Nat) (ns : List Node) :
  posOf (circuit k l t i j s ns)=t % 2^40:=by
 have hlow:=circuit_low128 k l t i j s ns
 have hh:=hdr_lt 0 k l i j s (hi ns)
 unfold posOf
 have h1 : value (circuit k l t i j s ns) / 2^64 % 2^40 =
   (value (circuit k l t i j s ns) % 2^128) / 2^64 % 2^40:=by omega
 rw [h1,hlow]
 omega
theorem bg_mod_40 (pos l o : Nat) : bg pos l o % 2^40=pos % 2^40:=by
 unfold bg
 omega
theorem positionWord_lt (p : Position) : positionWord p < 2^40:=by
 unfold positionWord
 have h0:=p.f0.isLt
 have h1:=p.f1.isLt
 have h2:=p.f2.isLt
 have h3:=p.f3.isLt
 omega
theorem positionWord_inj {p q : Position} (h : positionWord p=positionWord q) : p=q:=by
  cases p with
  | mk a0 a1 a2 a3 =>
    cases q with
    | mk b0 b1 b2 b3 =>
      simp only [positionWord] at h
      have ha0:=a0.isLt; have ha1:=a1.isLt; have ha2:=a2.isLt; have ha3:=a3.isLt
      have hb0:=b0.isLt; have hb1:=b1.isLt; have hb2:=b2.isLt; have hb3:=b3.isLt
      simp only [Position.mk.injEq,Fin.ext_iff]
      omega
theorem treeAt_lt (p : Position) (l : Layer) : treeAt p l < 2^64:=by
 have h1:=p.f1.isLt; have h2:=p.f2.isLt; have h3:=p.f3.isLt
 match l with
 | ⟨0,_⟩=>simp [treeAt]; omega
 | ⟨1,_⟩=>simp [treeAt]; omega
 | ⟨2,_⟩=>simp [treeAt]; omega
 | ⟨3,_⟩=>simp [treeAt]
theorem lookup_eq_iff_treeAt_lower {p q : Position} {l : Layer} (nz : l ≠ 0) :
    lookup p l=lookup q l ↔ treeAt p (Frozen.lower l)=treeAt q (Frozen.lower l):=by
  refine ⟨OfferCheck.same_lower nz,?_⟩
  intro h
  have hp1:=p.f1.isLt; have hp2:=p.f2.isLt; have hp3:=p.f3.isLt
  have hq1:=q.f1.isLt; have hq2:=q.f2.isLt; have hq3:=q.f3.isLt
  have hl : l=1∨l=2∨l=3:=by
    match l with
    | ⟨0,_⟩=>exact False.elim (nz rfl)
    | ⟨1,_⟩=>exact .inl rfl
    | ⟨2,_⟩=>exact .inr (.inl rfl)
    | ⟨3,_⟩=>exact .inr (.inr rfl)
  rcases hl with rfl | rfl | rfl <;>
    simp only [show Frozen.lower 1 = 0 by rfl, show Frozen.lower 2 = 1 by rfl,
      show Frozen.lower 3=2 by rfl,treeAt] at h <;>
    simp only [lookup,treeAt,leafAt,Prod.mk.injEq,true_and] <;> omega
theorem terminalPRF_tag (key : Key) (pos idx comp : Nat) :
  Detach.tag (terminalPRF key pos idx comp)=1:=by
 rw [terminalPRF,Detach.one_tag]
 unfold hdr
 omega
theorem testAt_tag (l : Layer) (tree lf : Nat) (pair : Pair) :
  Detach.tag (testAt l tree lf pair)=4:=by
 rw [testAt,Detach.one_tag]
 omega
def Private (p : Position) (l : Layer) (q : Query) : Prop :=
 q.1=0∧Detach.tag q=0 ∧
 if l=0 then
  (kindOf q=9∨kindOf q=10)∧posOf q=positionWord p
 else
  kindOf q=3∧layerOf q=(Frozen.lower l).val∧treeOf q=treeAt p (Frozen.lower l)
def oneBlocks : List Query:=Support.union (n:=512) (fun v=>[⟨0,v⟩])
def privQueries (p : Position) (l : Layer) : List Query :=
 oneBlocks.filter (fun q=>decide (Private p l q))
theorem mem_oneBlocks_iff (q : Query) : q ∈ oneBlocks ↔ q.1=0:=by
 constructor
 · intro h
   rw [oneBlocks,Support.union,List.mem_flatMap] at h
   obtain ⟨v,_,hv⟩:=h
   simp only [List.mem_singleton] at hv
   rw [hv]
 · intro h
   rcases q with ⟨n,v⟩
   change n=0 at h
   subst h
   exact Support.part (n:=512) (fun w=>[⟨0,w⟩]) v List.mem_cons_self
theorem mem_privQueries_iff (p : Position) (l : Layer) (q : Query) :
  q ∈ privQueries p l ↔ Private p l q:=by
 simp only [privQueries,List.mem_filter,decide_eq_true_eq,mem_oneBlocks_iff]
 exact ⟨And.right,fun h=>⟨h.1,h⟩⟩
theorem privQueries_subset_domain {M : Type} (s : Signer M) (sk : Secret) (u : Verifier)
    (p : Position) (l : Layer) : privQueries p l ⊆ Support.domain s sk u:=by
  intro q hq
  have hpriv:=(mem_privQueries_iff p l q).mp hq
  rcases q with ⟨n,v⟩
  have hn : n=0:=hpriv.1
  subst hn
  exact Support.one_block s sk u v
theorem not_private_of_tag {p : Position} {l : Layer} {q : Query}
    (ht : Detach.tag q ≠ 0) : ¬ Private p l q :=
  fun h=>ht h.2.1
theorem not_private_of_kind {p : Position} {l : Layer} {q : Query}
    (h3 : kindOf q ≠ 3) (h9 : kindOf q ≠ 9) (h10 : kindOf q ≠ 10) : ¬ Private p l q:=by
  intro h
  have hk:=h.2.2
  by_cases h0 : l=0
  · simp only [if_pos h0] at hk
    rcases hk.1 with e | e
    · exact h9 e
    · exact h10 e
  · simp only [if_neg h0] at hk
    exact h3 hk.1
theorem not_private_circuit_other (p : Position) (l : Layer) (k ly t i j s : Nat) (ns : List Node)
  (h3 : k % 16 ≠ 3) (h9 : k % 16 ≠ 9) (h10 : k % 16 ≠ 10) :
  ¬ Private p l (circuit k ly t i j s ns):=by
 apply not_private_of_kind <;> rw [circuit_kind] <;> assumption
theorem not_private_testAt (p : Position) (l m : Layer) (tree lf : Nat) (pair : Pair) :
  ¬ Private p l (testAt m tree lf pair) :=
 not_private_of_tag (by rw [testAt_tag]; decide)
theorem read_pure {A : Type} {ok : Query→ Prop} (x : A) : Reads ok (pure x : CoreJob A).run :=
  read_done x
theorem read_bind {A B : Type} {ok : Query→ Prop} {p : CoreJob A} {k : A→ CoreJob B}
    (hp : Reads ok p.run) (hk : ∀ a,Reads ok (k a).run) : Reads ok (p >>= k).run :=
  read_link hp hk
theorem read_call {ok : Query→ Prop} {q : Query} (safe : Core q) (hq : ok q) :
    Reads ok (call q safe).run :=
  read_ask q _ hq (fun _=>read_done _)
theorem read_hash {ok : Query→ Prop} (b k l t i j s : Nat) (ns : List Node)
    (hq : ok (circuit k l t i j s ns)) : Reads ok (hash b k l t i j s ns).run :=
  read_bind (read_call _ hq) (fun _=>read_pure _)
theorem read_many {A : Type} {ok : Query→ Prop} (f : Nat→ CoreJob A) (n i : Nat)
    (hf : ∀ j,Reads ok (f j).run) : Reads ok (many f n i).run :=
  read_series _ n i hf
theorem read_walk {ok : Query→ Prop} (step : Nat→ Node→ CoreJob Node) (n i : Nat) (v : Node)
    (hs : ∀ k x,Reads ok (step k x).run) : Reads ok (walk step n i v).run:=by
  induction n generalizing i v with
  | zero=>exact read_pure _
  | succ n ih =>
    exact read_bind (hs i v) (fun w=>read_bind (ih (i + 1) w) (fun _=>read_pure _))
theorem collect_reads {ok : Query→ Prop} (level : Nat→ Nodes→ CoreJob (Nodes × Hist))
    (hl : ∀ i xs,Reads ok (level i xs).run) (n : Nat) (xs : Nodes) :
    Reads ok (collect level n xs).run:=by
  induction n generalizing xs with
  | zero=>exact read_pure _
  | succ n ih =>
    exact read_bind (hl n xs) fun z=>read_bind (ih z.1) (fun _=>read_pure _)
attribute [local irreducible] series chain many walk collect
theorem eval_eq_of_reads {A : Type} {ok : Query→ Prop} {g h : World}
    (eq : ∀ x,ok x→ h x=g x) {p : CoreJob A} (hp : Reads ok p.run) :
    eval h p=eval g p :=
  congrArg Prod.snd ((play_eq_iff p.run g h).mpr fun x hx=>eq x (hp g x hx))
def CtxReads (ok : Query→ Prop) (c : Ctx) : Prop :=
 ∀ k i n x y,Reads ok (c.ask k i n x y).run
def CursorReads (ok : Query→ Prop) : Cursor→ Prop
 | .lazy c _ _ _ _ _ _=>CtxReads ok c
 | .batch _=>True
attribute [local irreducible] Frozen.ownerShape Frozen.htShape
theorem startCursor_reads {ok : Query→ Prop} {c : Ctx} (hc : CtxReads ok c) (k : Nat) (t : Tr) :
    CursorReads ok (startCursor c k t):=by
  cases t <;> simp [startCursor,CursorReads,hc]
theorem ownerCursor_reads {ok : Query→ Prop} (q : Position) (f : Forest)
    (hc : CtxReads ok (ownerCtx (positionWord q) (ownerPairs f))) :
    CursorReads ok (ownerCursor q f) :=
  startCursor_reads hc (ownerLog q) (ownerShape (ownerLog q))
theorem treeCursor_reads {ok : Query→ Prop} (v : Layer) (t : Nat) (rs : List Node)
    (hc : CtxReads ok (treeCtx v.val t rs)) :
    CursorReads ok (treeCursor v t rs) :=
  startCursor_reads hc (ht v.val) (htShape v.val)
theorem fillM_reads {ok : Query→ Prop} (b : Nat)
    {nl nr : St→ CoreJob (Option VT × St)}
    (hl : ∀ s,Reads ok (nl s).run) (hr : ∀ s,Reads ok (nr s).run)
    (fuel : Nat) (h : Half) : Reads ok (fillM b nl nr fuel h).run:=by
  induction fuel generalizing h with
  | zero=>exact read_pure _
  | succ fuel ih =>
    rw [fillM]
    split
    · exact read_pure _
    · split
      · apply read_bind (hl h.l)
        rintro ⟨x,l'⟩
        cases x with
        | none=>exact read_pure _
        | some x=>exact ih _
      · apply read_bind (hr h.r)
        rintro ⟨y,r'⟩
        cases y with
        | none=>exact read_pure _
        | some y=>exact ih _
theorem nextM_reads {ok : Query→ Prop} {c : Ctx} (hc : CtxReads ok c)
    (t : Tr) (k i : Nat) (s : St) : Reads ok (nextM c t k i s).run:=by
  induction t generalizing k i s with
  | tip r =>
    cases s with
    | tip seen =>
      rw [nextM]
      split
      · exact read_bind (hc k i seen.length _ _) (fun _=>read_pure _)
      · exact read_pure _
    | join=>exact read_pure _
  | join b n tl tr ihl ihr =>
    cases s with
    | tip=>exact read_pure _
    | join seen l r xs ys q =>
      rw [nextM]
      split
      · apply read_bind (fillM_reads b (ihl (k - 1) (2 * i)) (ihr (k - 1) (2 * i + 1)) _ _)
        rintro ⟨okb,h⟩
        dsimp only
        cases okb with
        | false=>exact read_pure _
        | true =>
          cases h.q with
          | nil=>exact read_pure _
          | cons p q' => exact read_bind (hc k i 0 p.1.val p.2.val) (fun _ => read_pure _)
      · exact read_pure _
theorem forL_reads {A B : Type} {ok : Query→ Prop} {f : A→ CoreJob B}
    (hf : ∀ a,Reads ok (f a).run) (xs : List A) : Reads ok (forL f xs).run:=by
  induction xs with
  | nil=>exact read_pure _
  | cons a xs ih =>
    exact read_bind (hf a) (fun _=>read_bind ih (fun _=>read_pure _))
theorem addM_reads {ok : Query→ Prop} {c : Ctx} (hc : CtxReads ok c)
    (k i : Nat) (ps : List Pair) (m : List (Pair × Node)) :
    Reads ok (addM c k i ps m).run:=by
  induction ps generalizing m with
  | nil=>exact read_pure _
  | cons p ps ih =>
    rw [addM]
    split
    · exact ih m
    · exact read_bind (hc k i 0 p.1 p.2) (fun _=>ih _)
theorem batchM_reads {ok : Query→ Prop} {c : Ctx} (hc : CtxReads ok c)
    (t : Tr) (k i : Nat) (s : St) : Reads ok (batchM c t k i s).run:=by
  induction t generalizing k i s with
  | tip r =>
    cases s with
    | tip seen =>
      rw [batchM]
      exact read_bind (forL_reads (fun n=>hc k i n _ _) _) (fun _=>read_pure _)
    | join=>exact read_pure _
  | join b n tl tr ihl ihr =>
    cases s with
    | tip=>exact read_pure _
    | join seen l r _ _ _ =>
      rw [batchM]
      refine read_bind (ihl (k - 1) (2 * i) l) fun _ =>
        read_bind (ihr (k - 1) (2 * i + 1) r) fun _ =>
        read_bind (addM_reads hc k i _ seen) fun _=>read_pure _
theorem searchM_reads {ok : Query→ Prop} {c : Ctx} (hc : CtxReads ok c)
    (t : Tr) (k : Nat) : Reads ok (searchM c t k).run:=by
  cases t with
  | tip=>exact read_pure _
  | join b _ tl tr =>
    rw [searchM]
    apply read_bind (fillM_reads b (nextM_reads hc tl (k - 1) 0) (nextM_reads hc tr (k - 1) 1) _ _)
    rintro ⟨_,h⟩
    dsimp only
    cases h.q with
    | cons=>exact read_pure _
    | nil =>
      refine read_bind (batchM_reads hc tl (k - 1) 0 h.l) fun _ =>
        read_bind (batchM_reads hc tr (k - 1) 1 h.r) fun _=>read_pure _
theorem advance_reads {ok : Query→ Prop} {c : Cursor} (hc : CursorReads ok c) :
    Reads ok (advance c).run:=by
  cases c with
  | batch ps=>exact read_pure _
  | lazy ctx b n tl tr k h =>
    rw [advance]
    apply read_bind (fillM_reads b (nextM_reads hc tl (k - 1) 0) (nextM_reads hc tr (k - 1) 1) _ _)
    rintro ⟨_,a⟩
    dsimp only
    split
    · exact read_pure _
    · split
      · refine read_bind (batchM_reads hc tl (k - 1) 0 a.l) fun _ =>
          read_bind (batchM_reads hc tr (k - 1) 1 a.r) fun _=>read_pure _
      · exact read_pure _
theorem advance_preserves_reads {ok : Query → Prop} {g : World} {c c' : Cursor} {pick : Pick}
    (hc : CursorReads ok c) (heq : eval g (advance c)=some (c',pick)) :
    CursorReads ok c' := by
  cases c with
  | batch ps =>
    cases ps with
    | nil=>simp [advance,fromList,eval_pure] at heq
    | cons a rest =>
      simp [advance,fromList,eval_pure] at heq
      rw [← heq.1]
      trivial
  | lazy ctx b n tl tr k h =>
    rw [advance,eval_bind] at heq
    cases hq : (eval g (fillM b (nextM ctx tl (k - 1) 0) (nextM ctx tr (k - 1) 1) (tl.cap + tr.cap) h)).2.q with
    | cons p ps =>
      simp only [hq,eval_pure,Option.some.injEq,Prod.mk.injEq] at heq
      rw [← heq.1]
      exact hc
    | nil =>
      simp only [hq] at heq
      split at heq
      · rw [eval_bind,eval_bind,eval_pure] at heq
        unfold fromList at heq
        split at heq
        · contradiction
        · simp only [Option.some.injEq,Prod.mk.injEq] at heq
          rw [← heq.1]
          trivial
      · simp [eval_pure] at heq
theorem ownerCtx_reads_private (p : Position) (tops : List Pair) :
   CtxReads (Private p 0) (ownerCtx (positionWord p) tops):=by
 intro k i n x y
 dsimp only [ownerCtx]
 split
 · apply read_hash
   refine ⟨circuit_fst_ne_two (by decide) ..,Detach.circuit_tag ..,?_⟩
   simp only [↓reduceIte,circuit_kind,circuit_pos,bg_mod_40,
     Nat.mod_eq_of_lt (positionWord_lt p)]
   exact ⟨by decide,trivial⟩
 · apply read_hash
   refine ⟨circuit_fst_ne_two (by decide) ..,Detach.circuit_tag ..,?_⟩
   simp only [↓reduceIte,circuit_kind,circuit_pos,bg_mod_40,
     Nat.mod_eq_of_lt (positionWord_lt p)]
   exact ⟨by decide,trivial⟩
theorem treeCtx_reads_private {p : Position} {l : Layer} (nz : l ≠ 0) (rs : List Node) :
    CtxReads (Private p l) (treeCtx (Frozen.lower l).val (treeAt p (Frozen.lower l)) rs):=by
  intro k i n x y
  apply read_hash
  refine ⟨circuit_fst_ne_two (by decide) ..,Detach.circuit_tag ..,?_⟩
  have hlt : (Frozen.lower l).val < 16:=by have:=(Frozen.lower l).isLt; omega
  simp only [if_neg nz,circuit_kind,circuit_layer,circuit_tree,
    Nat.mod_eq_of_lt hlt,Nat.mod_eq_of_lt (treeAt_lt p (Frozen.lower l))]
  exact ⟨by decide,trivial,trivial⟩
theorem topCtx_off_private (p : Position) (l : Layer) (rs : List Node) :
   CtxReads (fun x => ¬ Private p l x) (treeCtx 3 0 rs):=by
 intro k i n x y
 apply read_hash
 intro hpriv
 have hbody:=hpriv.2.2
 by_cases h0 : l=0
 · simp only [if_pos h0,circuit_kind] at hbody
   rcases hbody.1 with e | e <;> omega
 · simp only [if_neg h0,circuit_layer] at hbody
   have hl : (Frozen.lower l).val < 3:=by
     simp only [Frozen.lower]
     have hlt:=l.isLt
     have hpos : 0 < l.val:=Nat.pos_of_ne_zero (fun e=>h0 (Fin.ext e))
     omega
   have heq : 3 % 16=(Frozen.lower l).val:=hbody.2.1
   omega
theorem ownerCtx_off_private {p q : Position} {l : Layer} (diff : l ≠ 0∨q ≠ p)
    (tops : List Pair) :
    CtxReads (fun x => ¬ Private p l x) (ownerCtx (positionWord q) tops):=by
  intro k i n x y
  dsimp only [ownerCtx]
  split
  · apply read_hash
    intro hpriv
    have hbody:=hpriv.2.2
    by_cases h0 : l=0
    · simp only [if_pos h0,circuit_pos,bg_mod_40,Nat.mod_eq_of_lt (positionWord_lt q)] at hbody
      have hne : q ≠ p:=diff.resolve_left (fun h=>h h0)
      exact hne (positionWord_inj hbody.2)
    · simp only [if_neg h0,circuit_kind] at hbody
      omega
  · apply read_hash
    intro hpriv
    have hbody:=hpriv.2.2
    by_cases h0 : l=0
    · simp only [if_pos h0,circuit_pos,bg_mod_40,Nat.mod_eq_of_lt (positionWord_lt q)] at hbody
      have hne : q ≠ p:=diff.resolve_left (fun h=>h h0)
      exact hne (positionWord_inj hbody.2)
    · simp only [if_neg h0,circuit_kind] at hbody
      omega
theorem treeCtx_off_private {p q : Position} {l m : Layer} (nzm : m ≠ 0)
    (diff : m ≠ l∨lookup q m ≠ lookup p l) (rs : List Node) :
    CtxReads (fun x => ¬ Private p l x) (treeCtx (Frozen.lower m).val (treeAt q (Frozen.lower m)) rs):=by
  intro k i n x y
  apply read_hash
  intro hpriv
  have hbody:=hpriv.2.2
  by_cases h0 : l=0
  · simp only [if_pos h0,circuit_kind] at hbody
    rcases hbody.1 with e | e <;> omega
  · have hltm : (Frozen.lower m).val < 16 := by have := (Frozen.lower m).isLt; omega
    simp only [if_neg h0,circuit_layer,circuit_tree,
      Nat.mod_eq_of_lt hltm,Nat.mod_eq_of_lt (treeAt_lt q (Frozen.lower m))] at hbody
    have hm_eq : m=l:=by
      apply Fin.ext
      have hval:=hbody.2.1
      simp only [Frozen.lower] at hval
      have hm_pos : 0 < m.val:=Nat.pos_of_ne_zero (fun e=>nzm (Fin.ext e))
      have hl_pos : 0 < l.val:=Nat.pos_of_ne_zero (fun e=>h0 (Fin.ext e))
      omega
    subst hm_eq
    have hne : lookup q m ≠ lookup p m:=diff.resolve_left (fun h=>h rfl)
    exact hne ((lookup_eq_iff_treeAt_lower nzm).mpr hbody.2.2)
theorem topLeaf_off_private (p : Position) (l : Layer) (v lf : Nat) :
  Reads (fun x => ¬ Private p l x) (topLeaf v lf):=by
 unfold topLeaf
 refine read_link (read_series (ordinary v lf) 15 0 fun j =>
  read_chain _ 42 0 _ fun i a =>
   not_private_circuit_other p l _ _ _ _ _ _ _ (by decide) (by decide) (by decide)) fun xs => ?_
 refine read_link (read_series (absorb v lf xs) 4 15 fun j =>
  read_chain _ 42 0 _ fun i a =>
   not_private_circuit_other p l _ _ _ _ _ _ _ (by decide) (by decide) (by decide)) fun ms => ?_
 refine read_link (read_series (topEnd v lf xs ms) 3 19 fun j =>
  read_chain _ 42 0 _ fun i a =>
   not_private_circuit_other p l _ _ _ _ _ _ _ (by decide) (by decide) (by decide)) fun ys => ?_
 exact read_ask _ _
  (not_private_circuit_other p l _ _ _ _ _ _ _ (by decide) (by decide) (by decide))
  (fun _=>read_done _)
attribute [local irreducible] topLeaf
theorem topGroup_off_private (p : Position) (l : Layer) (k : Key) (g : Nat) :
  Reads (fun x => ¬ Private p l x) (topGroup k g):=by
 unfold topGroup
 refine read_link (read_series (fun j=>Flow.query (groupKey k 3 0 g j)) 5 0 fun j =>
  read_ask _ _ (not_private_of_tag (by rw [Detach.group_tag]; decide)) (fun _=>read_done _))
  fun xs=>read_series (fun j=>topLeaf (joinRaw xs) (4 * g + j)) 4 0
   (fun j=>topLeaf_off_private p l (joinRaw xs) (4 * g + j))
attribute [local irreducible] topGroup
theorem topRows_off_private (p : Position) (l : Layer) (k : Key) :
  Reads (fun x => ¬ Private p l x) (topRows k):=by
 unfold topRows
 exact read_link (read_series (topGroup k) 103 0 (topGroup_off_private p l k))
  (fun _=>read_done _)
theorem choose_off_private (p : Position) (l : Layer) (rs : List Node) :
  Reads (fun x => ¬ Private p l x) (Frozen.choose rs).run :=
 read_bind (searchM_reads (topCtx_off_private p l rs) _ _) (fun _=>read_pure _)
attribute [local irreducible] topRows Frozen.choose
theorem table_off_private (p : Position) (l : Layer) (r : Renderer) (k : Key) :
  Reads (fun x => ¬ Private p l x) (table (Frozen.signer r) k):=by
 unfold table Flow.choose Frozen.signer
 exact read_link (topRows_off_private p l k) fun rs =>
  read_link (choose_off_private p l rs) (fun _=>read_done _)
theorem coeffs_off_private (p : Position) (l : Layer) (k : Key) (m : Layer) (t g : Nat) :
  Reads (fun x => ¬ Private p l x) (coeffs k m t g).run :=
 read_bind (read_many (fun j=>call (groupKey k m.val t g j) (Detach.group_core ..)) 5 0 fun j =>
  read_call _ (not_private_of_tag (by rw [Detach.group_tag]; decide))) (fun _=>read_pure _)
attribute [local irreducible] coeffs
theorem fullLeaf_off_private (p : Position) (l : Layer) (m : Layer) (t lf v : Nat) :
  Reads (fun x => ¬ Private p l x) (fullLeaf m t lf v).run:=by
 unfold fullLeaf
 refine read_bind (read_many _ (lengthAt m - 7) 0 fun j =>
  read_walk _ (alphabet m - 1) 0 _ fun i x=>read_hash _ _ _ _ _ _ _ _
   (not_private_circuit_other p l _ _ _ _ _ _ _ (by decide) (by decide) (by decide))) fun _ => ?_
 refine read_bind (read_many _ (midCount m) (lengthAt m - 7) fun j =>
  read_walk _ (alphabet m - 1) 0 _ fun i x=>read_hash _ _ _ _ _ _ _ _
   (not_private_circuit_other p l _ _ _ _ _ _ _ (by decide) (by decide) (by decide))) fun _ => ?_
 refine read_bind (read_many _ (endCount m) (lengthAt m - 7 + midCount m) fun j =>
  read_walk _ (alphabet m - 1) 0 _ fun i x=>read_hash _ _ _ _ _ _ _ _
   (not_private_circuit_other p l _ _ _ _ _ _ _ (by decide) (by decide) (by decide))) fun _ => ?_
 exact read_bind (read_hash _ _ _ _ _ _ _ _
  (not_private_circuit_other p l _ _ _ _ _ _ _ (by unfold Bills.leafKind; decide) (by unfold Bills.leafKind; decide) (by unfold Bills.leafKind; decide))) (fun _=>read_pure _)
attribute [local irreducible] fullLeaf
theorem sibling_off_private (p : Position) (l : Layer) (k : Key) (m : Layer) (t lf : Nat) :
  Reads (fun x => ¬ Private p l x) (sibling k m t lf).run :=
 read_bind (coeffs_off_private p l k m t _) fun _ =>
  read_bind (fullLeaf_off_private p l m t _ _) (fun _=>read_pure _)
theorem fullGroup_off_private (p : Position) (l : Layer) (k : Key) (m : Layer) (t g : Nat) :
  Reads (fun x => ¬ Private p l x) (fullGroup k m t g).run:=by
 unfold fullGroup
 exact read_bind (coeffs_off_private p l k m t g) fun c =>
  read_many _ 4 0 fun j =>
   read_bind (fullLeaf_off_private p l m t (4 * g + j) c) (fun _=>read_pure _)
attribute [local irreducible] fullGroup
theorem canon_off_private (p : Position) (l : Layer) (k : Key) (m : Layer) (t : Nat) :
  Reads (fun x => ¬ Private p l x) (canon k m t).run:=by
 unfold canon
 exact read_bind (read_many (fullGroup k m t) (N m.val / 4) 0 (fullGroup_off_private p l k m t))
  (fun _=>read_pure _)
theorem privateChain_off_private (p : Position) (l : Layer) (k : Key) (pos j a : Nat) :
   Reads (fun x => ¬ Private p l x) (privateChain k pos j a).run:=by
 unfold privateChain
 exact read_bind (read_call _ (not_private_of_tag (by rw [terminalPRF_tag]; decide)))
   fun _=>read_walk _ 5 0 _ fun i x=>read_hash _ _ _ _ _ _ _ _
     (not_private_circuit_other p l _ _ _ _ _ _ _ (by decide) (by decide) (by decide))
attribute [local irreducible] privateChain
theorem bottom_off_private (p : Position) (l : Layer) (k : Key) (pos j : Nat) :
  Reads (fun x => ¬ Private p l x) (bottom k pos j).run:=by
 unfold bottom
 exact read_bind (privateChain_off_private p l k pos j 1) fun _ =>
  read_bind (privateChain_off_private p l k pos j 2) fun _ =>
  read_bind (read_hash _ _ _ _ _ _ _ _
   (not_private_circuit_other p l _ _ _ _ _ _ _ (by decide) (by decide) (by decide)))
  (fun _=>read_pure _)
attribute [local irreducible] bottom
theorem ringLevel_off_private (p : Position) (l : Layer) (pos i : Nat) (xs : Nodes) :
  Reads (fun x => ¬ Private p l x) (ringLevel pos i xs).run:=by
 unfold ringLevel
 refine read_bind (read_many _ 2053 0 fun j =>
  read_walk _ 8 0 _ fun s x=>read_hash _ _ _ _ _ _ _ _
   (not_private_circuit_other p l _ _ _ _ _ _ _ (by decide) (by decide) (by decide))) fun _ => ?_
 exact read_bind (read_many _ 2053 0 fun j =>
  read_hash _ _ _ _ _ _ _ _
   (not_private_circuit_other p l _ _ _ _ _ _ _ (by decide) (by decide) (by decide)))
  (fun _=>read_pure _)
attribute [local irreducible] ringLevel
theorem subLevel_off_private (p : Position) (l : Layer) (pos o i : Nat) (xs : Nodes) :
   Reads (fun x => ¬ Private p l x) (subLevel pos o i xs).run:=by
 unfold subLevel
 refine read_bind (read_many _ (2 ^ (i + 1)) 0 fun j =>
   read_walk _ (A156.Fts.ownerDepth i) 0 _ fun s x=>read_hash _ _ _ _ _ _ _ _
     (not_private_circuit_other p l _ _ _ _ _ _ _ (by decide) (by decide) (by decide))) fun _ => ?_
 refine read_bind ?_ (fun _=>read_pure _)
 split
 · exact read_pure _
 · exact read_many _ (2 ^ i) 0 fun j =>
     read_hash _ _ _ _ _ _ _ _
       (not_private_circuit_other p l _ _ _ _ _ _ _ (by decide) (by decide) (by decide))
attribute [local irreducible] subLevel
theorem forest_off_private (p : Position) (l : Layer) (k : Key) (q : Position) :
  Reads (fun x => ¬ Private p l x) (forest k q).run:=by
 unfold forest
 refine read_bind (read_many (bottom k (positionWord q)) 2053 0 (bottom_off_private p l k (positionWord q)))
  fun _ => ?_
 refine read_bind (collect_reads (ringLevel (positionWord q)) (ringLevel_off_private p l (positionWord q)) 38 _)
  fun _ => ?_
 exact read_bind (read_many _ (owners q) 0 fun o =>
  collect_reads (subLevel (positionWord q) o) (subLevel_off_private p l (positionWord q) o) 6 _)
  (fun _=>read_pure _)
attribute [local irreducible] table attempt Frozen.signer Frozen.forest Frozen.canon
 Frozen.sibling Frozen.advance Frozen.accepts Frozen.atPosition Frozen.siblingAt
theorem agreeOutside_privQueries {p : Position} {l : Layer} {g h : World}
    (eq : AgreeOutside (privQueries p l) g h) :
    ∀ x,¬ Private p l x→ h x=g x :=
  fun x hx=>eq x (fun m=>hx ((mem_privQueries_iff p l x).mp m))
theorem table_eq_outside {p : Position} {l : Layer} {g h : World}
    (eq : AgreeOutside (privQueries p l) g h) (r : Renderer) (k : Key) :
    play h (table (Frozen.signer r) k)=play g (table (Frozen.signer r) k) :=
  (play_eq_iff _ g h).mpr fun x hx =>
    agreeOutside_privQueries eq x (table_off_private p l r k g x hx)
theorem siblingAt_eq_outside {p : Position} {l : Layer} {g h : World}
    (eq : AgreeOutside (privQueries p l) g h) (k : Key) (t : Top) (m : Layer) (tr lf : Nat) :
    siblingAt h k t m tr lf=siblingAt g k t m tr lf:=by
  unfold siblingAt
  split
  · rfl
  · exact congrArg Pre.node (eval_eq_of_reads (agreeOutside_privQueries eq) (sibling_off_private p l k m tr lf))
theorem canonical_eq_outside {p : Position} {l : Layer} {g h : World}
    (eq : AgreeOutside (privQueries p l) g h) (k : Key) (q : Position) (m : Layer) :
    Frozen.canonical h k q m=Frozen.canonical g k q m:=by
  unfold Frozen.canonical
  split
  · exact congrArg (ownerCursor q) (eval_eq_of_reads (agreeOutside_privQueries eq) (forest_off_private p l k q))
  · exact congrArg (treeCursor (Frozen.lower m) (treeAt q (Frozen.lower m)))
      (eval_eq_of_reads (agreeOutside_privQueries eq) (canon_off_private p l k (Frozen.lower m) (treeAt q (Frozen.lower m))))
theorem accepts_eq_of_reads {ok : Query→ Prop} {g h : World}
    (eq : ∀ x,ok x→ h x=g x)
    {m : Layer} {tree lf : Nat} {nd : Node}
    (wots_ok : ∀ pair,ok (testAt m tree lf pair))
    {n j : Nat} {c : Cursor} (hc : CursorReads ok c) :
    accepts h m tree lf nd n j c=accepts g m tree lf nd n j c:=by
  induction n generalizing j c with
  | zero=>rw [accepts,accepts]
  | succ n ih =>
    rw [accepts,accepts,eval_eq_of_reads eq (advance_reads hc)]
    cases hstep : eval g (advance c) with
    | none=>rfl
    | some v =>
      obtain ⟨c',pick⟩:=v
      dsimp only
      rw [eq _ (wots_ok (nodes pick))]
      split
      · rfl
      · cases transition j (judge m nd (g (testAt m tree lf (nodes pick)))) with
        | none=>rfl
        | some j' => exact ih (advance_preserves_reads hc hstep)
theorem atPosition_eq_outside {p q : Position} {l m : Layer} {g h : World}
    (eq : AgreeOutside (privQueries p l) g h) (k : Key) (t : Top)
    (diff : m ≠ l∨lookup q m ≠ lookup p l) :
    atPosition h k t q m=atPosition g k t q m:=by
  rw [atPosition,atPosition,
    siblingAt_eq_outside eq k t m (treeAt q m) (leafAt q m),
    canonical_eq_outside eq k q m]
  apply accepts_eq_of_reads (agreeOutside_privQueries eq)
    (fun pair=>not_private_testAt p l m (treeAt q m) (leafAt q m) pair)
  unfold Frozen.canonical
  by_cases hm : m=0
  · rw [if_pos hm]
    have hdiff0 : l ≠ 0∨q ≠ p:=by
      rcases diff with hne | hlu
      · exact Or.inl (fun hl=>hne (hm.trans hl.symm))
      · by_cases hl : l=0
        · refine Or.inr fun hqp=>hlu ?_
          subst hm; subst hl; subst hqp; rfl
        · exact Or.inl hl
    exact ownerCursor_reads q _ (ownerCtx_off_private hdiff0 _)
  · rw [if_neg hm]
    exact treeCursor_reads (Frozen.lower m) (treeAt q (Frozen.lower m)) _
      (treeCtx_off_private hm diff _)
theorem code_eq_outside {p q : Position} {l : Layer} {g h : World}
    (eq : AgreeOutside (privQueries p l) g h) (k : Key) (t : Top)
    (diff : lookup q l ≠ lookup p l) :
    code (Frozen.gates h k t) q=code (Frozen.gates g k t) q:=by
  have hstep : ∀ m : Layer,atPosition h k t q m=atPosition g k t q m:=by
    intro m
    by_cases hm : m=l
    · subst hm
      exact atPosition_eq_outside eq k t (Or.inr diff)
    · exact atPosition_eq_outside eq k t (Or.inl hm)
  rw [Frozen.code_eq,Frozen.code_eq,hstep 0,hstep 1,hstep 2,hstep 3]
attribute [local irreducible] Frozen.gates
theorem failed_sheet_iff (r : Renderer) (sk : Secret) (g : World) (u : Leaf) :
   failed (sheet r sk g) u ↔
     ∃ t,(play g (table (Frozen.signer r) (seedOf sk))).2.2=some t ∧
       ∃ q : Position,lookup q u.1=u∧code (Frozen.gates g (seedOf sk) t) q=some u.1.val:=by
 rw [Physical.failed_iff (Frozen.signer r) sk (OfferCheck.valid r sk) g u]
 unfold Physical.hit
 constructor
 · rintro ⟨rows,t,htab,salt,d,hloc,hfail⟩
   refine ⟨t,congrArg Prod.snd htab,d.pos,hloc,?_⟩
   rw [← Frozen.agrees r g (seedOf sk) t rows salt d,hfail]
   rfl
 · rintro ⟨t,htab,q,hloc,hcode⟩
   obtain ⟨d,rfl⟩:=Detach.draw_exists q
   cases hpair : (play g (table (Frozen.signer r) (seedOf sk))).2 with
   | mk rows opt =>
     rw [hpair] at htab
     dsimp only at htab
     subst htab
     have hout : outcome (play g (attempt (Frozen.signer r) (seedOf sk) rows t 0 d)).2=some u.1.val :=
       (Frozen.agrees r g (seedOf sk) t rows 0 d).trans hcode
     refine ⟨rows,t,rfl,0,d,hloc,?_⟩
     generalize (play g (attempt (Frozen.signer r) (seedOf sk) rows t 0 d)).2=res at hout ⊢
     cases res with
     | inl k =>
       exact congrArg Sum.inl (Option.some.inj hout)
     | inr _ =>
       contradiction
theorem failed_eq_outside {p : Position} {l : Layer} {g h : World}
    (eq : AgreeOutside (privQueries p l) g h) (r : Renderer) (sk : Secret)
    {u : Leaf} (hlayer : u.1=l) (hne : u ≠ lookup p l) :
    failed (sheet r sk h) u ↔ failed (sheet r sk g) u:=by
  rw [failed_sheet_iff,failed_sheet_iff,table_eq_outside eq r (seedOf sk)]
  apply exists_congr
  intro t
  refine and_congr_right fun _=>exists_congr fun q=>and_congr_right fun hloc => ?_
  have hdiff : lookup q l ≠ lookup p l:=by
    rw [← hlayer] at hne ⊢
    rw [hloc]
    exact hne
  rw [code_eq_outside eq (seedOf sk) t hdiff]
theorem others_invariant_outside {a : Atlas} (r : Renderer) (sk : Secret)
    {l : Layer} {p : Position} {D : List Leaf}
    (sub : D ⊆ pool a l) (apart : lookup p l ∉ D) :
    InvariantOutside (privQueries p l) (Offer.others (sheet r sk) D):=by
  intro g h eq
  unfold Offer.others
  apply forall_congr'
  intro u
  apply imp_congr_right
  intro hu
  have hlayer : u.1=l:=Offer.pool_layer (sub hu)
  have hne : u ≠ lookup p l:=fun e=>apart (e ▸ hu)
  exact failed_eq_outside eq r sk hlayer hne
def cursorStep (c₀ : Cursor) (g : World) : Nat→ Option Cursor
 | 0=>some c₀
 | i + 1=>(cursorStep c₀ g i).bind fun c=>(eval g (advance c)).map Prod.fst
def cursorPair (c₀ : Cursor) (g : World) (i : Nat) : Option Pair :=
 (cursorStep c₀ g i).bind fun c=>(eval g (advance c)).map (fun z=>nodes z.2)
def cursorSupply (c₀ : Cursor) (g : World) : Nat→ Nat
 | 0=>0
 | n + 1 =>
  let i:=cursorSupply c₀ g n
  if i=n∧(cursorPair c₀ g n).isSome=true then n + 1 else i
def ownerInitCursor (p : Position) (tops : List Pair) : Cursor :=
 startCursor (ownerCtx (positionWord p) tops) (ownerLog p) (ownerShape (ownerLog p))
def treeInitCursor (l : Layer) (p : Position) (rs : List Node) : Cursor :=
 startCursor (treeCtx (Frozen.lower l).val (treeAt p (Frozen.lower l)) rs)
  (ht (Frozen.lower l).val) (htShape (Frozen.lower l).val)
theorem cursorStep_eq_cursor (k : Key) (p : Position) (l : Layer) (g : World) (i : Nat) :
  cursorStep (Frozen.canonical g k p l) g i=OfferCheck.cursor k p l g i:=by
 induction i with
 | zero=>rfl
 | succ i ih =>
  rw [cursorStep,OfferCheck.cursor,ih]
theorem cursorPair_eq_candidatePair (k : Key) (p : Position) (l : Layer) (g : World) (i : Nat) :
  cursorPair (Frozen.canonical g k p l) g i=candidatePair k p l g i:=by
 rw [cursorPair,candidatePair,cursorStep_eq_cursor]
theorem actual_eq_cursorSupply (sk : Secret) (p : Position) (l : Layer) (g : World) :
  actual sk p l g=cursorSupply (Frozen.canonical g (seedOf sk) p l) g (limit l):=by
 have go : ∀ n,supply (seedOf sk) p l g n =
   cursorSupply (Frozen.canonical g (seedOf sk) p l) g n:=by
  intro n
  induction n with
  | zero=>rfl
  | succ n ih =>
   rw [supply,cursorSupply,ih,cursorPair_eq_candidatePair]
 exact go (limit l)
theorem actual_eq_cursorSupply_fixed (sk : Secret) (p : Position) (l : Layer)
  {g₀ g : World} (eq : AgreeOutside (privQueries p l) g₀ g) :
  actual sk p l g=cursorSupply (Frozen.canonical g₀ (seedOf sk) p l) g (limit l):=by
 rw [actual_eq_cursorSupply,canonical_eq_outside eq (seedOf sk) p l]
theorem canonical_layer0 (g : World) (k : Key) (p : Position) :
  Frozen.canonical g k p 0=ownerInitCursor p (ownerPairs (eval g (forest k p))):=rfl
theorem canonical_layer_pos (g : World) (k : Key) (p : Position) {l : Layer} (nz : l ≠ 0) :
    Frozen.canonical g k p l=treeInitCursor l p (eval g (canon k (Frozen.lower l) (treeAt p (Frozen.lower l)))):=by
  rw [Frozen.canonical,if_neg nz]
  rfl
theorem cursorStep_reads_and_eq {ok : Query→ Prop} {c₀ : Cursor} (hc₀ : CursorReads ok c₀)
    {g h : World} (eq : ∀ x,ok x→ h x=g x) (i : Nat) :
    cursorStep c₀ h i=cursorStep c₀ g i ∧
    ∀ c,cursorStep c₀ g i=some c→ CursorReads ok c:=by
  induction i with
  | zero =>
    refine ⟨rfl,fun c hc => ?_⟩
    simp only [cursorStep,Option.some.injEq] at hc
    exact hc ▸ hc₀
  | succ i ih =>
    obtain ⟨heq,hread⟩:=ih
    rw [cursorStep,cursorStep,heq]
    cases hci : cursorStep c₀ g i with
    | none=>exact ⟨rfl,fun _ hc=>by simp at hc⟩
    | some c =>
      have hc : CursorReads ok c:=hread c hci
      have hadv : eval h (advance c)=eval g (advance c) :=
        eval_eq_of_reads eq (advance_reads hc)
      refine ⟨by simp only [Option.bind_some, hadv], fun c' hc' => ?_⟩
      simp only [Option.bind_some,Option.map_eq_some_iff] at hc'
      obtain ⟨⟨c₁,pick⟩,hst,rfl⟩:=hc'
      exact advance_preserves_reads hc hst
theorem cursorSupply_eq_of_reads {ok : Query→ Prop} {c₀ : Cursor} (hc₀ : CursorReads ok c₀)
    {g h : World} (eq : ∀ x,ok x→ h x=g x) (N : Nat) :
    cursorSupply c₀ h N=cursorSupply c₀ g N:=by
  induction N with
  | zero=>rfl
  | succ N ih =>
    rw [cursorSupply,cursorSupply,ih]
    have hpair : cursorPair c₀ h N=cursorPair c₀ g N:=by
      obtain ⟨hstep,hread⟩:=cursorStep_reads_and_eq hc₀ eq N
      rw [cursorPair,cursorPair,hstep]
      cases hci : cursorStep c₀ g N with
      | none=>rfl
      | some c =>
        simp only [Option.bind_some]
        rw [eval_eq_of_reads eq (advance_reads (hread c hci))]
    rw [hpair]
theorem ownerInitCursor_reads_private (p : Position) (tops : List Pair) :
  CursorReads (Private p 0) (ownerInitCursor p tops) :=
 startCursor_reads (ownerCtx_reads_private p tops) _ _
theorem treeInitCursor_reads_private {l : Layer} (nz : l ≠ 0) (p : Position) (rs : List Node) :
    CursorReads (Private p l) (treeInitCursor l p rs) :=
  startCursor_reads (treeCtx_reads_private nz rs) _ _
theorem owner_cursorSupply_depends_only_on_private (p : Position) (tops : List Pair) (N : Nat) :
  DependsOnlyOn (privQueries p 0) (fun g=>cursorSupply (ownerInitCursor p tops) g N):=by
 intro g h eq
 exact cursorSupply_eq_of_reads (ownerInitCursor_reads_private p tops)
  (fun x hx=>eq x ((mem_privQueries_iff p 0 x).mpr hx)) N
theorem tree_cursorSupply_depends_only_on_private {l : Layer} (nz : l ≠ 0)
    (p : Position) (rs : List Node) (N : Nat) :
    DependsOnlyOn (privQueries p l) (fun g=>cursorSupply (treeInitCursor l p rs) g N):=by
  intro g h eq
  exact cursorSupply_eq_of_reads (treeInitCursor_reads_private nz p rs)
    (fun x hx=>eq x ((mem_privQueries_iff p l x).mpr hx)) N
theorem cursorSupply_spec (c₀ : Cursor) (g : World) (n : Nat) :
   let u:=cursorSupply c₀ g n
   u ≤ n∧(∀ i < u,(cursorPair c₀ g i).isSome=true) ∧
     (u < n→ cursorPair c₀ g u=none):=by
 induction n with
 | zero=>simp [cursorSupply]
 | succ n ih =>
   obtain ⟨le,all,miss⟩:=ih
   rw [cursorSupply]
   dsimp only
   split
   · rename_i hit
     refine ⟨Nat.le_refl _,?_,fun h=>False.elim ((Nat.lt_irrefl _) h)⟩
     intro i hi
     rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
     · exact hit.2
     · exact all i (hit.1.symm ▸ lt)
   · rename_i stopped
     refine ⟨Nat.le_trans le (Nat.le_succ _),all,?_⟩
     intro _
     rcases Nat.eq_or_lt_of_le le with full | short
     · rw [full]
       cases e : cursorPair c₀ g n with
       | none=>rfl
       | some z=>exact False.elim (stopped ⟨full,by simp [e]⟩)
     · exact miss short
theorem cursorSupply_lt_iff (c₀ : Cursor) (g : World) (N : Nat) :
   cursorSupply c₀ g N < N ↔ ∃ i < N,cursorPair c₀ g i=none:=by
 have hs:=cursorSupply_spec c₀ g N
 constructor
 · intro hlt
   exact ⟨cursorSupply c₀ g N,hlt,hs.2.2 hlt⟩
 · rintro ⟨i,hi,hnone⟩
   apply Classical.byContradiction
   intro hge
   have heq : cursorSupply c₀ g N=N:=Nat.le_antisymm hs.1 (Nat.le_of_not_gt hge)
   have hsome:=hs.2.1 i (heq.symm ▸ hi)
   rw [hnone] at hsome
   contradiction
theorem ownerLog_cases (p : Position) :
  ownerLog p=4∨ownerLog p=5∨ownerLog p=6:=by
 unfold ownerLog shorten
 split <;> split <;> omega
end A156.Supply
end
end
section
noncomputable section
namespace A156.P2.CursorBridge
open A156.Flow A156.Trace A156.Window A156.Sampling A156.Frozen A156.P2.Hard A156.Supply
open scoped Classical
theorem eval_forL {α β : Type} (g : World) (f : α → CoreJob β) (xs : List α) :
    eval g (forL f xs)=xs.map (fun a=>eval g (f a)):=by
  induction xs with
  | nil=>rw [forL,eval_pure]; rfl
  | cons a xs ih =>
    rw [forL,eval_bind,eval_bind,eval_pure,ih]
    rfl
theorem eval_addM_append (g : World) (c : Ctx) (k i : Nat)
   (ps qs : List Pair) (m : List (Pair × Node)) :
   eval g (addM c k i (ps ++ qs) m)=eval g (addM c k i qs (eval g (addM c k i ps m))):=by
 induction ps generalizing m with
 | nil =>
   rw [List.nil_append,addM,eval_pure]
 | cons p ps ih =>
   rw [List.cons_append,addM,addM]
   split
   · exact ih m
   · rw [eval_bind,eval_bind]
     exact ih (m ++ [(p,eval g (c.ask k i 0 p.1 p.2))])
private theorem lookup_eq_none_of_not_mem_map_fst {m : List (Pair × Node)} {p : Pair}
    (hnot : p ∉ m.map Prod.fst) : m.lookup p=none:=by
  rw [List.lookup_eq_none_iff]
  intro ⟨q,v⟩ hmem
  simp only [bne_iff_ne,ne_eq]
  intro heq
  subst heq
  exact hnot (List.mem_map.mpr ⟨(p,v),hmem,rfl⟩)
private theorem nodup_of_map {α β : Type} (f : α → β) :
    ∀ {xs : List α},(xs.map f).Nodup→ xs.Nodup
  | [],_=>List.nodup_nil
  | x :: xs,h=>by
    rw [List.map_cons,List.nodup_cons] at h
    rw [List.nodup_cons]
    exact ⟨fun hx=>h.1 (List.mem_map.mpr ⟨x,hx,rfl⟩),nodup_of_map f h.2⟩
private theorem exists_snoc_of_length_pos {α : Type} :
    ∀ {xs : List α},0 < xs.length→ ∃ ys y,xs=ys ++ [y]
  | [],h=>by cases h
  | [x],_=>⟨[],x,rfl⟩
  | x :: x' :: xs, _ => by
    obtain ⟨ys, y, heq⟩ := exists_snoc_of_length_pos (xs := x' :: xs) (by simp)
    exact ⟨x :: ys,y,by simp [heq]⟩
theorem eval_addM_nodup (g : World) (c : Ctx) (k i : Nat)
   (pre acc : List (Pair × Node))
   (hcache : ∀ e ∈ pre,e.2=eval g (c.ask k i 0 e.1.1 e.1.2))
   (hnd : (pre.map Prod.fst).Nodup)
   (hdisj : ∀ p ∈ pre.map Prod.fst,p ∉ acc.map Prod.fst) :
   eval g (addM c k i (pre.map Prod.fst) acc)=acc ++ pre:=by
 induction pre generalizing acc with
 | nil =>
   rw [List.map_nil,addM,eval_pure,List.append_nil]
 | cons e rest ih =>
   rcases e with ⟨p,v⟩
   simp only [List.map_cons] at hnd hdisj ⊢
   rw [List.nodup_cons] at hnd
   have hnot : p ∉ acc.map Prod.fst:=hdisj p List.mem_cons_self
   have hlook : acc.lookup p=none:=lookup_eq_none_of_not_mem_map_fst hnot
   have hv : v=eval g (c.ask k i 0 p.1 p.2):=hcache (p,v) List.mem_cons_self
   rw [addM,hlook]
   dsimp only [Option.isSome]
   rw [if_neg (by decide),eval_bind,← hv]
   have hrec:=ih (acc ++ [(p,v)])
     (fun e' he' => hcache e' (List.mem_cons_of_mem _ he'))
     hnd.2
     (fun q hq hmem=>by
       rw [List.map_append,List.map_singleton,List.mem_append,List.mem_singleton] at hmem
       rcases hmem with hold | rfl
       · exact hdisj q (List.mem_cons_of_mem _ hq) hold
       · exact hnd.1 hq)
   simpa [List.append_assoc] using hrec
private theorem mem_take_of_getElem? {α : Type} {xs : List α} {k : Nat} {x : α}
    (h : xs[k]? = some x) {m : Nat} (hm : k < m) : x ∈ xs.take m:=by
  have hk : k < xs.length:=by
    cases hlt : decide (k < xs.length) with
    | true=>exact of_decide_eq_true hlt
    | false =>
      rw [List.getElem?_eq_none (by have:=of_decide_eq_false hlt; omega)] at h
      cases h
  rw [List.getElem?_eq_getElem hk,Option.some.injEq] at h
  subst h
  have hlt : k < (xs.take m).length:=by
    rw [List.length_take]
    exact Nat.lt_min.mpr ⟨hm,hk⟩
  have heq : (xs.take m)[k]=xs[k]:=List.getElem_take
  rw [← heq]
  exact List.getElem_mem hlt
private theorem getElem?_not_mem_take {α : Type} {xs : List α} (hnd : xs.Nodup)
    {k : Nat} {x : α} (h : xs[k]? = some x) : x ∉ xs.take k:=by
  have hk : k < xs.length:=by
    cases hlt : decide (k < xs.length) with
    | true=>exact of_decide_eq_true hlt
    | false =>
      rw [List.getElem?_eq_none (by have:=of_decide_eq_false hlt; omega)] at h
      cases h
  rw [List.getElem?_eq_getElem hk,Option.some.injEq] at h
  subst h
  intro hmem
  obtain ⟨j,hj,heq⟩:=List.getElem_of_mem hmem
  have hj_lt : j < k:=by
    rw [List.length_take] at hj
    exact (Nat.lt_min.mp hj).1
  have hj_xs : j < xs.length:=Nat.lt_trans hj_lt hk
  rw [List.getElem_take] at heq
  have hpw:=List.pairwise_iff_getElem.mp hnd j k hj_xs hk hj_lt
  exact hpw heq
private theorem disc_mem_bounds {V : Type} (r : V→ V→ Bool) (X Y : List V) :
    ∀ k p,p ∈ disc r X Y k→ p.1 ∈ X.take ((k + 1) / 2)∧p.2 ∈ Y.take (k / 2):=by
  intro k
  induction k with
  | zero =>
    intro p hp; cases hp
  | succ k ih =>
    intro p hp
    rw [disc,List.mem_append] at hp
    rcases hp with hold | hnew
    · obtain ⟨h1,h2⟩:=ih p hold
      have hsub1 : X.take ((k + 1) / 2) <+: X.take ((k + 1 + 1) / 2) :=
        List.take_prefix_take_left (l:=X) (by omega)
      have hsub2 : Y.take (k / 2) <+: Y.take ((k + 1) / 2) :=
        List.take_prefix_take_left (l:=Y) (by omega)
      exact ⟨hsub1.subset h1,hsub2.subset h2⟩
    · unfold newp at hnew
      split at hnew
      · rename_i heven
        rw [List.mem_flatMap] at hnew
        obtain ⟨x,hx,hmem⟩:=hnew
        rw [List.mem_map] at hmem
        obtain ⟨y,hy,rfl⟩:=hmem
        rw [List.mem_filter] at hy
        have hget : X[k / 2]? = some x:=by
          cases hgx : X[k / 2]? with
          | none=>simp [hgx] at hx
          | some x' =>
            simp [hgx] at hx
            subst hx
            rfl
        have h1 : x ∈ X.take ((k + 1 + 1) / 2):=mem_take_of_getElem? hget (by omega)
        have h2 : y ∈ Y.take ((k + 1) / 2):=by
          have : k / 2=(k + 1) / 2:=by omega
          rw [← this]
          exact hy.1
        exact ⟨h1,h2⟩
      · rename_i hodd
        rw [List.mem_flatMap] at hnew
        obtain ⟨y,hy,hmem⟩:=hnew
        rw [List.mem_map] at hmem
        obtain ⟨x,hx,rfl⟩:=hmem
        rw [List.mem_filter] at hx
        have hget : Y[k / 2]? = some y:=by
          cases hgy : Y[k / 2]? with
          | none=>simp [hgy] at hy
          | some y' =>
            simp [hgy] at hy
            subst hy
            rfl
        have h1 : x ∈ X.take ((k + 1 + 1) / 2):=by
          have : k / 2 + 1=(k + 1 + 1) / 2:=by omega
          rw [← this]
          exact hx.1
        have h2 : y ∈ Y.take ((k + 1) / 2):=mem_take_of_getElem? hget (by omega)
        exact ⟨h1,h2⟩
theorem disc_nodup {V : Type} (r : V→ V→ Bool) {X Y : List V}
    (hX : X.Nodup) (hY : Y.Nodup) : ∀ k,(disc r X Y k).Nodup
  | 0=>List.nodup_nil
  | k + 1=>by
    rw [disc,List.nodup_append]
    refine ⟨disc_nodup r hX hY k,?_,?_⟩
    · unfold newp
      split
      · cases hgx : X[k / 2]? with
        | none=>simp
        | some x =>
          simp only [Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil]
          exact List.pairwise_map.mpr (((hY.take).filter _).imp fun hne heq=>hne (congrArg Prod.snd heq))
      · cases hgy : Y[k / 2]? with
        | none=>simp
        | some y =>
          simp only [Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil]
          exact List.pairwise_map.mpr (((hX.take).filter _).imp fun hne heq=>hne (congrArg Prod.fst heq))
    · intro a ha b hb heq
      subst heq
      obtain ⟨ha1,ha2⟩:=disc_mem_bounds r X Y k a ha
      unfold newp at hb
      split at hb
      · rename_i heven
        rw [List.mem_flatMap] at hb
        obtain ⟨x,hx,hmem⟩:=hb
        rw [List.mem_map] at hmem
        obtain ⟨y,_,rfl⟩:=hmem
        have hget : X[k / 2]? = some x:=by
          cases hgx : X[k / 2]? with
          | none=>simp [hgx] at hx
          | some x' => simp [hgx] at hx; subst hx; rfl
        have hdiv : (k + 1) / 2=k / 2:=by omega
        rw [hdiv] at ha1
        exact getElem?_not_mem_take hX hget ha1
      · rename_i hodd
        rw [List.mem_flatMap] at hb
        obtain ⟨y,hy,hmem⟩:=hb
        rw [List.mem_map] at hmem
        obtain ⟨x,_,rfl⟩:=hmem
        have hget : Y[k / 2]? = some y:=by
          cases hgy : Y[k / 2]? with
          | none=>simp [hgy] at hy
          | some y' => simp [hgy] at hy; subst hy; rfl
        exact getElem?_not_mem_take hY hget ha2
private theorem pairs_append_left (b : Nat) (xs : List VT) (x : VT) (ys : List VT) :
  (pairs b (xs ++ [x]) ys).length =
   (pairs b xs ys).length + (ys.filter fun y=>agree b x.val y.val).length:=by
 simp [pairs,List.flatMap_append]
private theorem pairs_append_right (b : Nat) (xs ys : List VT) (y : VT) :
  (pairs b xs (ys ++ [y])).length =
   (pairs b xs ys).length + (xs.filter fun x=>agree b x.val y.val).length:=by
 induction xs with
 | nil=>simp [pairs]
 | cons x xs ih =>
  have h1 : (pairs b (x :: xs) (ys ++ [y])).length =
    ((ys ++ [y]).filter fun y' => agree b x.val y'.val).length + (pairs b xs (ys ++ [y])).length := by
   simp [pairs]
   omega
  have h2 : (pairs b (x :: xs) ys).length =
    (ys.filter fun y' => agree b x.val y'.val).length + (pairs b xs ys).length := by
   simp [pairs]
  rw [h1,h2,ih,List.filter_append,List.length_append,List.filter_cons,List.filter_nil,List.filter_cons]
  cases ha : agree b x.val y.val <;> simp <;> omega
private theorem filter_map_length {α β : Type} (f : α → β) (p : β → Bool) (xs : List α) :
    ((xs.map f).filter p).length=(xs.filter (fun a=>p (f a))).length:=by
  rw [List.filter_map,List.length_map]
  rfl
theorem disc_length_eq_pairs_length (b : Nat) (xs ys : List VT)
   (hbal : xs.length=ys.length∨xs.length=ys.length + 1) :
   (disc (agree b) (xs.map VT.val) (ys.map VT.val) (xs.length + ys.length)).length =
     (pairs b xs ys).length:=by
 suffices h : ∀ n (xs ys : List VT),xs.length + ys.length=n→
     (xs.length=ys.length∨xs.length=ys.length + 1)→
     (disc (agree b) (xs.map VT.val) (ys.map VT.val) (xs.length + ys.length)).length =
       (pairs b xs ys).length from h (xs.length + ys.length) xs ys rfl hbal
 intro n
 induction n with
 | zero =>
   intro xs ys hsum _
   have hx : xs=[]:=List.eq_nil_of_length_eq_zero (by omega)
   have hy : ys=[]:=List.eq_nil_of_length_eq_zero (by omega)
   subst hx; subst hy
   rfl
 | succ n ih =>
   intro xs ys hsum hb
   rcases hb with heq | hsucc
   · have hy_pos : 0 < ys.length := by omega
     obtain ⟨ys',y,rfl⟩:=exists_snoc_of_length_pos hy_pos
     have hbal' : xs.length = ys'.length + 1 := by simp at heq; exact heq
     have hstep:=disc_step_right (agree b) (xs.map VT.val) (ys'.map VT.val) y.val
       (by simp [hbal'])
     have hlen_map : (xs.map VT.val).length + (ys'.map VT.val ++ [y.val]).length =
         xs.length + (ys' ++ [y]).length := by simp
     rw [List.map_append,List.map_singleton,← hlen_map,hstep,List.length_append,
       List.length_map,List.length_map,List.length_map,filter_map_length,
       ih xs ys' (by simp at hsum; omega) (.inr hbal'), pairs_append_right]
   · have hx_pos : 0 < xs.length := by omega
     obtain ⟨xs',x,rfl⟩:=exists_snoc_of_length_pos hx_pos
     have hbal' : xs'.length = ys.length := by simp at hsucc; exact hsucc
     have hstep:=disc_step_left (agree b) (xs'.map VT.val) (ys.map VT.val) x.val
       (by simp [hbal'])
     have hlen_map : (xs'.map VT.val ++ [x.val]).length + (ys.map VT.val).length =
         (xs' ++ [x]).length + ys.length := by simp
     rw [List.map_append,List.map_singleton,← hlen_map,hstep,List.length_append,
       List.length_map,List.length_map,List.length_map,filter_map_length,
       ih xs' ys (by simp at hsum; omega) (.inl hbal'), pairs_append_left]
private theorem filter_length_add_not {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).length + (xs.filter fun a => !p a).length=xs.length:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases hp : p x <;> simp <;> omega
private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {xs ys : List α},xs.Nodup→ (∀ a ∈ xs,a ∈ ys)→ xs.length ≤ ys.length
  | [],_,_,_=>Nat.zero_le _
  | x :: xs,ys,hnd,hsub=>by
    rw [List.nodup_cons] at hnd
    have hx : x ∈ ys:=hsub x List.mem_cons_self
    have hrec : xs.length ≤ (ys.erase x).length :=
      nodup_length_le_of_subset hnd.2 fun a ha =>
        (List.mem_erase_of_ne (fun h=>hnd.1 (by subst h; exact ha))).mpr (hsub a (List.mem_cons_of_mem _ ha))
    have her : (ys.erase x).length + 1=ys.length:=by
      rw [List.length_erase_of_mem hx]
      have hpos : 0 < ys.length:=List.length_pos_of_mem hx
      omega
    simp only [List.length_cons]
    omega
theorem pairs_filter_old_le (b : Nat) (L R : List VT) (a : Half)
   (hL : L.Pairwise OfferFresh.valNe) (hR : R.Pairwise OfferFresh.valNe) :
   ((pairs b L R).filter (fun p => !newPair a p)).length ≤ (pairs b a.xs a.ys).length:=by
 have hpne : (pairs b L R).Pairwise OfferFresh.pairNe:=OfferFresh.pairs_ne b hL hR
 have hnd_all : ((pairs b L R).map nodes).Nodup :=
   List.pairwise_map.mpr hpne
 have hnd_old : (((pairs b L R).filter (fun p => !newPair a p)).map nodes).Nodup:=by
   have hpw : ((pairs b L R).filter (fun p => !newPair a p)).Pairwise OfferFresh.pairNe :=
     hpne.filter _
   exact List.pairwise_map.mpr hpw
 have hsub : ∀ q ∈ ((pairs b L R).filter (fun p => !newPair a p)).map nodes,
     q ∈ (pairs b a.xs a.ys).map nodes:=by
   intro q hq
   rw [List.mem_map] at hq
   obtain ⟨p,hp,rfl⟩:=hq
   rw [List.mem_filter] at hp
   obtain ⟨hp_in,hold⟩:=hp
   have hagree : agree b p.1.val p.2.val=true:=by
     unfold pairs at hp_in
     rw [List.mem_flatMap] at hp_in
     obtain ⟨x,_,hmem⟩:=hp_in
     rw [List.mem_map] at hmem
     obtain ⟨y,hy,heq⟩:=hmem
     rw [List.mem_filter] at hy
     cases heq
     exact hy.2
   simp only [newPair,Bool.not_not,Bool.and_eq_true,decide_eq_true_eq] at hold
   obtain ⟨hx_mem,hy_mem⟩:=hold
   rw [List.mem_map] at hx_mem hy_mem
   obtain ⟨x,hx,hxv⟩:=hx_mem
   obtain ⟨y,hy,hyv⟩:=hy_mem
   refine List.mem_map.mpr ⟨(x,y),?_,?_⟩
   · unfold pairs
     refine List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,List.mem_filter.mpr ⟨hy,?_⟩,rfl⟩⟩
     rw [hxv,hyv]
     exact hagree
   · simp [nodes,hxv,hyv]
 have hle:=nodup_length_le_of_subset hnd_old hsub
 simpa only [List.length_map] using hle
def evalNodes (g : World) (c : Ctx) : Tr→ Nat→ Nat→ List Node
 | .tip r,k,i =>
   (List.range r).map fun n=>eval g (c.ask k i n (c.lv k i).1 (c.lv k i).2)
 | .join b n l r,k,i =>
   (dl b n (evalNodes g c l (k - 1) (2 * i)) (evalNodes g c r (k - 1) (2 * i + 1))).map
    fun p=>eval g (c.ask k i 0 p.1 p.2)
theorem evalNodes_eq_batchM_init (g : World) (c : Ctx) :
  ∀ t k i,evalNodes g c t k i=(eval g (batchM c t k i (St.init t))).1
 | .tip r,k,i=>by
  rw [evalNodes,St.init,batchM,eval_bind,eval_pure,List.length_nil,List.drop_zero,
   List.nil_append,eval_forL]
 | .join b n tl tr,k,i=>by
  rw [evalNodes,St.init,batchM,eval_bind,eval_bind,eval_bind,eval_pure]
  dsimp only
  rw [evalNodes_eq_batchM_init g c tl (k - 1) (2 * i),
   evalNodes_eq_batchM_init g c tr (k - 1) (2 * i + 1)]
  let L:=eval g (batchM c tl (k - 1) (2 * i) (St.init tl))
  let R:=eval g (batchM c tr (k - 1) (2 * i + 1) (St.init tr))
  let F:=dl b n L.1 R.1
  let C:=(pairs b L.2 R.2).take n
  refine List.map_congr_left fun p hp => ?_
  have hpres : OfferFresh.present (eval g (addM c k i (F ++ C.map fun p=>(p.1.val,p.2.val)) [])) p :=
   OfferFresh.added g c k i p _ [] (.inl (List.mem_append_left _ hp))
  obtain ⟨v,hv⟩:=hpres
  have hcache:=addM_cache_eval g c k i (F ++ C.map fun p=>(p.1.val,p.2.val)) []
   (fun _ he=>by cases he)
  have hget:=lookup_getD_eq_of_cache_eval
   (f:=fun q=>eval g (c.ask k i 0 q.1 q.2)) hcache hv
  rw [hget]
  exact (hcache (p,v) hv).symm
def StInvFull (g : World) (c : Ctx) : Tr→ Nat→ Nat→ St→ Prop
 | .tip r,k,i,.tip seen =>
   seen.length ≤ r ∧
   seen=(List.range seen.length).map fun m=>eval g (c.ask k i m (c.lv k i).1 (c.lv k i).2)
 | .join b n tl tr,k,i,.join seen l r xs ys q =>
   StInvFull g c tl (k - 1) (2 * i) l ∧
   StInvFull g c tr (k - 1) (2 * i + 1) r ∧
   seen.length ≤ n ∧
   (∀ e ∈ seen,e.2=eval g (c.ask k i 0 e.1.1 e.1.2)) ∧
   HalfDisc b (seen.map Prod.fst) ⟨l,r,xs,ys,q⟩
 | _,_,_,_=>False
theorem stInvFull_init (g : World) (c : Ctx) : ∀ t k i,StInvFull g c t k i (St.init t)
 | .tip _,_,_=>⟨Nat.zero_le _,rfl⟩
 | .join _ _ tl tr,k,i =>
     ⟨stInvFull_init g c tl (k - 1) (2 * i),stInvFull_init g c tr (k - 1) (2 * i + 1),
      Nat.zero_le _,(fun _ he=>by cases he),
      fun _ _=>⟨by cases tl <;> rfl,by cases tr <;> rfl,.inl rfl,rfl⟩⟩
theorem stClean_init : ∀ t : Tr,(St.init t).clean=true
 | .tip _=>rfl
 | .join _ _ tl tr=>by
  simp only [St.init,St.clean,List.map_nil,List.nodup_nil,decide_true,
   stClean_init tl,stClean_init tr,Bool.and_self]
theorem prior_nodup_of_clean : ∀ {s : St},s.clean=true→ (prior s).Nodup
  | .tip seen,hc=>of_decide_eq_true hc
  | .join seen _ _ _ _ _,hc=>by
    simp only [St.clean,Bool.and_eq_true] at hc
    exact of_decide_eq_true hc.1.1
private theorem range_take_append_drop {k r : Nat} (h : k ≤ r) :
    List.range k ++ (List.range r).drop k=List.range r:=by
  have ht : (List.range r).take k=List.range k:=by
    apply List.ext_getElem
    · simp [Nat.min_eq_left h]
    · intro i hi1 hi2
      simp
  rw [← ht,List.take_append_drop]
theorem batchM_prefix_and_eq_init (g : World) (c : Ctx) :
   ∀ t k i s,StInvFull g c t k i s→ s.clean=true→
     prior s <+: (eval g (batchM c t k i (St.init t))).1 ∧
     eval g (batchM c t k i s)=eval g (batchM c t k i (St.init t))
 | .tip r,k,i,.tip seen,⟨hlen,hpre⟩,_=>by
   have hmap_forL : ∀ xs : List Nat,
       eval g (forL (fun n=>do let v ← c.ask k i n (c.lv k i).1 (c.lv k i).2; pure v) xs) =
       xs.map (fun n=>eval g (c.ask k i n (c.lv k i).1 (c.lv k i).2)):=by
     intro xs
     rw [eval_forL]
   have hvs : seen ++ eval g (forL (fun n => do let v ← c.ask k i n (c.lv k i).1 (c.lv k i).2; pure v)
       ((List.range r).drop seen.length)) =
       (List.range r).map (fun n=>eval g (c.ask k i n (c.lv k i).1 (c.lv k i).2)):=by
     rw [hmap_forL]
     calc seen ++ ((List.range r).drop seen.length).map (fun n => eval g (c.ask k i n (c.lv k i).1 (c.lv k i).2))
         = (List.range seen.length).map (fun m=>eval g (c.ask k i m (c.lv k i).1 (c.lv k i).2)) ++
           ((List.range r).drop seen.length).map (fun n=>eval g (c.ask k i n (c.lv k i).1 (c.lv k i).2)):=by
             exact congrArg (· ++ _) hpre
       _=(List.range seen.length ++ (List.range r).drop seen.length).map
             (fun m=>eval g (c.ask k i m (c.lv k i).1 (c.lv k i).2)):=by rw [← List.map_append]
       _=(List.range r).map (fun m=>eval g (c.ask k i m (c.lv k i).1 (c.lv k i).2)):=by
             rw [range_take_append_drop hlen]
   have hinit : eval g (batchM c (.tip r) k i (St.init (.tip r))) =
       ((List.range r).map (fun n=>eval g (c.ask k i n (c.lv k i).1 (c.lv k i).2)),
        lone ((List.range r).map (fun n=>eval g (c.ask k i n (c.lv k i).1 (c.lv k i).2)))
          ((List.range r).map fun n =>
            .low (((List.range r).map (fun m=>eval g (c.ask k i m (c.lv k i).1 (c.lv k i).2))).getD n 0) n)):=by
     rw [St.init,batchM,eval_bind,eval_pure,List.length_nil,List.drop_zero,
       List.nil_append,hmap_forL]
   have heq : eval g (batchM c (.tip r) k i (.tip seen)) =
       eval g (batchM c (.tip r) k i (St.init (.tip r))):=by
     rw [batchM,eval_bind,eval_pure,hinit,hvs]
   refine ⟨?_,heq⟩
   rw [hinit]
   dsimp only [prior]
   rw [hpre,← range_take_append_drop hlen,List.map_append]
   exact List.prefix_append _ _
 | .join b n tl tr,k,i,.join seen l r xs ys q,⟨hL,hR,hlen,hcache,hdisc⟩,hclean=>by
   simp only [St.clean,Bool.and_eq_true] at hclean
   obtain ⟨hpreL,heqL⟩:=batchM_prefix_and_eq_init g c tl (k - 1) (2 * i) l hL hclean.1.2
   obtain ⟨hpreR,heqR⟩:=batchM_prefix_and_eq_init g c tr (k - 1) (2 * i + 1) r hR hclean.2
   obtain ⟨hx,hy,hbal,hdeq⟩:=hdisc hclean.1.2 hclean.2
   let L₀ := eval g (batchM c tl (k - 1) (2 * i) (St.init tl))
   let R₀ := eval g (batchM c tr (k - 1) (2 * i + 1) (St.init tr))
   let F₀ := dl b n L₀.1 R₀.1
   let C₀ := (pairs b L₀.2 R₀.2).take n
   have hXpre : xs.map VT.val <+: L₀.1:=by rw [hx]; exact hpreL
   have hYpre : ys.map VT.val <+: R₀.1:=by rw [hy]; exact hpreR
   have hbal_map : (xs.map VT.val).length=(ys.map VT.val).length ∨
       (xs.map VT.val).length=(ys.map VT.val).length + 1:=by
     simp only [List.length_map]; exact hbal
   have hdisc_pre : disc (agree b) (xs.map VT.val) (ys.map VT.val) (xs.length + ys.length) <+:
       disc (agree b) L₀.1 R₀.1 (L₀.1.length + R₀.1.length):=by
     have:=disc_prefix_of_prefixes (agree b) hXpre hYpre hbal_map
     simpa only [List.length_map] using this
   have hseen_pre_F : seen.map Prod.fst <+: F₀ := by
     have h1 : seen.map Prod.fst <+: seen.map Prod.fst ++ q.map nodes:=List.prefix_append _ _
     rw [hdeq] at h1
     exact prefix_take_of_prefix_len (h1.trans hdisc_pre) (by simp [hlen])
   rcases hseen_pre_F with ⟨Frest,hF_eq⟩
   have hnd_fst : (seen.map Prod.fst).Nodup:=by
     have hnd_snd : (seen.map Prod.snd).Nodup:=of_decide_eq_true hclean.1.1
     have hmap_eq : seen.map Prod.snd =
         (seen.map Prod.fst).map (fun p=>eval g (c.ask k i 0 p.1 p.2)):=by
       rw [List.map_map]
       exact List.map_congr_left fun e he=>hcache e he
     rw [hmap_eq] at hnd_snd
     exact nodup_of_map _ hnd_snd
   have hadd_init : eval g (addM c k i (seen.map Prod.fst) [])=seen:=by
     have:=eval_addM_nodup g c k i seen [] hcache hnd_fst (fun _ _ hmem=>by cases hmem)
     simpa using this
   have hm_eq : eval g (addM c k i (F₀ ++ C₀.map fun p=>(p.1.val,p.2.val)) seen) =
       eval g (addM c k i (F₀ ++ C₀.map fun p=>(p.1.val,p.2.val)) []):=by
     rw [← hF_eq,List.append_assoc]
     rw [addM_skip_prefix c k i (seen.map Prod.fst) _ seen
       (fun p hp=>lookup_isSome_of_mem_map_fst hp)]
     symm
     rw [eval_addM_append,hadd_init]
   have heq : eval g (batchM c (.join b n tl tr) k i (.join seen l r xs ys q)) =
       eval g (batchM c (.join b n tl tr) k i (St.init (.join b n tl tr))):=by
     rw [batchM,St.init,batchM]
     simp only [eval_bind,eval_pure,heqL,heqR]
     change (F₀.map _,lone _ _)=(F₀.map _,lone _ _)
     rw [hm_eq]
   refine ⟨?_,heq⟩
   rw [← evalNodes_eq_batchM_init,evalNodes]
   rw [evalNodes_eq_batchM_init g c tl (k - 1) (2 * i),
     evalNodes_eq_batchM_init g c tr (k - 1) (2 * i + 1)]
   change seen.map Prod.snd <+: F₀.map (fun p=>eval g (c.ask k i 0 p.1 p.2))
   rw [← hF_eq,List.map_append]
   have hmap_eq : (seen.map Prod.fst).map (fun p=>eval g (c.ask k i 0 p.1 p.2)) =
       seen.map Prod.snd:=by
     rw [List.map_map]
     exact (List.map_congr_left fun e he=>hcache e he).symm
   rw [hmap_eq]
   exact List.prefix_append _ _
 | .tip _,_,_,.join ..,hinv,_=>False.elim hinv
 | .join ..,_,_,.tip _,hinv,_=>False.elim hinv
theorem batchM_eval_eq_init (g : World) (c : Ctx) {t : Tr} {k i : Nat} {s : St}
    (hinv : StInvFull g c t k i s) (hclean : s.clean=true) :
    eval g (batchM c t k i s)=eval g (batchM c t k i (St.init t)) :=
  (batchM_prefix_and_eq_init g c t k i s hinv hclean).2
theorem fillM_batch_step (g : World) (c : Ctx) (b : Nat) (tl tr : Tr) (kl il kr ir : Nat)
   (hLstep : ∀ s,StInvFull g c tl kl il s→ s.clean=true→
     eval g (batchM c tl kl il (eval g (nextM c tl kl il s)).2) =
       eval g (batchM c tl kl il (St.init tl)) ∧
     (∀ x,(eval g (nextM c tl kl il s)).1=some x→
       StInvFull g c tl kl il (eval g (nextM c tl kl il s)).2 ∧
       (eval g (nextM c tl kl il s)).2.clean=true))
   (hRstep : ∀ s,StInvFull g c tr kr ir s→ s.clean=true→
     eval g (batchM c tr kr ir (eval g (nextM c tr kr ir s)).2) =
       eval g (batchM c tr kr ir (St.init tr)) ∧
     (∀ y,(eval g (nextM c tr kr ir s)).1=some y→
       StInvFull g c tr kr ir (eval g (nextM c tr kr ir s)).2 ∧
       (eval g (nextM c tr kr ir s)).2.clean=true))
   (fuel : Nat) (hf : Half) (pre : List Pair)
   (hL : StInvFull g c tl kl il hf.l) (hR : StInvFull g c tr kr ir hf.r)
   (hLc : hf.l.clean=true) (hRc : hf.r.clean=true)
   (hdisc : HalfDisc b pre hf) :
   let res:=eval g (fillM b (nextM c tl kl il) (nextM c tr kr ir) fuel hf)
   eval g (batchM c tl kl il res.2.l)=eval g (batchM c tl kl il (St.init tl)) ∧
   eval g (batchM c tr kr ir res.2.r)=eval g (batchM c tr kr ir (St.init tr)) ∧
   (res.1=true→
     StInvFull g c tl kl il res.2.l∧StInvFull g c tr kr ir res.2.r ∧
     res.2.l.clean=true∧res.2.r.clean=true∧HalfDisc b pre res.2):=by
 induction fuel generalizing hf with
 | zero =>
   rw [fillM,eval_pure]
   exact ⟨batchM_eval_eq_init g c hL hLc,batchM_eval_eq_init g c hR hRc,
     fun _=>⟨hL,hR,hLc,hRc,hdisc⟩⟩
 | succ fuel ih =>
   rw [fillM]
   split
   · rw [eval_pure]
     exact ⟨batchM_eval_eq_init g c hL hLc,batchM_eval_eq_init g c hR hRc,
       fun _=>⟨hL,hR,hLc,hRc,hdisc⟩⟩
   · rename_i hqne
     have hqnil : hf.q=[]:=by
       cases hq : hf.q with
       | nil=>rfl
       | cons _ _=>simp [hq] at hqne
     split
     · rename_i hlen
       rw [eval_bind]
       obtain ⟨hLb,hLs⟩:=hLstep hf.l hL hLc
       have hcsL:=nextM_clean_step g c tl kl il hf.l
       cases hnl : eval g (nextM c tl kl il hf.l) with
       | mk ov l' =>
         rw [hnl] at hLb hLs hcsL
         dsimp only at hLb hLs hcsL ⊢
         cases ov with
         | none =>
           rw [eval_pure]
           exact ⟨hLb,batchM_eval_eq_init g c hR hRc,fun h=>by cases h⟩
         | some x =>
           obtain ⟨hL',hLc'⟩:=hLs x rfl
           let q1:=(hf.ys.filter (fun y=>agree b x.val y.val)).map (fun y=>(x,y))
           let hf1 : Half:={ hf with l:=l',xs:=hf.xs ++ [x],q:=q1 }
           have hdisc1 : HalfDisc b pre hf1:=by
             intro _ _
             obtain ⟨_,_,hpri⟩:=hcsL hLc'
             obtain ⟨hx,hy,_,hd⟩:=hdisc hLc hRc
             have hx1 : (hf.xs ++ [x]).map VT.val = prior l' := by
               rw [List.map_append,List.map_singleton,hx,hpri x rfl]
             have hlen1 : (hf.xs ++ [x]).length=hf.ys.length + 1:=by
               simp only [List.length_append,List.length_singleton,hlen]
             refine ⟨hx1,hy,.inr hlen1,?_⟩
             rw [hqnil,List.map_nil,List.append_nil] at hd
             have hstep:=disc_step_left (agree b) (hf.xs.map VT.val) (hf.ys.map VT.val) x.val
               (by simp [hlen])
             have hlen_map : (hf.xs.map VT.val ++ [x.val]).length + (hf.ys.map VT.val).length =
                 (hf.xs ++ [x]).length + hf.ys.length:=by simp
             have hmap_q1 : q1.map nodes =
                 ((hf.ys.map VT.val).filter fun yv=>agree b x.val yv).map fun yv=>(x.val,yv):=by
               dsimp only [q1]
               induction hf.ys with
               | nil=>rfl
               | cons y ys ihy =>
                 simp only [List.filter_cons,List.map_cons]
                 cases ha : agree b x.val y.val <;> simp [nodes,ihy]
             dsimp only [hf1]
             rw [List.map_append,List.map_singleton,← hlen_map,hstep]
             simp only [List.length_map,← hd,hmap_q1]
           exact ih hf1 hL' hR hLc' hRc hdisc1
     · rename_i hne
       rw [eval_bind]
       obtain ⟨hRb,hRs⟩:=hRstep hf.r hR hRc
       have hcsR:=nextM_clean_step g c tr kr ir hf.r
       cases hnr : eval g (nextM c tr kr ir hf.r) with
       | mk ov r' =>
         rw [hnr] at hRb hRs hcsR
         dsimp only at hRb hRs hcsR ⊢
         cases ov with
         | none =>
           rw [eval_pure]
           exact ⟨batchM_eval_eq_init g c hL hLc,hRb,fun h=>by cases h⟩
         | some y =>
           obtain ⟨hR',hRc'⟩:=hRs y rfl
           let q1:=(hf.xs.filter (fun x=>agree b x.val y.val)).map (fun x=>(x,y))
           let hf1 : Half:={ hf with r:=r',ys:=hf.ys ++ [y],q:=q1 }
           have hdisc1 : HalfDisc b pre hf1:=by
             intro _ _
             obtain ⟨_,_,hpri⟩:=hcsR hRc'
             obtain ⟨hx,hy,hbl,hd⟩:=hdisc hLc hRc
             have hxy : hf.xs.length=hf.ys.length + 1:=by omega
             have hy1 : (hf.ys ++ [y]).map VT.val = prior r' := by
               rw [List.map_append,List.map_singleton,hy,hpri y rfl]
             have hlen1 : hf.xs.length=(hf.ys ++ [y]).length:=by
               simp only [List.length_append,List.length_singleton,hxy]
             refine ⟨hx,hy1,.inl hlen1,?_⟩
             rw [hqnil,List.map_nil,List.append_nil] at hd
             have hstep:=disc_step_right (agree b) (hf.xs.map VT.val) (hf.ys.map VT.val) y.val
               (by simp [hxy])
             have hlen_map : (hf.xs.map VT.val).length + (hf.ys.map VT.val ++ [y.val]).length =
                 hf.xs.length + (hf.ys ++ [y]).length:=by simp
             have hmap_q1 : q1.map nodes =
                 ((hf.xs.map VT.val).filter fun xv=>agree b xv y.val).map fun xv=>(xv,y.val):=by
               dsimp only [q1]
               induction hf.xs with
               | nil=>rfl
               | cons x xs ihx =>
                 simp only [List.filter_cons,List.map_cons]
                 cases ha : agree b x.val y.val <;> simp [nodes,ihx]
             dsimp only [hf1]
             rw [List.map_append,List.map_singleton,← hlen_map,hstep]
             simp only [List.length_map,← hd,hmap_q1]
           exact ih hf1 hL hR' hLc hRc' hdisc1
theorem nextM_batch_step (g : World) (c : Ctx) :
   ∀ t k i s,StInvFull g c t k i s→ s.clean=true→
     eval g (batchM c t k i (eval g (nextM c t k i s)).2) =
       eval g (batchM c t k i (St.init t)) ∧
     (∀ x,(eval g (nextM c t k i s)).1=some x→
       StInvFull g c t k i (eval g (nextM c t k i s)).2 ∧
       (eval g (nextM c t k i s)).2.clean=true)
 | .tip r,k,i,.tip seen,⟨hlen,hpre⟩,hclean=>by
   rw [nextM]
   by_cases hlt : seen.length < r
   · rw [if_pos hlt,eval_bind,eval_pure]
     dsimp only
     let v:=eval g (c.ask k i seen.length (c.lv k i).1 (c.lv k i).2)
     have hlen' : (seen ++ [v]).length ≤ r := by simp; omega
     have hpre' : seen ++ [v] =
         (List.range (seen ++ [v]).length).map fun m=>eval g (c.ask k i m (c.lv k i).1 (c.lv k i).2):=by
       simp only [List.length_append,List.length_singleton,List.range_succ,List.map_append,
         List.map_singleton]
       rw [← hpre]
     have hbatch : eval g (batchM c (.tip r) k i (.tip (seen ++ [v]))) =
         eval g (batchM c (.tip r) k i (St.init (.tip r))):=by
       have hmap_forL : ∀ xs : List Nat,
           eval g (forL (fun n=>do let w ← c.ask k i n (c.lv k i).1 (c.lv k i).2; pure w) xs) =
           xs.map (fun n=>eval g (c.ask k i n (c.lv k i).1 (c.lv k i).2)):=by
         intro xs; rw [eval_forL]
       have hvs : (seen ++ [v]) ++ eval g (forL (fun n => do let w ← c.ask k i n (c.lv k i).1 (c.lv k i).2; pure w)
           ((List.range r).drop (seen ++ [v]).length)) =
           (List.range r).map (fun n=>eval g (c.ask k i n (c.lv k i).1 (c.lv k i).2)):=by
         rw [hmap_forL]
         calc (seen ++ [v]) ++ ((List.range r).drop (seen ++ [v]).length).map
               (fun n=>eval g (c.ask k i n (c.lv k i).1 (c.lv k i).2))
             = (List.range (seen ++ [v]).length).map (fun m=>eval g (c.ask k i m (c.lv k i).1 (c.lv k i).2)) ++
               ((List.range r).drop (seen ++ [v]).length).map (fun n=>eval g (c.ask k i n (c.lv k i).1 (c.lv k i).2)):=by
                 exact congrArg (· ++ _) hpre'
           _=(List.range (seen ++ [v]).length ++ (List.range r).drop (seen ++ [v]).length).map
                 (fun m=>eval g (c.ask k i m (c.lv k i).1 (c.lv k i).2)):=by rw [← List.map_append]
           _=(List.range r).map (fun m=>eval g (c.ask k i m (c.lv k i).1 (c.lv k i).2)):=by
                 rw [range_take_append_drop hlen']
       rw [batchM,St.init,batchM,eval_bind,eval_pure,eval_bind,eval_pure,
         List.length_nil,List.drop_zero,List.nil_append]
       have hvs' : seen ++ [v] ++ eval g (forL (fun n => c.ask k i n (c.lv k i).1 (c.lv k i).2)
           ((List.range r).drop (seen ++ [v]).length)) =
           eval g (forL (fun n=>c.ask k i n (c.lv k i).1 (c.lv k i).2) (List.range r)):=by
         rw [hvs,hmap_forL]
       simp only [hvs']
     refine ⟨hbatch,fun x hx => ?_⟩
     by_cases hcont : seen.contains v=true
     · rw [if_pos hcont] at hx; cases hx
     · have hnot : v ∉ seen:=fun hm=>hcont (List.elem_eq_true_of_mem hm)
       have hnd : (seen ++ [v]).Nodup:=by
         rw [List.nodup_append]
         refine ⟨of_decide_eq_true hclean,by simp,fun a ha b hb heq => ?_⟩
         rw [List.mem_singleton] at hb
         subst hb; subst heq
         exact hnot ha
       exact ⟨⟨hlen',hpre'⟩,decide_eq_true hnd⟩
   · rw [if_neg hlt,eval_pure]
     exact ⟨batchM_eval_eq_init g c (t := .tip r) ⟨hlen,hpre⟩ hclean,fun _ hx=>by cases hx⟩
 | .join b n tl tr,k,i,.join seen l r xs ys q,⟨hL,hR,hlen,hcache,hdisc⟩,hclean=>by
   simp only [St.clean,Bool.and_eq_true] at hclean
   rw [nextM]
   by_cases hlt : seen.length < n
   · rw [if_pos hlt,eval_bind]
     have hfm:=fillM_batch_step g c b tl tr (k - 1) (2 * i) (k - 1) (2 * i + 1)
       (nextM_batch_step g c tl (k - 1) (2 * i))
       (nextM_batch_step g c tr (k - 1) (2 * i + 1))
       (tl.cap + tr.cap) ⟨l,r,xs,ys,q⟩ (seen.map Prod.fst) hL hR hclean.1.2 hclean.2 hdisc
     cases hres : eval g (fillM b (nextM c tl (k - 1) (2 * i)) (nextM c tr (k - 1) (2 * i + 1))
         (tl.cap + tr.cap) ⟨l,r,xs,ys,q⟩) with
     | mk ok hf =>
       rw [hres] at hfm
       dsimp only at hfm ⊢
       obtain ⟨hLb,hRb,hok⟩:=hfm
       let L₀ := eval g (batchM c tl (k - 1) (2 * i) (St.init tl))
       let R₀ := eval g (batchM c tr (k - 1) (2 * i + 1) (St.init tr))
       let F₀ := dl b n L₀.1 R₀.1
       let C₀ := (pairs b L₀.2 R₀.2).take n
       have hseen_batch : eval g (addM c k i (F₀ ++ C₀.map fun p=>(p.1.val,p.2.val)) seen) =
           eval g (addM c k i (F₀ ++ C₀.map fun p=>(p.1.val,p.2.val)) []):=by
         obtain ⟨hpreL,_⟩:=batchM_prefix_and_eq_init g c tl (k - 1) (2 * i) l hL hclean.1.2
         obtain ⟨hpreR,_⟩:=batchM_prefix_and_eq_init g c tr (k - 1) (2 * i + 1) r hR hclean.2
         obtain ⟨hx,hy,hbal,hdeq⟩:=hdisc hclean.1.2 hclean.2
         have hXpre : xs.map VT.val <+: L₀.1:=by rw [hx]; exact hpreL
         have hYpre : ys.map VT.val <+: R₀.1:=by rw [hy]; exact hpreR
         have hbal_map : (xs.map VT.val).length=(ys.map VT.val).length ∨
             (xs.map VT.val).length=(ys.map VT.val).length + 1:=by
           simp only [List.length_map]; exact hbal
         have hdisc_pre : disc (agree b) (xs.map VT.val) (ys.map VT.val) (xs.length + ys.length) <+:
             disc (agree b) L₀.1 R₀.1 (L₀.1.length + R₀.1.length):=by
           simpa only [List.length_map] using disc_prefix_of_prefixes (agree b) hXpre hYpre hbal_map
         have hseen_pre_F : seen.map Prod.fst <+: F₀ := by
           have h1 : seen.map Prod.fst <+: seen.map Prod.fst ++ q.map nodes:=List.prefix_append _ _
           rw [hdeq] at h1
           exact prefix_take_of_prefix_len (h1.trans hdisc_pre) (by simp [hlen])
         rcases hseen_pre_F with ⟨Frest,hF_eq⟩
         have hnd_fst : (seen.map Prod.fst).Nodup:=by
           have hnd_snd : (seen.map Prod.snd).Nodup:=of_decide_eq_true hclean.1.1
           have hmap_eq : seen.map Prod.snd =
               (seen.map Prod.fst).map (fun p=>eval g (c.ask k i 0 p.1 p.2)):=by
             rw [List.map_map]; exact List.map_congr_left fun e he=>hcache e he
           rw [hmap_eq] at hnd_snd
           exact nodup_of_map _ hnd_snd
         have hadd_init : eval g (addM c k i (seen.map Prod.fst) [])=seen:=by
           simpa using eval_addM_nodup g c k i seen [] hcache hnd_fst (fun _ _ hmem=>by cases hmem)
         rw [← hF_eq,List.append_assoc,
           addM_skip_prefix c k i (seen.map Prod.fst) _ seen
             (fun p hp=>lookup_isSome_of_mem_map_fst hp)]
         symm
         rw [eval_addM_append,hadd_init]
       cases ok with
       | false =>
         rw [eval_pure]
         refine ⟨?_,fun _ hx=>by cases hx⟩
         rw [batchM,St.init,batchM]
         simp only [eval_bind,eval_pure,hLb,hRb]
         change (F₀.map _,lone _ _)=(F₀.map _,lone _ _)
         rw [hseen_batch]
       | true =>
         obtain ⟨hL',hR',hLc',hRc',hdisc'⟩:=hok rfl
         cases hq : hf.q with
         | nil =>
           rw [eval_pure]
           refine ⟨?_,fun _ hx=>by cases hx⟩
           rw [batchM,St.init,batchM]
           simp only [eval_bind,eval_pure,hLb,hRb]
           change (F₀.map _,lone _ _)=(F₀.map _,lone _ _)
           rw [hseen_batch]
         | cons p q' =>
           rw [eval_bind,eval_pure]
           dsimp only
           let v:=eval g (c.ask k i 0 p.1.val p.2.val)
           let seen' := seen ++ [((p.1.val, p.2.val), v)]
           have hcache' : ∀ e ∈ seen', e.2 = eval g (c.ask k i 0 e.1.1 e.1.2) := by
             intro e he
             rcases List.mem_append.mp he with hold | hnew
             · exact hcache e hold
             · rcases List.mem_singleton.mp hnew with rfl; rfl
           obtain ⟨hpreL', _⟩ := batchM_prefix_and_eq_init g c tl (k - 1) (2 * i) hf.l hL' hLc'
           obtain ⟨hpreR', _⟩ := batchM_prefix_and_eq_init g c tr (k - 1) (2 * i + 1) hf.r hR' hRc'
           obtain ⟨hx', hy', hbal', hdeq'⟩ := hdisc' hLc' hRc'
           have hXpre' : hf.xs.map VT.val <+: L₀.1 := by rw [hx']; exact hpreL'
           have hYpre' : hf.ys.map VT.val <+: R₀.1 := by rw [hy']; exact hpreR'
           have hbal_map' : (hf.xs.map VT.val).length = (hf.ys.map VT.val).length ∨
               (hf.xs.map VT.val).length=(hf.ys.map VT.val).length + 1:=by
             simp only [List.length_map]; exact hbal'
           have hdisc_pre' : disc (agree b) (hf.xs.map VT.val) (hf.ys.map VT.val) (hf.xs.length + hf.ys.length) <+:
               disc (agree b) L₀.1 R₀.1 (L₀.1.length + R₀.1.length):=by
             simpa only [List.length_map] using disc_prefix_of_prefixes (agree b) hXpre' hYpre' hbal_map'
           have hseen'_pre_disc : seen'.map Prod.fst <+:
               disc (agree b) (hf.xs.map VT.val) (hf.ys.map VT.val) (hf.xs.length + hf.ys.length):=by
             rw [← hdeq',hq,List.map_cons]
             have heq_app : seen.map Prod.fst ++ (nodes p :: q'.map nodes) =
                 seen'.map Prod.fst ++ q'.map nodes:=by
               simp [seen',nodes,List.append_assoc]
             rw [heq_app]
             exact List.prefix_append _ _
           have hseen'_pre_F : seen'.map Prod.fst <+: F₀ :=
             prefix_take_of_prefix_len (hseen'_pre_disc.trans hdisc_pre') (by simp [seen']; omega)
           rcases hseen'_pre_F with ⟨Frest',hF'_eq⟩
           have hnd_xs : (hf.xs.map VT.val).Nodup:=by rw [hx']; exact prior_nodup_of_clean hLc'
           have hnd_ys : (hf.ys.map VT.val).Nodup:=by rw [hy']; exact prior_nodup_of_clean hRc'
           have hnd_fst' : (seen'.map Prod.fst).Nodup :=
             (disc_nodup (agree b) hnd_xs hnd_ys _).sublist hseen'_pre_disc.sublist
           have hadd_init' : eval g (addM c k i (seen'.map Prod.fst) []) = seen' := by
             simpa using eval_addM_nodup g c k i seen' [] hcache' hnd_fst' (fun _ _ hmem => by cases hmem)
           have hm'_eq : eval g (addM c k i (F₀ ++ C₀.map fun p=>(p.1.val,p.2.val)) seen') =
               eval g (addM c k i (F₀ ++ C₀.map fun p=>(p.1.val,p.2.val)) []):=by
             rw [← hF'_eq,List.append_assoc,
               addM_skip_prefix c k i (seen'.map Prod.fst) _ seen'
                 (fun q hq=>lookup_isSome_of_mem_map_fst hq)]
             symm
             rw [eval_addM_append,hadd_init']
           refine ⟨?_,fun x hx => ?_⟩
           · rw [batchM,St.init,batchM]
             simp only [eval_bind,eval_pure,hLb,hRb]
             change (F₀.map _,lone _ _)=(F₀.map _,lone _ _)
             exact congrArg (fun m=>(F₀.map (fun p=>(m.lookup p).getD 0),
               lone (m.map Prod.snd) (C₀.map fun p => .up ((m.lookup (p.1.val,p.2.val)).getD 0) p.1 p.2))) hm'_eq
           · by_cases hcont : (seen.map Prod.snd).contains v=true
             · rw [if_pos hcont] at hx; cases hx
             · have hnot : v ∉ seen.map Prod.snd:=fun hm=>hcont (List.elem_eq_true_of_mem hm)
               have hnd_snd' : (seen'.map Prod.snd).Nodup := by
                 simp only [seen',List.map_append,List.map_singleton,List.nodup_append]
                 refine ⟨of_decide_eq_true hclean.1.1,by simp,fun a ha b hb heq => ?_⟩
                 rw [List.mem_singleton] at hb
                 subst hb; subst heq
                 exact hnot ha
               refine ⟨⟨hL',hR',by simp; omega,hcache',fun _ _ => ?_⟩,?_⟩
               · refine ⟨hx',hy',hbal',?_⟩
                 rw [hq,List.map_cons] at hdeq'
                 have h1 : (seen ++ [((p.1.val,p.2.val),v)]).map Prod.fst ++ q'.map nodes =
                     seen.map Prod.fst ++ (nodes p :: q'.map nodes):=by
                   simp [nodes,List.append_assoc]
                 rw [h1]
                 exact hdeq'
               · simp only [St.clean,Bool.and_eq_true]
                 exact ⟨⟨decide_eq_true hnd_snd',hLc'⟩,hRc'⟩
   · rw [if_neg hlt,eval_pure]
     have hc : (St.join seen l r xs ys q).clean=true:=by
       simp only [St.clean,Bool.and_eq_true]
       exact hclean
     exact ⟨batchM_eval_eq_init g c (t := .join b n tl tr) ⟨hL,hR,hlen,hcache,hdisc⟩ hc,
       fun _ hx=>by cases hx⟩
 | .tip _,_,_,.join ..,hinv,_=>False.elim hinv
 | .join ..,_,_,.tip _,hinv,_=>False.elim hinv
theorem searchM_isSome_of_batch (g : World) (c : Ctx) (b n : Nat) (tl tr : Tr) (k : Nat)
  (hcap : 1 ≤ (pairs b
   (eval g (batchM c tl (k - 1) 0 (St.init tl))).2
   (eval g (batchM c tr (k - 1) 1 (St.init tr))).2).length) :
  (eval g (searchM c (.join b n tl tr) k)).isSome=true:=by
 rw [searchM,eval_bind]
 have hfm:=fillM_batch_step g c b tl tr (k - 1) 0 (k - 1) 1
  (nextM_batch_step g c tl (k - 1) 0)
  (nextM_batch_step g c tr (k - 1) 1)
  (tl.cap + tr.cap) ⟨St.init tl,St.init tr,[],[],[]⟩ []
  (stInvFull_init g c tl (k - 1) 0) (stInvFull_init g c tr (k - 1) 1)
  (stClean_init tl) (stClean_init tr)
  (fun _ _=>⟨by cases tl <;> rfl,by cases tr <;> rfl,.inl rfl,rfl⟩)
 cases hres : eval g (fillM b (nextM c tl (k - 1) 0) (nextM c tr (k - 1) 1)
   (tl.cap + tr.cap) ⟨St.init tl,St.init tr,[],[],[]⟩) with
 | mk ok hf =>
  rw [hres] at hfm
  dsimp only at hfm ⊢
  obtain ⟨hLb,hRb,_⟩:=hfm
  cases hq : hf.q with
  | cons p ps =>
   rw [eval_pure]
   rfl
  | nil =>
   rw [eval_bind,eval_bind,eval_pure,hLb,hRb]
   cases hp : pairs b
     (eval g (batchM c tl (k - 1) 0 (St.init tl))).2
     (eval g (batchM c tr (k - 1) 1 (St.init tr))).2 with
   | nil =>
    rw [hp] at hcap
    cases hcap
   | cons _ _ =>
    rfl
def CleanBatch (g : World) (c : Ctx) : Tr→ Nat→ Nat→ Prop
 | .tip r,k,i=>(evalNodes g c (.tip r) k i).Nodup
 | .join b n tl tr,k,i =>
   CleanBatch g c tl (k - 1) (2 * i) ∧
   CleanBatch g c tr (k - 1) (2 * i + 1) ∧
   (evalNodes g c (.join b n tl tr) k i).Nodup
theorem fillM_preserves_clean_inv (g : World) (c : Ctx) (b : Nat) (tl tr : Tr) (kl il kr ir : Nat)
   (hLstep : ∀ s,StInvFull g c tl kl il s→ s.clean=true→
     StInvFull g c tl kl il (eval g (nextM c tl kl il s)).2 ∧
     (eval g (nextM c tl kl il s)).2.clean=true)
   (hRstep : ∀ s,StInvFull g c tr kr ir s→ s.clean=true→
     StInvFull g c tr kr ir (eval g (nextM c tr kr ir s)).2 ∧
     (eval g (nextM c tr kr ir s)).2.clean=true)
   (fuel : Nat) (hf : Half) (pre : List Pair)
   (hL : StInvFull g c tl kl il hf.l) (hR : StInvFull g c tr kr ir hf.r)
   (hLc : hf.l.clean=true) (hRc : hf.r.clean=true)
   (hdisc : HalfDisc b pre hf) :
   let hf' := (eval g (fillM b (nextM c tl kl il) (nextM c tr kr ir) fuel hf)).2
   StInvFull g c tl kl il hf'.l∧StInvFull g c tr kr ir hf'.r ∧
   hf'.l.clean = true ∧ hf'.r.clean = true ∧ HalfDisc b pre hf' := by
 induction fuel generalizing hf with
 | zero =>
   rw [fillM,eval_pure]
   exact ⟨hL,hR,hLc,hRc,hdisc⟩
 | succ fuel ih =>
   rw [fillM]
   split
   · rw [eval_pure]
     exact ⟨hL,hR,hLc,hRc,hdisc⟩
   · rename_i hqne
     have hqnil : hf.q=[]:=by
       cases hq : hf.q with
       | nil=>rfl
       | cons _ _=>simp [hq] at hqne
     split
     · rename_i hlen
       rw [eval_bind]
       obtain ⟨hL',hLc'⟩:=hLstep hf.l hL hLc
       have hcsL:=nextM_clean_step g c tl kl il hf.l
       cases hnl : eval g (nextM c tl kl il hf.l) with
       | mk ov l' =>
         rw [hnl] at hL' hLc' hcsL
         dsimp only at hL' hLc' hcsL ⊢
         cases ov with
         | none =>
           rw [eval_pure]
           refine ⟨hL',hR,hLc',hRc,fun _ _ => ?_⟩
           obtain ⟨_,hpri,_⟩:=hcsL hLc'
           obtain ⟨hx,hy,hbl,hd⟩:=hdisc hLc hRc
           exact ⟨hx.trans (hpri rfl).symm,hy,hbl,hd⟩
         | some x =>
           let q1:=(hf.ys.filter (fun y=>agree b x.val y.val)).map (fun y=>(x,y))
           let hf1 : Half:={ hf with l:=l',xs:=hf.xs ++ [x],q:=q1 }
           have hdisc1 : HalfDisc b pre hf1:=by
             intro _ _
             obtain ⟨_,_,hpri⟩:=hcsL hLc'
             obtain ⟨hx,hy,_,hd⟩:=hdisc hLc hRc
             have hx1 : (hf.xs ++ [x]).map VT.val = prior l' := by
               rw [List.map_append,List.map_singleton,hx,hpri x rfl]
             have hlen1 : (hf.xs ++ [x]).length=hf.ys.length + 1:=by
               simp only [List.length_append,List.length_singleton,hlen]
             refine ⟨hx1,hy,.inr hlen1,?_⟩
             rw [hqnil,List.map_nil,List.append_nil] at hd
             have hstep:=disc_step_left (agree b) (hf.xs.map VT.val) (hf.ys.map VT.val) x.val
               (by simp [hlen])
             have hlen_map : (hf.xs.map VT.val ++ [x.val]).length + (hf.ys.map VT.val).length =
                 (hf.xs ++ [x]).length + hf.ys.length:=by simp
             have hmap_q1 : q1.map nodes =
                 ((hf.ys.map VT.val).filter fun yv=>agree b x.val yv).map fun yv=>(x.val,yv):=by
               dsimp only [q1]
               induction hf.ys with
               | nil=>rfl
               | cons y ys ihy =>
                 simp only [List.filter_cons,List.map_cons]
                 cases ha : agree b x.val y.val <;> simp [nodes,ihy]
             dsimp only [hf1]
             rw [List.map_append,List.map_singleton,← hlen_map,hstep]
             simp only [List.length_map,← hd,hmap_q1]
           exact ih hf1 hL' hR hLc' hRc hdisc1
     · rename_i hne
       rw [eval_bind]
       obtain ⟨hR',hRc'⟩:=hRstep hf.r hR hRc
       have hcsR:=nextM_clean_step g c tr kr ir hf.r
       cases hnr : eval g (nextM c tr kr ir hf.r) with
       | mk ov r' =>
         rw [hnr] at hR' hRc' hcsR
         dsimp only at hR' hRc' hcsR ⊢
         cases ov with
         | none =>
           rw [eval_pure]
           refine ⟨hL,hR',hLc,hRc',fun _ _ => ?_⟩
           obtain ⟨_,hpri,_⟩:=hcsR hRc'
           obtain ⟨hx,hy,hbl,hd⟩:=hdisc hLc hRc
           exact ⟨hx,hy.trans (hpri rfl).symm,hbl,hd⟩
         | some y =>
           let q1:=(hf.xs.filter (fun x=>agree b x.val y.val)).map (fun x=>(x,y))
           let hf1 : Half:={ hf with r:=r',ys:=hf.ys ++ [y],q:=q1 }
           have hdisc1 : HalfDisc b pre hf1:=by
             intro _ _
             obtain ⟨_,_,hpri⟩:=hcsR hRc'
             obtain ⟨hx,hy,hbl,hd⟩:=hdisc hLc hRc
             have hxy : hf.xs.length=hf.ys.length + 1:=by omega
             have hy1 : (hf.ys ++ [y]).map VT.val = prior r' := by
               rw [List.map_append,List.map_singleton,hy,hpri y rfl]
             have hlen1 : hf.xs.length=(hf.ys ++ [y]).length:=by
               simp only [List.length_append,List.length_singleton,hxy]
             refine ⟨hx,hy1,.inl hlen1,?_⟩
             rw [hqnil,List.map_nil,List.append_nil] at hd
             have hstep:=disc_step_right (agree b) (hf.xs.map VT.val) (hf.ys.map VT.val) y.val
               (by simp [hxy])
             have hlen_map : (hf.xs.map VT.val).length + (hf.ys.map VT.val ++ [y.val]).length =
                 hf.xs.length + (hf.ys ++ [y]).length:=by simp
             have hmap_q1 : q1.map nodes =
                 ((hf.xs.map VT.val).filter fun xv=>agree b xv y.val).map fun xv=>(xv,y.val):=by
               dsimp only [q1]
               induction hf.xs with
               | nil=>rfl
               | cons x xs ihx =>
                 simp only [List.filter_cons,List.map_cons]
                 cases ha : agree b x.val y.val <;> simp [nodes,ihx]
             dsimp only [hf1]
             rw [List.map_append,List.map_singleton,← hlen_map,hstep]
             simp only [List.length_map,← hd,hmap_q1]
           exact ih hf1 hL hR' hLc hRc' hdisc1
theorem nextM_preserves_clean_of_cleanBatch (g : World) (c : Ctx) :
   ∀ t k i,CleanBatch g c t k i→
     ∀ s,StInvFull g c t k i s→ s.clean=true→
       StInvFull g c t k i (eval g (nextM c t k i s)).2 ∧
       (eval g (nextM c t k i s)).2.clean=true
 | .tip r,k,i,hcb,.tip seen,⟨hlen,hpre⟩,hclean=>by
   rw [nextM]
   by_cases hlt : seen.length < r
   · rw [if_pos hlt,eval_bind,eval_pure]
     dsimp only
     let v:=eval g (c.ask k i seen.length (c.lv k i).1 (c.lv k i).2)
     have hlen' : (seen ++ [v]).length ≤ r := by simp; omega
     have hpre' : seen ++ [v] =
         (List.range (seen ++ [v]).length).map fun m=>eval g (c.ask k i m (c.lv k i).1 (c.lv k i).2):=by
       simp only [List.length_append,List.length_singleton,List.range_succ,List.map_append,
         List.map_singleton]
       rw [← hpre]
     have hsub : seen ++ [v] <+: evalNodes g c (.tip r) k i:=by
       rw [hpre',evalNodes,← range_take_append_drop hlen',List.map_append]
       exact List.prefix_append _ _
     have hnd' : (seen ++ [v]).Nodup := hcb.sublist hsub.sublist
     exact ⟨⟨hlen',hpre'⟩,decide_eq_true hnd'⟩
   · rw [if_neg hlt,eval_pure]
     exact ⟨⟨hlen,hpre⟩,hclean⟩
 | .join b n tl tr,k,i,⟨hcbL,hcbR,hcbRoot⟩,.join seen l r xs ys q,
     ⟨hL,hR,hlen,hcache,hdisc⟩,hclean=>by
   simp only [St.clean,Bool.and_eq_true] at hclean
   rw [nextM]
   by_cases hlt : seen.length < n
   · rw [if_pos hlt,eval_bind]
     have hfm:=fillM_preserves_clean_inv g c b tl tr (k - 1) (2 * i) (k - 1) (2 * i + 1)
       (nextM_preserves_clean_of_cleanBatch g c tl (k - 1) (2 * i) hcbL)
       (nextM_preserves_clean_of_cleanBatch g c tr (k - 1) (2 * i + 1) hcbR)
       (tl.cap + tr.cap) ⟨l,r,xs,ys,q⟩ (seen.map Prod.fst) hL hR hclean.1.2 hclean.2 hdisc
     cases hres : eval g (fillM b (nextM c tl (k - 1) (2 * i)) (nextM c tr (k - 1) (2 * i + 1))
         (tl.cap + tr.cap) ⟨l,r,xs,ys,q⟩) with
     | mk ok hf =>
       rw [hres] at hfm
       dsimp only at hfm ⊢
       obtain ⟨hL',hR',hLc',hRc',hdisc'⟩:=hfm
       cases ok with
       | false =>
         rw [eval_pure]
         refine ⟨⟨hL',hR',hlen,hcache,hdisc'⟩,?_⟩
         simp only [St.clean,Bool.and_eq_true]
         exact ⟨⟨hclean.1.1,hLc'⟩,hRc'⟩
       | true =>
         cases hq : hf.q with
         | nil =>
           rw [eval_pure]
           have hdisc_nil : HalfDisc b (seen.map Prod.fst) ⟨hf.l,hf.r,hf.xs,hf.ys,[]⟩:=by
             intro hcl hcr
             obtain ⟨hx, hy, hbl, hd⟩ := hdisc' hcl hcr
             rw [hq] at hd
             exact ⟨hx,hy,hbl,hd⟩
           refine ⟨⟨hL',hR',hlen,hcache,hdisc_nil⟩,?_⟩
           simp only [St.clean,Bool.and_eq_true]
           exact ⟨⟨hclean.1.1,hLc'⟩,hRc'⟩
         | cons p q' =>
           rw [eval_bind,eval_pure]
           dsimp only
           let v:=eval g (c.ask k i 0 p.1.val p.2.val)
           let seen' := seen ++ [((p.1.val, p.2.val), v)]
           have hcache' : ∀ e ∈ seen', e.2 = eval g (c.ask k i 0 e.1.1 e.1.2) := by
             intro e he
             rcases List.mem_append.mp he with hold | hnew
             · exact hcache e hold
             · rcases List.mem_singleton.mp hnew with rfl; rfl
           obtain ⟨hpreL', _⟩ := batchM_prefix_and_eq_init g c tl (k - 1) (2 * i) hf.l hL' hLc'
           obtain ⟨hpreR', _⟩ := batchM_prefix_and_eq_init g c tr (k - 1) (2 * i + 1) hf.r hR' hRc'
           obtain ⟨hx', hy', hbal', hdeq'⟩ := hdisc' hLc' hRc'
           have hXpre' : hf.xs.map VT.val <+: evalNodes g c tl (k - 1) (2 * i) := by
             rw [evalNodes_eq_batchM_init,hx']; exact hpreL'
           have hYpre' : hf.ys.map VT.val <+: evalNodes g c tr (k - 1) (2 * i + 1) := by
             rw [evalNodes_eq_batchM_init,hy']; exact hpreR'
           have hbal_map' : (hf.xs.map VT.val).length = (hf.ys.map VT.val).length ∨
               (hf.xs.map VT.val).length=(hf.ys.map VT.val).length + 1:=by
             simp only [List.length_map]; exact hbal'
           have hdisc_pre' : disc (agree b) (hf.xs.map VT.val) (hf.ys.map VT.val) (hf.xs.length + hf.ys.length) <+:
               disc (agree b) (evalNodes g c tl (k - 1) (2 * i)) (evalNodes g c tr (k - 1) (2 * i + 1))
                 ((evalNodes g c tl (k - 1) (2 * i)).length + (evalNodes g c tr (k - 1) (2 * i + 1)).length):=by
             simpa only [List.length_map] using disc_prefix_of_prefixes (agree b) hXpre' hYpre' hbal_map'
           have hseen'_pre_disc : seen'.map Prod.fst <+:
               disc (agree b) (hf.xs.map VT.val) (hf.ys.map VT.val) (hf.xs.length + hf.ys.length):=by
             rw [← hdeq',hq,List.map_cons]
             have heq_app : seen.map Prod.fst ++ (nodes p :: q'.map nodes) =
                 seen'.map Prod.fst ++ q'.map nodes:=by
               simp [seen',nodes,List.append_assoc]
             rw [heq_app]
             exact List.prefix_append _ _
           have hseen'_pre_dl : seen'.map Prod.fst <+:
               dl b n (evalNodes g c tl (k - 1) (2 * i)) (evalNodes g c tr (k - 1) (2 * i + 1)) :=
             prefix_take_of_prefix_len (hseen'_pre_disc.trans hdisc_pre') (by simp [seen']; omega)
           have hseen'_snd_pre : seen'.map Prod.snd <+: evalNodes g c (.join b n tl tr) k i:=by
             rw [evalNodes]
             have hmap_eq : seen'.map Prod.snd =
                 (seen'.map Prod.fst).map (fun p=>eval g (c.ask k i 0 p.1 p.2)):=by
               rw [List.map_map]; exact List.map_congr_left fun e he => hcache' e he
             rw [hmap_eq]
             exact hseen'_pre_dl.map _
           have hnd_snd' : (seen'.map Prod.snd).Nodup := hcbRoot.sublist hseen'_snd_pre.sublist
           refine ⟨⟨hL',hR',by simp; omega,hcache',fun _ _ => ?_⟩,?_⟩
           · refine ⟨hx',hy',hbal',?_⟩
             rw [hq,List.map_cons] at hdeq'
             have h1 : (seen ++ [((p.1.val,p.2.val),v)]).map Prod.fst ++ q'.map nodes =
                 seen.map Prod.fst ++ (nodes p :: q'.map nodes):=by
               simp [nodes,List.append_assoc]
             rw [h1]
             exact hdeq'
           · simp only [St.clean,Bool.and_eq_true]
             exact ⟨⟨decide_eq_true hnd_snd',hLc'⟩,hRc'⟩
   · rw [if_neg hlt,eval_pure]
     refine ⟨⟨hL,hR,hlen,hcache,hdisc⟩,?_⟩
     simp only [St.clean,Bool.and_eq_true]
     exact hclean
 | .tip _,_,_,_,.join ..,hinv,_=>False.elim hinv
 | .join ..,_,_,_,.tip _,hinv,_=>False.elim hinv
def CursorBatchState (g : World) (c : Ctx) (b n : Nat) (tl tr : Tr) (k : Nat) (j : Nat) : Cursor→ Prop
 | .lazy c' b' n' tl' tr' k' hf =>
   c = c' ∧ b = b' ∧ n = n' ∧ tl = tl' ∧ tr = tr' ∧ k = k' ∧
   StInvFull g c tl (k - 1) 0 hf.l ∧
   StInvFull g c tr (k - 1) 1 hf.r ∧
   hf.l.clean=true ∧
   hf.r.clean=true ∧
   ∃ emitted : List Pair,emitted.length=j∧HalfDisc b emitted hf
 | .batch ps=>j + ps.length=n
theorem cursorStep_batch_inv (g : World) (c : Ctx) (b n : Nat) (tl tr : Tr) (k : Nat)
   (hLcb : CleanBatch g c tl (k - 1) 0)
   (hRcb : CleanBatch g c tr (k - 1) 1)
   (hcap : n ≤ (pairs b
     (eval g (batchM c tl (k - 1) 0 (St.init tl))).2
     (eval g (batchM c tr (k - 1) 1 (St.init tr))).2).length) :
   ∀ j ≤ n,∃ cur,cursorStep (startCursor c k (.join b n tl tr)) g j=some cur ∧
     CursorBatchState g c b n tl tr k j cur:=by
 intro j
 induction j with
 | zero =>
   intro _
   refine ⟨startCursor c k (.join b n tl tr),rfl,?_⟩
   exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,
     stInvFull_init g c tl (k - 1) 0,stInvFull_init g c tr (k - 1) 1,
     stClean_init tl,stClean_init tr,
     [],rfl,fun _ _=>⟨by cases tl <;> rfl,by cases tr <;> rfl,.inl rfl,rfl⟩⟩
 | succ j ih =>
   intro hj
   obtain ⟨cur,hstep,hstate⟩:=ih (Nat.le_of_succ_le hj)
   cases cur with
   | batch ps =>
     dsimp only [CursorBatchState] at hstate
     cases ps with
     | nil =>
       simp only [List.length_nil] at hstate
       omega
     | cons p ps' =>
       refine ⟨.batch ps',?_,?_⟩
       · rw [cursorStep,hstep]
         simp [advance,fromList,eval_pure]
       · dsimp only [CursorBatchState]
         simp only [List.length_cons] at hstate
         omega
   | lazy c' b' n' tl' tr' k' hf =>
     rcases hstate with ⟨rfl,rfl,rfl,rfl,rfl,rfl,hL,hR,hLc,hRc,emitted,hlen_em,hdisc⟩
     have hfm:=fillM_preserves_clean_inv g c b tl tr (k - 1) 0 (k - 1) 1
       (nextM_preserves_clean_of_cleanBatch g c tl (k - 1) 0 hLcb)
       (nextM_preserves_clean_of_cleanBatch g c tr (k - 1) 1 hRcb)
       (tl.cap + tr.cap) hf emitted hL hR hLc hRc hdisc
     rw [cursorStep,hstep]
     dsimp only [Option.bind_some]
     rw [advance,eval_bind]
     cases hres : eval g (fillM b (nextM c tl (k - 1) 0) (nextM c tr (k - 1) 1) (tl.cap + tr.cap) hf) with
     | mk ok a =>
       rw [hres] at hfm
       dsimp only at hfm ⊢
       obtain ⟨hL',hR',hLc',hRc',hdisc'⟩:=hfm
       cases hq : a.q with
       | cons p ps =>
         rw [eval_pure]
         refine ⟨.lazy c b n tl tr k { a with q := ps }, rfl,
           rfl,rfl,rfl,rfl,rfl,rfl,hL',hR',hLc',hRc',
           emitted ++ [nodes p],by simp [hlen_em],fun _ _ => ?_⟩
         obtain ⟨hx, hy, hbl, hd⟩ := hdisc' hLc' hRc'
         refine ⟨hx,hy,hbl,?_⟩
         rw [hq,List.map_cons] at hd
         simpa [List.append_assoc] using hd
       | nil =>
         rw [hLc',hRc',Bool.and_self,if_pos rfl,eval_bind,eval_bind,eval_pure]
         have hLb : eval g (batchM c tl (k - 1) 0 a.l) =
             eval g (batchM c tl (k - 1) 0 (St.init tl)) :=
           batchM_eval_eq_init g c hL' hLc'
         have hRb : eval g (batchM c tr (k - 1) 1 a.r) =
             eval g (batchM c tr (k - 1) 1 (St.init tr)) :=
           batchM_eval_eq_init g c hR' hRc'
         rw [hLb,hRb]
         let L₀ := eval g (batchM c tl (k - 1) 0 (St.init tl))
         let R₀ := eval g (batchM c tr (k - 1) 1 (St.init tr))
         let fresh:=(pairs b L₀.2 R₀.2).filter (newPair a)
         obtain ⟨_, _, hbal, hd⟩ := hdisc' hLc' hRc'
         rw [hq,List.map_nil,List.append_nil] at hd
         have hpairs_a : (pairs b a.xs a.ys).length=j:=by
           rw [← disc_length_eq_pairs_length b a.xs a.ys hbal,← hd,hlen_em]
         have hold_le : ((pairs b L₀.2 R₀.2).filter (fun p => !newPair a p)).length ≤ j:=by
           rw [← hpairs_a]
           exact pairs_filter_old_le b L₀.2 R₀.2 a
             (OfferFresh.batch g c tl (k - 1) 0 (St.init tl))
             (OfferFresh.batch g c tr (k - 1) 1 (St.init tr))
         have hpart:=filter_length_add_not (newPair a) (pairs b L₀.2 R₀.2)
         have hfresh_ge : n - j ≤ fresh.length:=by
           have hcap' : n ≤ (pairs b L₀.2 R₀.2).length := hcap
           dsimp only [fresh]
           omega
         have htake_len : (fresh.take (n - (pairs b a.xs a.ys).length)).length=n - j:=by
           rw [hpairs_a,List.length_take,Nat.min_eq_left hfresh_ge]
         cases ht : fresh.take (n - (pairs b a.xs a.ys).length) with
         | nil =>
           rw [ht,List.length_nil] at htake_len
           omega
         | cons p ps' =>
           rw [ht,List.length_cons] at htake_len
           refine ⟨.batch ps',rfl,?_⟩
           · dsimp only [CursorBatchState]
             omega
theorem cursorPair_isSome_of_batch (g : World) (c : Ctx) (b n : Nat) (tl tr : Tr) (k : Nat)
  (hLcb : CleanBatch g c tl (k - 1) 0)
  (hRcb : CleanBatch g c tr (k - 1) 1)
  (hcap : n ≤ (pairs b
   (eval g (batchM c tl (k - 1) 0 (St.init tl))).2
   (eval g (batchM c tr (k - 1) 1 (St.init tr))).2).length) :
  ∀ i < n,(cursorPair (startCursor c k (.join b n tl tr)) g i).isSome=true:=by
 intro i hi
 obtain ⟨cur',hstep1,_⟩:=cursorStep_batch_inv g c b n tl tr k hLcb hRcb hcap (i + 1) hi
 rw [cursorStep] at hstep1
 rw [cursorPair]
 cases hci : cursorStep (startCursor c k (.join b n tl tr)) g i with
 | none =>
  rw [hci] at hstep1
  cases hstep1
 | some cur =>
  rw [hci] at hstep1
  simp only [Option.bind_some] at hstep1 ⊢
  cases hadv : eval g (advance cur) with
  | none =>
   rw [hadv] at hstep1
   cases hstep1
  | some z =>
   rfl
def CleanRoot (g : World) (c : Ctx) : Tr→ Nat→ Nat→ Prop
 | .tip _,_,_=>True
 | .join _ _ tl tr,k,i =>
   CleanBatch g c tl (k - 1) (2 * i) ∧
   CleanBatch g c tr (k - 1) (2 * i + 1)
def BatchCap (g : World) (c : Ctx) : Tr→ Nat→ Nat→ Prop
 | .tip _,_,_=>True
 | .join b n tl tr,k,i =>
   n ≤ (pairs b
    (eval g (batchM c tl (k - 1) (2 * i) (St.init tl))).2
    (eval g (batchM c tr (k - 1) (2 * i + 1) (St.init tr))).2).length
theorem startCursor_cursorPair_of_batch (g : World) (c : Ctx) {t : Tr} (k : Nat)
    (hnt : ∀ r,t ≠ .tip r)
    (hclean : CleanRoot g c t k 0)
    (hcap : BatchCap g c t k 0) :
    ∀ i < t.cap,(cursorPair (startCursor c k t) g i).isSome=true:=by
  cases t with
  | tip r=>exact False.elim (hnt r rfl)
  | join b n tl tr =>
    exact cursorPair_isSome_of_batch g c b n tl tr k hclean.1 hclean.2 hcap
private theorem shape_cap_eq (t nd : Nat) : ∀ m d i,
   (shape t nd m d i).cap =
     if m=0 then mNonce t
     else if m=1∧nd ≤ 2 * i then mNonce t
     else if d=0 then mTop t else mCap t d
 | 0,_,_=>rfl
 | m + 1,d,i=>by
   rw [shape]
   split
   · rename_i h
     obtain ⟨rfl,hle⟩:=h
     simp [Tr.cap,hle]
   · rename_i h
     have hne : ¬ (m + 1=1∧nd ≤ 2 * i):=fun ⟨h1,h2⟩=>h ⟨by omega,h2⟩
     simp only [Tr.cap,Nat.add_one_ne_zero,↓reduceIte,if_neg hne]
private theorem shape_ne_tip (t nd m d i r : Nat) (hm : 0 < m) :
  shape t nd (m + 1) d i ≠ .tip r:=by
 rw [shape,if_neg (by omega)]
 intro hc
 cases hc
theorem ownerShape_not_tip (p : Position) : ∀ r,ownerShape (ownerLog p) ≠ .tip r:=by
 rcases ownerLog_cases p with h | h | h
 · rw [h,ownerShape]; intro r; exact shape_ne_tip 4 (2 ^ 4) 3 0 0 r (by decide)
 · rw [h,ownerShape]; intro r; exact shape_ne_tip 4 (2 ^ 5) 4 0 0 r (by decide)
 · rw [h,ownerShape]; intro r; exact shape_ne_tip 4 (2 ^ 6) 5 0 0 r (by decide)
theorem ownerShape_cap (p : Position) : (ownerShape (ownerLog p)).cap=limit 0:=by
 rcases ownerLog_cases p with h | h | h <;> rw [h,ownerShape,shape_cap_eq] <;> rfl
theorem htShape_lower_not_tip (l : Layer) (nz : l ≠ 0) :
  ∀ r,htShape (Frozen.lower l).val ≠ .tip r:=by
 match l with
 | ⟨0,_⟩=>exact False.elim (nz rfl)
 | ⟨1,_⟩ =>
  intro r
  change shape 0 (deep 0 / 2) (ht 0 - 1) 0 0 ≠ .tip r
  rw [show ht 0 - 1=7 + 1 from rfl]
  exact shape_ne_tip 0 (deep 0 / 2) 7 0 0 r (by decide)
 | ⟨2,_⟩ =>
  intro r
  change shape 1 (deep 1 / 2) (ht 1 - 1) 0 0 ≠ .tip r
  rw [show ht 1 - 1=8 + 1 from rfl]
  exact shape_ne_tip 1 (deep 1 / 2) 8 0 0 r (by decide)
 | ⟨3,_⟩ =>
  intro r
  change shape 2 (deep 2 / 2) (ht 2 - 1) 0 0 ≠ .tip r
  rw [show ht 2 - 1=7 + 1 from rfl]
  exact shape_ne_tip 2 (deep 2 / 2) 7 0 0 r (by decide)
theorem htShape_lower_cap (l : Layer) (nz : l ≠ 0) :
  (htShape (Frozen.lower l).val).cap=limit l:=by
 match l with
 | ⟨0,_⟩=>exact False.elim (nz rfl)
 | ⟨1,_⟩=>rw [htShape,shape_cap_eq]; rfl
 | ⟨2,_⟩=>rw [htShape,shape_cap_eq]; rfl
 | ⟨3,_⟩=>rw [htShape,shape_cap_eq]; rfl
theorem owner_cursorPair_of_batch (p : Position) (tops : List Pair) (g : World)
  (hclean : CleanRoot g (ownerCtx (positionWord p) tops) (ownerShape (ownerLog p)) (ownerLog p) 0)
  (hcap : BatchCap g (ownerCtx (positionWord p) tops) (ownerShape (ownerLog p)) (ownerLog p) 0) :
  ∀ i < limit 0,(cursorPair (ownerInitCursor p tops) g i).isSome=true:=by
 intro i hi
 rw [← ownerShape_cap p] at hi
 exact startCursor_cursorPair_of_batch g (ownerCtx (positionWord p) tops) (ownerLog p)
  (ownerShape_not_tip p) hclean hcap i hi
theorem tree_cursorPair_of_batch (l : Layer) (nz : l ≠ 0) (p : Position) (rs : List Node) (g : World)
  (hclean : CleanRoot g (treeCtx (Frozen.lower l).val (treeAt p (Frozen.lower l)) rs)
   (htShape (Frozen.lower l).val) (ht (Frozen.lower l).val) 0)
  (hcap : BatchCap g (treeCtx (Frozen.lower l).val (treeAt p (Frozen.lower l)) rs)
   (htShape (Frozen.lower l).val) (ht (Frozen.lower l).val) 0) :
  ∀ i < limit l,(cursorPair (treeInitCursor l p rs) g i).isSome=true:=by
 intro i hi
 rw [← htShape_lower_cap l nz] at hi
 exact startCursor_cursorPair_of_batch g
  (treeCtx (Frozen.lower l).val (treeAt p (Frozen.lower l)) rs) (ht (Frozen.lower l).val)
  (htShape_lower_not_tip l nz) hclean hcap i hi
def topLeftShape : Tr:=shape 3 (deep 3 / 2) 7 1 0
def topRightShape : Tr:=shape 3 (deep 3 / 2) 7 1 1
theorem htShape_3_eq : htShape 3 = .join 19 1 topLeftShape topRightShape:=by
 unfold htShape topLeftShape topRightShape
 rw [show ht 3 - 1=7 + 1 from rfl,shape]
 simp only [show (7 = 0 ∧ deep 3 / 2 ≤ 2 * 0) = False by decide, ↓reduceIte,
   show (7=0∨7=1∧deep 3 / 2 ≤ 4 * 0)=False by decide,
   show mBit 3 (0 + 1)=19 from rfl,show mTop 3=1 from rfl,
   Nat.zero_add,Nat.mul_zero]
theorem topMatch_isSome_of_batch (g : World) (rows : List Node)
  (hcap : BatchCap g (treeCtx 3 0 rows) (htShape 3) (ht 3) 0) :
  (eval g (topMatch rows)).isSome=true:=by
 unfold topMatch
 rw [htShape_3_eq] at hcap ⊢
 exact searchM_isSome_of_batch g (treeCtx 3 0 rows) 19 1 topLeftShape topRightShape (ht 3) hcap
section
attribute [local irreducible] Frozen.choose
end
end A156.P2.CursorBridge
end
end
section
namespace A156.Virtual
open A156.Flow A156.Window A156.Trace A156.Sampling A156.Frozen A156.Supply
abbrev Ask:=Nat→ Nat→ Nat→ Node→ Node→ Query
def treeAsk (l t : Nat) : Ask :=
 fun k i n x y=>circuit 3 l t i (k-1) n [x,y]
def ownerAsk (pos : Nat) : Ask :=
 fun k i n x y =>
  if k=0 then circuit 9 0 (bg pos 0 i) i 0 n [x,y]
  else circuit 10 (k-1) (bg pos 0 0) i 0 0 [x,y]
def Represents (c : Ctx) (f : Ask) :=
 ∀ h k i n x y,play h (c.ask k i n x y).run =
  ([(f k i n x y,h (f k i n x y))],project 120 (h (f k i n x y)))
theorem tree_rep (l t : Nat) (rows : List Node) :
  Represents (treeCtx l t rows) (treeAsk l t):=fun _ _ _ _ _ _=>rfl
theorem owner_rep (pos : Nat) (tops : List Pair) :
  Represents (ownerCtx pos tops) (ownerAsk pos):=by
 intro h k i n x y
 simp only [ownerCtx,ownerAsk]
 split <;> rfl
theorem ingress {P : Query→ Prop} {c : Ctx} {f : Ask}
    (same : Represents c f) (scope : CtxReads P c) (k i n : Nat) (x y : Node) :
    P (f k i n x y):=by
  let h : World:=fun _=>0
  apply scope k i n x y h
  rw [same]
  exact List.mem_cons_self
theorem owner_private (p : Position) (k i n : Nat) (x y : Node) :
  ownerAsk (positionWord p) k i n x y ∈ privQueries p 0 :=
 (mem_privQueries_iff ..).mpr (ingress (owner_rep _ []) (ownerCtx_reads_private p []) k i n x y)
theorem tree_private (p : Position) (l : Layer) (nz : l ≠ 0) (k i n : Nat) (x y : Node) :
  treeAsk (lower l).val (treeAt p (lower l)) k i n x y ∈ privQueries p l :=
 (mem_privQueries_iff ..).mpr (ingress (tree_rep _ _ []) (treeCtx_reads_private nz []) k i n x y)
theorem high_word (u v t i j n : Nat) (p : Pair) :
   value (circuit u v t i j n [p.1,p.2]) / 2^128=payload [p.1,p.2]:=by
 have small:=Offer.space p
 have head:=hdr_lt 0 u v i j n (hi [p.1,p.2])
 unfold circuit
 split
 · simp only [value,BitVec.toNat_ofNat]
   omega
 · simp only [value,Flow.one,BitVec.toNat_ofNat]
   omega
theorem decode (u v t i j n : Nat) (p : Pair) :
  let q:=circuit u v t i j n [p.1,p.2]
  (kindOf q,layerOf q,value q / 2^16 % 4096,value q / 2^28 % 32,
   value q / 2^33 % 128,value q / 2^40 % 2^24,value q / 2^128) =
  (u%16,v%16,i%4096,j%32,n%128,hi [p.1,p.2],payload [p.1,p.2]):=by
 dsimp only
 rw [circuit_kind,circuit_layer,high_word]
 have head:=circuit_low128 u v t i j n [p.1,p.2]
 have mask:=Offer.mask p
 unfold hdr at head
 simp only [Prod.mk.injEq]
 exact ⟨trivial,trivial,by omega,by omega,by omega,by omega,trivial⟩
end A156.Virtual
end
section
namespace A156.Virtual
open A156.Flow A156.Window A156.Trace A156.Sampling A156.Frozen A156.Supply
def safe (floor k i n : Nat) :=
 floor ≤ k∧k ≤ 10∧i < 4096∧n < 128∧(floor=0→ 0 < k→ n=0)
def Faithful (floor : Nat) (f : Ask) :=
 ∀ k i n x y k' i' n' x' y', safe floor k i n → safe floor k' i' n' →
  f k i n x y = f k' i' n' x' y' → k=k' ∧ i=i' ∧ n=n' ∧ x=x' ∧ y=y'
theorem decode_eq {u v t i j n u' v' t' i' j' n' : Nat} {x y x' y' : Node}
    (found : circuit u v t i j n [x,y] = circuit u' v' t' i' j' n' [x',y']) :
    u%16=u'%16∧v%16=v'%16∧i%4096=i'%4096∧j%32=j'%32 ∧
    n%128=n'%128 ∧ x=x' ∧ y=y' := by
  have e:=decode u v t i j n (x,y)
  have e' := decode u' v' t' i' j' n' (x',y')
  dsimp only at e e'
  rw [found] at e
  have read:=e.symm.trans e'
  simp only [Prod.mk.injEq] at read
  obtain ⟨kind,slot,idx,argument,step,hp,pay⟩:=read
  have p : (x,y)=(x',y'):=Offer.pair_split _ _ hp pay
  exact ⟨kind,slot,idx,argument,step,Prod.mk.inj p⟩
theorem tree_faithful (l t : Nat) : Faithful 1 (treeAsk l t):=by
 intro k i n x y k' i' n' x' y' lo hi eq
 obtain ⟨_,_,idx,arg,st,xy⟩:=decode_eq eq
 unfold safe at lo hi
 exact ⟨by omega,by omega,by omega,xy⟩
theorem owner_faithful (pos : Nat) : Faithful 0 (ownerAsk pos):=by
 intro k i n x y k' i' n' x' y' lo hi eq
 unfold safe at lo hi
 unfold ownerAsk at eq
 split at eq <;> split at eq
 · obtain ⟨_,_,idx,_,st,xy⟩:=decode_eq eq
   exact ⟨by omega,by omega,by omega,xy⟩
 · exact False.elim ((by decide : (9:Nat)%16 ≠ 10%16) (decode_eq eq).1)
 · exact False.elim ((by decide : (10:Nat)%16 ≠ 9%16) (decode_eq eq).1)
 · obtain ⟨_,layer,idx,_,_,xy⟩:=decode_eq eq
   have left:=lo.2.2.2.2 rfl (by omega)
   have right:=hi.2.2.2.2 rfl (by omega)
   exact ⟨by omega,by omega,by omega,xy⟩
end A156.Virtual
end
section
namespace A156.Virtual
open A156.Flow A156.Window A156.Trace A156.Sampling A156.Frozen
def Fits (floor : Nat) : Tr→ Nat→ Nat→ Prop
 | .tip r,k,i => ∀ n : Fin r,safe floor k i n.val
 | .join _ _ s t,k,i=>0 < k∧safe floor k i 0 ∧
   Fits floor s (k-1) (2*i)∧Fits floor t (k-1) (2*i+1)
theorem index_bound {m f d i : Nat} (depth : d+m+f ≤ 10) (ix : i < 2^d) : i < 4096:=by
  have pow:=Nat.pow_le_pow_right (n:=2) (by decide) (show d ≤ 10 by omega)
  omega
theorem shape_fit (t nd m d i f : Nat) (nonce : mNonce t ≤ 128)
   (depth : d+m+f ≤ 10) (ix : i < 2^d) (full : f=0→ nd=2^(d+m)) :
   Fits f (Frozen.shape t nd m d i) (m+f) i:=by
 induction m generalizing d i with
 | zero =>
   rw [Frozen.shape,Fits]
   intro n
   have:=index_bound depth ix
   have:=n.isLt
   unfold safe
   omega
 | succ m ih =>
   rw [Frozen.shape]
   have:=index_bound depth ix
   split
   · rename_i test
     rw [Fits]
     intro n
     have:=n.isLt
     refine ⟨by omega,by omega,by omega,by omega,?_⟩
     intro owner
     have width:=full owner
     obtain ⟨rfl,low⟩:=test
     rw [Nat.pow_succ] at width
     omega
   · rw [Fits,show m+1+f-1=m+f by omega]
     have wide : f=0→ nd=2^(d+1+m):=by rw [show d+1+m=d+(m+1) by omega]; exact full
     refine ⟨by omega,⟨by omega,by omega,by omega,by omega,by simp⟩,
       ih (d+1) _ (by omega) ?_ wide,ih (d+1) _ (by omega) ?_ wide⟩
     all_goals rw [Nat.pow_succ]; omega
theorem tree_fit (l : Layer) : Fits 1 (htShape l.val) (ht l.val) 0:=by
 have bounds : ∀ a : Layer,1 ≤ ht a.val∧ht a.val ≤ 10∧mNonce a.val ≤ 128:=by decide
 obtain ⟨lo,hi,nc⟩:=bounds l
 have fit:=shape_fit l.val (deep l.val/2) (ht l.val-1) 0 0 1 nc
  (by omega) (by decide) (fun eq=>False.elim (by contradiction))
 rw [Nat.sub_add_cancel lo] at fit
 exact fit
theorem owner_fit (u : Nat) (bound : u ≤ 10) : Fits 0 (ownerShape u) u 0:=by
 exact shape_fit 4 (2^u) u 0 0 0 (by decide) (by omega) (by decide)
   (fun _=>by rw [Nat.zero_add])
theorem owner_depth (p : Position) : ownerLog p=4∨ownerLog p=5∨ownerLog p=6:=by
 unfold ownerLog shorten
 split <;> split <;> decide
end A156.Virtual
end

