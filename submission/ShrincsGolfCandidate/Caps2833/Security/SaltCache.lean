import ShrincsGolfCandidate.Caps2833.Security.SaltLedger
import ShrincsGolfCandidate.Caps2833.Security.SaltPrice
import ShrincsGolfCandidate.Caps2833.Security.ForestReceipt
import ShrincsGolfCandidate.Caps2833.Security.SaltKey
import ShrincsGolfCandidate.Caps2833.Security.PhysicalLabels
import ShrincsGolfCandidate.Caps2833.Security.ForestCalls
import ShrincsGolfCandidate.Caps2833.Security.PublicRanks
import ShrincsGolfCandidate.Caps2833.Security.LabelRates
import ShrincsGolfCandidate.Caps2833.Security.CoinTable

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Security.CacheWalk
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open F5_2871.Spec (findCtrAux)
open F5_2871.Selective (findCtrAux_spec' findCtrAux_none')
open Advance (Answer Counter Answers hmsgAccept)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
abbrev Good:={a:Answer // hmsgAccept a=true}

noncomputable def first (base:Answers) : Option Counter :=
  (findCtrAux (fun c=>hmsgAccept (base (Fin.ofNat _ c))) (2^25) 0).map (Fin.ofNat _)

theorem first_good {base:Answers} {k:Counter} (hit:first base=some k) : hmsgAccept (base k)=true := by
  unfold first at hit
  cases h:findCtrAux (fun c=>hmsgAccept (base (Fin.ofNat _ c))) (2^25) 0 with
  | none=>rw [h] at hit; contradiction
  | some c=>
    simp only [h,Option.map_some,Option.some.injEq] at hit
    rw [←hit];exact (findCtrAux_spec' _ _ _ _ h).1

theorem first_same {a b:Answers} (bits:∀ c:Counter,hmsgAccept (a c)=hmsgAccept (b c)) : first a=first b := by
  unfold first
  congr 2
  funext c;exact bits _

noncomputable def swapRow (base:Answers) (g:Good) : Answers×Good :=
  match h:first base with
  | none=>(base,g)
  | some k=>(Function.update base k g.val,⟨base k,first_good h⟩)

theorem swap_none {base:Answers} (g:Good) (h:first base=none) : swapRow base g=(base,g) := by
  unfold swapRow
  split
  · rfl
  · rename_i k x;rw [h] at x;cases x

theorem swap_some {base:Answers} (g:Good) {k:Counter} (h:first base=some k) :
    swapRow base g=(Function.update base k g.val,⟨base k,first_good h⟩) := by
  unfold swapRow
  split
  · rename_i x;rw [h] at x;cases x
  · rename_i c x;have eq:=Option.some.inj (x.symm.trans h);subst c;rfl

theorem swapRow_accept (base:Answers) (g:Good) (c:Counter) :
    hmsgAccept ((swapRow base g).1 c)=hmsgAccept (base c) := by
  classical
  cases h:first base with
  | none=>rw [swap_none g h]
  | some k=>
    rw [swap_some g h]
    change hmsgAccept (Function.update base k g.val c)=_
    by_cases e:c=k
    · subst c;rw [Function.update_self,g.property,first_good h]
    · rw [Function.update_of_ne e]

theorem swapRow_first (base:Answers) (g:Good) : first (swapRow base g).1=first base :=
  first_same (swapRow_accept base g)

theorem swapRow_involutive : Function.Involutive (fun v:Answers×Good=>swapRow v.1 v.2) := by
  classical
  rintro ⟨base,g⟩
  change swapRow (swapRow base g).1 (swapRow base g).2=(base,g)
  cases h:first base with
  | none=>rw [swap_none g h];exact swap_none _ h
  | some k=>
    have eq:=swapRow_first base g
    rw [swap_some g h,h] at eq
    rw [swap_some g h,swap_some _ eq]
    apply Prod.ext
    · funext c
      by_cases e:c=k
      · subst c;exact Function.update_self _ _ _
      · simp only [Function.update_of_ne e]
    · apply Subtype.ext;exact Function.update_self _ _ _

noncomputable def rowEquiv : Answers×Good ≃ Answers×Good where
  toFun v:=swapRow v.1 v.2
  invFun v:=swapRow v.1 v.2
  left_inv:=swapRow_involutive
  right_inv:=swapRow_involutive

/-- The entire product-uniform law is preserved, even when several counters pass. -/
theorem swapRow_count (event:Answers×Good→Prop) :
    Nat.card {v:Answers×Good // event (swapRow v.1 v.2)} = Nat.card {v:Answers×Good // event v} :=
  Nat.card_congr (Equiv.subtypeEquiv rowEquiv (fun _=>Iff.rfl))

theorem unchanged_unless_winner (base:Answers) (g:Good) (c:Counter) (miss:first base≠some c) :
    (swapRow base g).1 c=base c := by
  cases h:first base with
  | none=>rw [swap_none g h]
  | some k=>
    have neq:c≠k:=by rintro rfl;exact miss h
    rw [swap_some g h];exact Function.update_of_ne neq _ _

theorem cached_negative_unchanged (base:Answers) (g:Good) (c:Counter) (reject:hmsgAccept (base c)=false) :
    (swapRow base g).1 c=base c :=
  unchanged_unless_winner base g c (fun h=>Bool.noConfusion (reject.symm.trans (first_good h)))

theorem winner_is_tape (base:Answers) (g:Good) (k:Counter) (win:first base=some k) :
    (swapRow base g).1 k=g.val := by rw [swap_some g win];exact Function.update_self _ _ _

/-- A cache fibre on a single finite H_MSG row. Missing entries are truly unconstrained. -/
abbrev Consistent (cache:Counter→Option Answer) := {t:Answers // ∀ k a, cache k=some a → t k=a}

noncomputable def exposed (cache:Counter→Option Answer) (base:Answers) : Prop :=
  ∃ k,first base=some k ∧ (cache k).isSome=true

private theorem swap_respects {cache:Counter→Option Answer} (base:Consistent cache) (g:Good)
    (fresh:¬exposed cache base.val) : ∀ k a,cache k=some a → (swapRow base.val g).1 k=a := by
  intro k a seen
  have miss:first base.val≠some k:=fun firstK=>fresh ⟨k,firstK,by rw [seen];rfl⟩
  exact (unchanged_unless_winner _ _ _ miss).trans (base.property k a seen)

/-- On an already opened winner the coupling is the identity. On every other fibre
    it exchanges exactly the first accepting answer and the independent good answer. -/
noncomputable def swapCache {cache:Counter→Option Answer} (v:Consistent cache × Good) : Consistent cache × Good := by
  classical
  exact if h:exposed cache v.1.val then v else
    (⟨(swapRow v.1.val v.2).1,swap_respects v.1 v.2 h⟩,(swapRow v.1.val v.2).2)

theorem swapCache_involutive (cache:Counter→Option Answer) : Function.Involutive (swapCache (cache:=cache)) := by
  classical
  rintro ⟨r,g⟩
  by_cases e:exposed cache r.val
  · simp [swapCache,e]
  · let z:=swapRow r.val g
    have same:first z.1=first r.val:=swapRow_first _ _
    have hidden:¬exposed cache z.1:=by unfold exposed;rw [same];exact e
    have twice:swapRow z.1 z.2=(r.val,g):=swapRow_involutive (r.val,g)
    have into : swapCache (r,g)=(⟨z.1,swap_respects r g e⟩,z.2):=dif_neg e
    rw [into]
    change (if _h:exposed cache z.1 then _ else _)=(r,g)
    rw [dif_neg hidden]
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst twice
    · change (swapRow z.1 z.2).2=g
      exact congrArg (fun a:Answers×Good=>a.2) twice

noncomputable def cacheEquiv (cache:Counter→Option Answer) : Consistent cache × Good ≃ Consistent cache × Good :=
  ⟨swapCache,swapCache,swapCache_involutive cache,swapCache_involutive cache⟩

/-- Equality of the probability of every event on a fixed finite memo, without an independence
    assumption about that memo. This form works for tables with no successful counter. -/
theorem conditional_count (cache:Counter→Option Answer) (E:Consistent cache×Good→Prop) :
    Nat.card {x:Consistent cache×Good // E (swapCache x)}=Nat.card {x:Consistent cache×Good // E x} :=
  Nat.card_congr (Equiv.subtypeEquiv (cacheEquiv cache) (fun _=>Iff.rfl))

theorem revealed_winner (cache:Counter→Option Answer) (v:Consistent cache×Good) (k:Counter)
    (firstK:first v.1.val=some k) (hidden:cache k=none) :
    (swapCache v).1.val k=v.2.val := by
  classical
  have off:¬exposed cache v.1.val:=by
    rintro ⟨c,fc,old⟩
    have eq:=Option.some.inj (fc.symm.trans firstK)
    subst c;rw [hidden] at old;cases old
  unfold swapCache
  rw [dif_neg off]
  exact winner_is_tape _ _ k firstK

/-- Every conflicting memo entry necessarily contains an accepting raw answer. -/
theorem bad_requires_prior_accept {cache:Counter→Option Answer} {r:Consistent cache} (bad:exposed cache r.val) :
    ∃ c a,cache c=some a ∧ hmsgAccept a=true := by
  obtain ⟨c,fc,seen⟩:=bad
  cases he:cache c with
  | none=>rw [he] at seen;cases seen
  | some a=>exact ⟨c,a,he,(congrArg hmsgAccept (r.property _ _ he)).symm.trans (first_good fc)⟩

abbrev Memo:=Counter→Option Answer
def overlay (memo:Memo) (a:Answers) : Answers := fun c=>(memo c).getD (a c)

private theorem first_exists {a:Answers} {k:Counter} (yes:hmsgAccept (a k)=true) : ∃ j,first a=some j := by
  unfold first
  cases h:findCtrAux (fun c=>hmsgAccept (a (Fin.ofNat _ c))) (2^25) 0 with
  | some j=>exact ⟨_,rfl⟩
  | none=>
    have hk:=findCtrAux_none' _ _ _ h k.val (Nat.zero_le _) (by exact k.isLt)
    have ident:Fin.ofNat (2^25) k.val=k:=by apply Fin.ext;exact Nat.mod_eq_of_lt k.isLt
    rw [ident,yes] at hk
    cases hk

noncomputable def transplant (memo:Memo) (a:Answers) : Answers :=
  match first (overlay memo a),first a with
  | some k,some j=> if memo k=none then a ∘ Equiv.swap k j else a
  | _,_=>a

theorem transplant_accept (memo:Memo) (a:Answers) (c:Counter) :
    hmsgAccept (transplant memo a c)=hmsgAccept (a c) := by
  classical
  cases hk:first (overlay memo a) with
  | none=>simp [transplant,hk]
  | some k=>
    cases hj:first a with
    | none=>simp [transplant,hk,hj]
    | some j=>
      by_cases unseen:memo k=none
      · have kyes:=first_good hk
        simp only [overlay,unseen,Option.getD_none] at kyes
        have jyes:=first_good hj
        by_cases ck:c=k
        · subst c;simp [transplant,hk,hj,unseen,kyes,jyes]
        · by_cases cj:c=j
          · subst c;simp [transplant,hk,hj,unseen,kyes,jyes]
          · simp [transplant,hk,hj,unseen,Equiv.swap_apply_of_ne_of_ne ck cj]
      · simp [transplant,hk,hj,unseen]

theorem overlay_accept {a b:Answers} (memo:Memo)
    (eq:∀c,hmsgAccept (a c)=hmsgAccept (b c)) :
    ∀c,hmsgAccept (overlay memo a c)=hmsgAccept (overlay memo b c) := by
  intro c;unfold overlay;cases memo c with
  | none=>exact eq c
  | some _=>rfl

theorem transplant_involutive (memo:Memo) : Function.Involutive (transplant memo) := by
  classical
  intro a
  have h₁:=first_same (transplant_accept memo a)
  have h₂:=first_same (overlay_accept memo (transplant_accept memo a))
  unfold transplant at h₁ h₂ ⊢
  cases hk:first (overlay memo a) <;> cases hj:first a <;> simp only [hk,hj] at h₁ h₂ ⊢
  rename_i k j
  by_cases unseen:memo k=none
  · simp only [unseen,if_true] at h₁ h₂ ⊢
    simp only [h₂,h₁,unseen,if_true]
    funext c;exact congrArg a (Equiv.swap_apply_self _ _ _)
  · simp only [unseen,if_false] at h₁ h₂ ⊢
    simp [hk,hj,unseen]

noncomputable def transplantEquiv (memo:Memo) : Answers ≃ Answers :=
  ⟨transplant memo,transplant memo,transplant_involutive memo,transplant_involutive memo⟩

/-- Every fresh full table remains exactly uniform after exchanging the two accepting
    coordinates. Cached cells are then read through the ordinary memo overlay. -/
theorem transplant_law (memo:Memo) :
    𝒮[(overlay memo ∘ transplant memo) <$> ($ᵗ Answers)] =
    𝒮[overlay memo <$> ($ᵗ Answers)] := by
  have uniform:=evalSPMF_map_bijective_uniform_cross Answers (transplantEquiv memo) (transplantEquiv memo).bijective
  have mapped:=congrArg (fun d:SPMF Answers=>overlay memo <$> d) uniform
  simpa only [←evalSPMF_map,Functor.map_map,transplantEquiv,Equiv.coe_fn_mk,Function.comp_def] using mapped

noncomputable def conflict (memo:Memo) (a:Answers):Prop := exposed memo (overlay memo a)

/-- On the bad branch use the unmodified offline tape. This keeps every actual opening
    below a member of the independent tape's signing history, including bad runs. -/
noncomputable def blindRow (memo:Memo) (a:Answers):Answers := by
  classical
  exact if conflict memo a then a else overlay memo (transplant memo a)

theorem blindRow_covered (memo:Memo) (a:Answers) (k:Counter) (win:first (blindRow memo a)=some k) :
    ∃ j, first a=some j ∧ blindRow memo a k=a j := by
  classical
  by_cases bad:conflict memo a
  · exact ⟨k,by simpa [blindRow,bad] using win,by simp [blindRow,bad]⟩
  · rw [blindRow,if_neg bad] at win ⊢
    have kfirst:first (overlay memo a)=some k:=(first_same (overlay_accept memo (transplant_accept memo a))).symm.trans win
    have unseen:memo k=none:=by
      cases e:memo k with
      | none=>rfl
      | some v=>exact (bad ⟨k,kfirst,by rw [e];rfl⟩).elim
    have kyes:=first_good kfirst
    simp only [overlay,unseen,Option.getD_none] at kyes
    obtain ⟨j,jfirst⟩:=first_exists kyes
    exact ⟨j,jfirst,by simp [overlay,unseen,transplant,kfirst,jfirst]⟩

theorem overlay_overlay (memo:Memo) (a:Answers) : overlay memo (overlay memo a)=overlay memo a := by
  funext c
  unfold overlay
  cases memo c <;> rfl

/-- The row that the signer installs is predicted exactly when the offline row is. -/
theorem conflict_blindRow (memo:Memo) (a:Answers) : conflict memo (blindRow memo a) ↔ conflict memo a := by
  classical
  by_cases bad:conflict memo a
  · simp [blindRow,bad]
  · have eq:blindRow memo a=overlay memo (transplant memo a):=by simp [blindRow,bad]
    have same:first (overlay memo (transplant memo a))=first (overlay memo a):=
      first_same (overlay_accept memo (transplant_accept memo a))
    rw [eq]
    unfold conflict exposed
    rw [overlay_overlay,same]

/-- Off the bad event the installed row keeps every memoised answer. -/
theorem blindRow_keeps (memo:Memo) (a:Answers) (safe:¬conflict memo a) (c:Counter) (v:Answer)
    (seen:memo c=some v) : blindRow memo a c=v := by
  classical
  simp [blindRow,safe,overlay,seen]


/-- The basis of the cache-conflict price is exactly the first physical accepting SHA answer. -/
theorem first_before {base : Answers} {k : Counter} (hit : first base = some k) (c : Counter)
    (lt : c.val < k.val) : hmsgAccept (base c) = false := by
  unfold first at hit
  cases h : findCtrAux (fun c => hmsgAccept (base (Fin.ofNat _ c))) (2 ^ 25) 0 with
  | none => rw [h] at hit; contradiction
  | some x =>
    simp only [h, Option.map_some, Option.some.injEq] at hit
    have spec := findCtrAux_spec' _ _ _ _ h
    have xlt : x < 2 ^ 25 := by simpa only [Nat.zero_add] using spec.2.2.1
    have kval : k.val = x := by
      rw [← hit]
      exact Nat.mod_eq_of_lt xlt
    have rej := spec.2.2.2 c.val (Nat.zero_le _) (by rw [← kval]; exact lt)
    have ident : Fin.ofNat (2 ^ 25) c.val = c := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt c.isLt
    rw [ident] at rej
    exact rej

theorem first_iff (a:Answers) (k:Counter) : first a=some k ↔ Advance.First a k := by
  constructor
  · intro run;exact ⟨first_good run,first_before run⟩
  · intro ok
    obtain ⟨j,h⟩:=first_exists ok.1
    have hjk:j=k:=by
      apply Fin.ext
      by_contra diff
      rcases lt_or_gt_of_ne diff with gt|lt
      · have no:=ok.2 j gt;rw [first_good h] at no;cases no
      · have no:=first_before h k lt;rw [ok.1] at no;cases no
    simpa only [hjk] using h

theorem conflict_physical (memo:Memo) (a:Answers) : conflict memo a ↔ Advance.conflict memo a := by
  unfold conflict exposed Advance.conflict
  exact exists_congr (fun k=>and_congr_left (fun _=>first_iff (overlay memo a) k))

theorem search_physical (h:Hash) (msg:Message) (seed:Answer) (a:Answers)
   (answers:∀c:Counter, h (Advance.cellQuery msg seed c)=a c) {k:Counter} (hit:first a=some k) :
   ∃d, Forest.decode (a k)=some d ∧ Forest.seekSalt (m:=Id) h msg (Forest.initialSalt seed) 0 (2^25)=
      some (Forest.initialSalt seed^^^k.val,k.val+1,d) := by
   have row:FirstHit.row h msg (Forest.initialSalt seed) 0 (2^25)=a := by
     funext c;change h (Forest.hmsgQuery (Forest.initialSalt seed^^^(0+c.val)) msg)=a c
     rw [Nat.zero_add];exact answers c
   have one:= (first_iff a k).mp hit
   have valid: FirstHit.IsFirst (FirstHit.row h msg (Forest.initialSalt seed) 0 (2^25)) k := by
     rw [row];exact one
   obtain ⟨d,hd,done⟩:=FirstHit.seek_on_fiber h msg (Forest.initialSalt seed) (2^25) k valid
   refine ⟨d,?_,done⟩
   change Forest.decode (h (Advance.cellQuery msg seed k))=some d at hd
   rwa [answers] at hd

#print axioms transplant_law
#print axioms cacheEquiv
#print axioms search_physical
end ShrincsGolfCandidate.Caps2833.Security.CacheWalk
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.CacheWalk
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Forest
open Advance (Answer Counter Answers hmsgAccept)
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

abbrev Pool (n:Nat) := Fin n → Good

def pledged (m:Memo) (a:Answers) (v:Good) : Answers := blindRow m (swapRow a v).1

/-- Even if the prefix overlaps a previous HMSG query or the signing strategy
selects a row after previous replies, any result is the assigned accepted word. -/
theorem pledged_winner (m:Memo) (a:Answers) (v:Good) (k:Counter) (win:first (pledged m a v)=some k) :
  pledged m a v k=v.val := by
  obtain ⟨j,atj,raw⟩:=blindRow_covered m (swapRow a v).1 k win
  rw [swapRow_first] at atj
  unfold pledged
  rw [swap_some v atj] at raw ⊢
  exact raw.trans (Function.update_self ..)

def receiptOf (g:Good) := ForestReceipt.receipt ((decode g.val).get g.property)

theorem pool_receipt {n:Nat} (pool:Pool n) (i:Fin n) (m:Memo) (a:Answers) (k:Counter) (d:Decoded)
   (win:first (pledged m a (pool i))=some k) (accepted:decode (pledged m a (pool i) k)=some d) :
  ForestReceipt.receipt d∈List.ofFn (fun j=>receiptOf (pool j)) := by
  apply List.mem_ofFn.mpr;refine ⟨i,?_⟩
  rw [pledged_winner m a (pool i) k win] at accepted
  unfold receiptOf
  exact congrArg ForestReceipt.receipt (Option.some.inj (((decode (pool i).val).some_get _).trans accepted))

/-- One shuffle per signing index, including unused indexes, retains the complete
uniform table; every independently assigned accepted word can be used at most
as the chosen row's original first hit. -/
def poolShuffle (n:Nat) : (Fin n→Answers×Good) ≃ (Fin n→Answers×Good) :=
  Equiv.piCongrRight (fun _=>rowEquiv)

theorem pool_law (n:Nat) (event:(Fin n→Answers×Good)→Prop) :
  Nat.card {t:Fin n→Answers×Good // event (poolShuffle n t)}=Nat.card {t:Fin n→Answers×Good // event t} :=
  Nat.card_congr (Equiv.subtypeEquiv (poolShuffle n) (fun _=>Iff.rfl))

#print axioms pledged_winner
#print axioms pool_receipt
#print axioms pool_law
end
end ShrincsGolfCandidate.Caps2833.Security.CacheWalk
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PacketWords
open ShrincsGolf F5Caps2833.OracleSites F5Caps2833.PublicOracle F5Caps2833.PacketLaw F5Caps2837.PrivateGroup Logical
set_option autoImplicit false
noncomputable section

abbrev SeedCoord := Σ p:Packet, Fin (group (shape p))

/-- The independent private family is exactly one label per physical packet slot. -/
def coordinates : Family ≃ (SeedCoord → Fin Logical.ChainSize) where
  toFun f x := f x.1 x.2
  invFun v p i := v ⟨p,i⟩
  left_inv _ := rfl
  right_inv _ := rfl

abbrev Requests := SecretKey → Nat → Query

def coordinate (loc:Location) (qs:Requests) (reachable:∃p,Reaches p loc qs) : SeedCoord :=
  ⟨reachable.choose,loc.slot,reachable.choose_spec.2.1⟩

theorem fetch_coordinate (f:Family) (loc:Location) (qs:Requests) (reachable:∃p,Reaches p loc qs) :
  fetch f loc qs=(coordinates f (coordinate loc qs reachable)).val := by
  classical
  unfold fetch
  rw [dif_pos reachable];rfl

private theorem first_lt (p:Packet) : 0<blocks (shape p) := by cases shape p <;> decide

theorem first_frame (loc:Location) (qs:Requests) (re:∃p,Reaches p loc qs) (k:SecretKey) :
  let p:=(coordinate loc qs re).1
  F5Caps2833.OracleSites.query (Salt.halves k).1 (pointAt p ⟨0,first_lt p⟩)=qs k 0 :=
  re.choose_spec.2.2 k ⟨0,first_lt _⟩

/-- A repeated blind seed query necessarily uses the same slot of the same
physical packet, including its initial SHA frame. -/
theorem coordinate_same {a b:Location} {f g:Requests}
   (ra:∃p,Reaches p a f) (rb:∃p,Reaches p b g) (eq:coordinate a f ra=coordinate b g rb) :
   a.size=b.size ∧ a.slot=b.slot ∧ ∀k,f k 0=g k 0 := by
  let pa:=coordinate a f ra
  let pb:=coordinate b g rb
  have p:pa.1=pb.1:=congrArg Sigma.fst eq
  have s:a.slot=b.slot:=congrArg (fun x:SeedCoord=>x.2.val) eq
  have sa:group (shape pa.1)=a.size:=ra.choose_spec.1
  have sb:group (shape pb.1)=b.size:=rb.choose_spec.1
  refine ⟨sa.symm.trans ((congrArg (fun t=>group (shape t)) p).trans sb),s,?_⟩
  intro k
  exact (first_frame a f ra k).symm.trans ((congrArg (fun x:Packet=>F5Caps2833.OracleSites.query
      (Salt.halves k).1 (pointAt x ⟨0,first_lt x⟩)) p).trans (first_frame b g rb k))

#print axioms fetch_coordinate
#print axioms coordinate_same
end
end ShrincsGolfCandidate.Caps2833.Security.PacketWords
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.RawCalls
open ShrincsGolf OracleComp OracleSpec F5_2871.SecTransfer Logical Signer PacketWords
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

private theorem follow {A B:Type} (h:Hash) {a b:OracleComp HashSpec A} (first:Erases h a b)
    {f g:A→OracleComp HashSpec B} (next:∀v,Erases h (f v) (g v)) : Erases h (a >>= f) (b >>= g) :=
    Erases.next h first (next _)

theorem sign_calls (h:Hash) (sk:SecretKey) (msg:Message) :
   calls h (Labelled.signer (Labelled.realSeeds h sk) (familyOf (JointCells.raw h sk)) msg)≤calls h (signProgram sk msg) := by
   apply Erases.cost
   unfold Labelled.signer signProgram
   apply follow h (forest_calls h sk _ msg (used_guards h sk))
   intro v
   cases v with
   | none=>exact Erases.same ..
   | some f=>
      simp only [afterForest]
      apply follow h (ht_calls h sk _ f.decode.position f.claim (used_starts h sk f.decode.position))
      intro t
      exact Erases.same ..

#print axioms sign_calls
end
end ShrincsGolfCandidate.Caps2833.Security.RawCalls
end

section
#print axioms ShrincsGolfCandidate.Caps2833.Security.RawCalls.sign_calls
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant
open ShrincsGolf F5Caps2833.OracleSites F5Caps2833.PublicOracle PacketWords PacketHybrid
open F5_2871.SecPlanting
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
local instance finiteCoord : Fintype SeedCoord := Sigma.instFintype
local instance finiteAddr : Fintype Address := instFintypeProd _ _
abbrev Vertex := SeedCoord ⊕ Address
local instance finiteVertex : Fintype Vertex := instFintypeSum _ _
abbrev Source := (SeedCoord→Fin Logical.ChainSize) × Words Address
abbrev Spare := Words SeedCoord × (Address→Fin Logical.ChainSize)

def rearrange : Blind.Table Vertex ≃ Source × Spare where
  toFun t := ((fun i=>(t (.inl i)).2,fun j=>(t (.inr j)).1),fun i=>(t (.inl i)).1,fun j=>(t (.inr j)).2)
  invFun v := Sum.elim (fun i=>(v.2.1 i,v.1.1 i)) (fun j=>(v.1.2 j,v.2.2 j))
  left_inv t := by funext v;cases v <;>rfl
  right_inv _ := rfl

def familyAt (t:Blind.Table Vertex) := coordinates.symm (fun i=>(t (.inl i)).2)
def publicAt (t:Blind.Table Vertex) : Words Address :=fun i=>(t (.inr i)).1

/-- The extra unused component at each site can be drawn independently: the
logical games see exactly the original independent packets and raw public words. -/
theorem table_average [Fintype (Blind.Table Vertex)] [Fintype (SeedCoord→Fin Logical.ChainSize)]
    [Fintype (Words Address)] [Fintype (Words SeedCoord)] [Fintype (Address→Fin Logical.ChainSize)]
    [Fintype Family] (f:Family→Words Address→ℚ) :
  mean (fun t:Blind.Table Vertex=>f (familyAt t) (publicAt t))=mean (fun l:Family=>mean (f l)) := by
  let view (a:Source):=f (coordinates.symm a.1) a.2
  calc
   _ = mean (fun v:Source×Spare=>view v.1) := mean_equiv rearrange _
   _ = mean view := mean_fst view
   _ = mean (fun s:SeedCoord→Fin Logical.ChainSize=>mean (f (coordinates.symm s))) := mean_prod (fun s g=>f (coordinates.symm s) g)
   _ = _ := mean_equiv coordinates.symm (fun l=>mean (f l))

theorem seed_at (t:Blind.Table Vertex) (loc:Logical.Location) (qs:Requests) (reachable:∃p,Reaches p loc qs) :
  fetch (familyAt t) loc qs=(t (.inl (coordinate loc qs reachable))).2.val :=
  fetch_coordinate (familyAt t) loc qs reachable

#print axioms table_average
#print axioms seed_at
end
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Blind
open ShrincsGolf
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
/-- The output site and inputs decoded from an addressed public hash query. -/
structure Frame (D : Type) where
  site : D
  inputs : List (D × Label)

inductive Inspection (D : Type) where
  | known
  | different
  | guess (site : D) (value : Label)

def inspect {D : Type} (seen : Record D) : List (D × Label) → Inspection D
  | [] => .known
  | (d, x) :: rest =>
    match seen d with
    | none => .guess d x
    | some y => if x.Matches y then inspect seen rest else .different

variable {D : Type}

def Visible (seen : Record D) (p : D × Label) : Prop :=
  ∃ x, seen p.1 = some x ∧ p.2.Matches x

/-- Labels known to the blind interpreter are always their planted values. -/
def Sound (g : Table D) (seen : Record D) : Prop :=
  ∀ d x, seen d = some x → x = g d

def Frame.Matches (f : Frame D) (g : Table D) : Prop :=
  ∀ p ∈ f.inputs, p.2.Matches (g p.1)

theorem inspect_known {g : Table D} {seen : Record D} (sound : Sound g seen)
    {xs : List (D × Label)} (h : inspect seen xs = .known) :
    ∀ p ∈ xs, Visible seen p ∧ p.2.Matches (g p.1) := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    obtain ⟨d, x⟩ := p
    cases hs : seen d with
    | none => simp [inspect, hs] at h
    | some y =>
      by_cases he : x.Matches y
      · simp only [inspect, hs, if_pos he] at h
        intro p hp
        rcases List.mem_cons.mp hp with rfl | ht
        · exact ⟨⟨y, hs, he⟩, sound d y hs ▸ he⟩
        · exact ih h p ht
      · simp [inspect, hs, he] at h

theorem inspect_different {g : Table D} {seen : Record D} (sound : Sound g seen)
    {xs : List (D × Label)} (h : inspect seen xs = .different) :
    ¬ ∀ p ∈ xs, p.2.Matches (g p.1) := by
  induction xs with
  | nil => cases h
  | cons p xs ih =>
    obtain ⟨d, x⟩ := p
    cases hs : seen d with
    | none => simp [inspect, hs] at h
    | some y =>
      by_cases he : x.Matches y
      · simp only [inspect, hs, if_pos he] at h
        exact fun hall => ih h fun p hp => hall p (List.mem_cons_of_mem _ hp)
      · exact fun hall => he ((sound d y hs).symm ▸ hall _ (List.mem_cons_self ..))

theorem inspect_guess {seen : Record D} {xs : List (D × Label)}
    {d : D} {x : Label} (h : inspect seen xs = .guess d x) :
    seen d = none ∧ (d, x) ∈ xs := by
  induction xs with
  | nil => cases h
  | cons p xs ih =>
    obtain ⟨e, y⟩ := p
    cases hs : seen e with
    | none =>
      simp only [inspect, hs, Inspection.guess.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hs, List.mem_cons_self ..⟩
    | some z =>
      by_cases he : y.Matches z
      · simp only [inspect, hs, if_pos he] at h
        exact ⟨(ih h).1, List.mem_cons_of_mem _ (ih h).2⟩
      · simp [inspect, hs, he] at h


#print axioms inspect_known
#print axioms inspect_different
#print axioms inspect_guess
end
end ShrincsGolfCandidate.Caps2833.Security.Blind
end
