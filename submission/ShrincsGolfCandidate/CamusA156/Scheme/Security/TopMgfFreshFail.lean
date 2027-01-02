-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Security.TopMgfKey
import ShrincsGolfCandidate.CamusA156.Scheme.Security.PolySigner
import ShrincsGolfCandidate.CamusA156.Scheme.Security.VirtualMatcher
import ShrincsGolfCandidate.CamusA156.Scheme.Security.SupplyCursor
import ShrincsGolfCandidate.Upstream.MatchPairs
import ShrincsGolfCandidate.CamusA156.Scheme.Security.HardPath
import ShrincsGolfCandidate.CamusA156.Scheme.Security.VirtualPushforward
import ShrincsGolfCandidate.CamusA156.Scheme.Security.TiltTreeShort
import ShrincsGolfCandidate.CamusA156.Scheme.Security.EarlyFalling
import ShrincsGolfCandidate.CamusA156.Scheme.Security.StoppedPrefix
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
set_option exponentiation.threshold 22000
set_option maxHeartbeats 900000
set_option maxRecDepth 30000
section
noncomputable section
namespace A156.TopMgf
open A156.Flow A156.Sampling A156.Window A156.Virtual A156.P2
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Cost
theorem zSignHi_ge_one_real : (1 : ℝ) ≤ (zSignHi : ℝ):=by
 exact_mod_cast zSignHi_ge_one
theorem zKeyHi_ge_one_real : (1 : ℝ) ≤ (zKeyHi : ℝ):=by
 exact_mod_cast zKeyHi_ge_one
theorem zSignHi_mul_S_le : (zSignHi : ℝ) * S ≤ (0x1000031af0c2a2293 : ℕ):=by
 have hrat : zSignHi * (S : Rat) ≤ ((0x1000031af0c2a2293 : ℕ) : Rat):=by
  decide +kernel
 have hreal : ((zSignHi * (S : Rat) : Rat) : ℝ) ≤
   (((0x1000031af0c2a2293 : ℕ) : Rat) : ℝ):=Rat.cast_le.mpr hrat
 simpa only [Rat.cast_mul,Rat.cast_natCast] using hreal
theorem zKeyHi_mul_S_le : (zKeyHi : ℝ) * S ≤ (0x10001d6be98a2b0ac : ℕ):=by
 have hrat : zKeyHi * (S : Rat) ≤ ((0x10001d6be98a2b0ac : ℕ) : Rat):=by
  decide +kernel
 have hreal : ((zKeyHi * (S : Rat) : Rat) : ℝ) ≤
   (((0x10001d6be98a2b0ac : ℕ) : Rat) : ℝ):=Rat.cast_le.mpr hrat
 simpa only [Rat.cast_mul,Rat.cast_natCast] using hreal
theorem mo_top_sign :
  Mo (project 120) residue (zSignHi : ℝ) (shape (Frozen.htShape 3)) 1 ≤
   (0x1035210b0d58e14c4 : ℝ) / S :=
 mo_top_sign_of_rate zSignHi_ge_one_real zSignHi_mul_S_le
theorem mo_top_key :
  Mo (project 120) residue (zKeyHi : ℝ) (shape (Frozen.htShape 3)) 1 ≤
   (0x121460ae5536c6a35 : ℝ) / S :=
 mo_top_key_of_rate zKeyHi_ge_one_real zKeyHi_mul_S_le
theorem zSignHi_pow_hard_le_rat : zSignHi ^ 120000 ≤ (65536 : Rat):=by
 have h:=pow_le_of_dyadicUp (b:=zSignHi) (base:=zSignHiNum) (n:=120000)
  (tn:=65536) (td:=1) zSignHi_nonneg Rat.le_refl (by decide) (by decide +kernel)
 have h1 : ((65536 : Nat) : Rat) / ((1 : Nat) : Rat)=(65536 : Rat):=by decide +kernel
 rwa [h1] at h
theorem zKeyHi_pow_hard_le_rat : zKeyHi ^ 120000 ≤ (65536 : Rat):=by
 have h:=pow_le_of_dyadicUp (b:=zKeyHi) (base:=zKeyHiNum) (n:=120000)
  (tn:=65536) (td:=1) zKeyHi_nonneg Rat.le_refl (by decide) (by decide +kernel)
 have h1 : ((65536 : Nat) : Rat) / ((1 : Nat) : Rat)=(65536 : Rat):=by decide +kernel
 rwa [h1] at h
theorem sign_target_le_pow_rat :
  (0x1035210b0d58e14c5 : Rat) / (S : Rat) ≤ zSignHi ^ (a156RowBlocks 0 - 390679):=by
 have hexp : a156RowBlocks 0 - 390679=4353:=by decide
 rw [hexp]
 exact le_pow_of_dyadicLo (b:=zSignHi) (base:=zSignHiNum) (n:=4353)
  (tn:=0x1035210b0d58e14c5) (td:=S) Rat.le_refl (by decide) (by decide +kernel)
theorem key_target_le_pow_rat :
  (0x121460ae5536c6a36 : Rat) / (S : Rat) ≤ zKeyHi ^ (KEYGEN_TOP_BLOCKS - 390679):=by
 have hexp : KEYGEN_TOP_BLOCKS - 390679=4356:=by decide
 rw [hexp]
 exact le_pow_of_dyadicLo (b:=zKeyHi) (base:=zKeyHiNum) (n:=4356)
  (tn:=0x121460ae5536c6a36) (td:=S) Rat.le_refl (by decide) (by decide +kernel)
theorem fallback_tail_le_inv_S :
  ((0x7c3cc70066000000000000067 : ℝ) / 2 ^ 200) * 65536 ≤ (1 : ℝ) / S:=by
 unfold S
 norm_num
theorem top_sign_numeric :
  Mo (project 120) residue (zSignHi : ℝ) (shape (Frozen.htShape 3)) 1 +
   ((0x7c3cc70066000000000000067 : ℝ) / 2 ^ 200) * (zSignHi : ℝ) ^ 120000 ≤
   ((zSignHi ^ (a156RowBlocks 0 - 390679) : Rat) : ℝ):=by
 have hpow : (zSignHi : ℝ) ^ 120000 ≤ 65536:=by
  have h:=Rat.cast_le (K := ℝ).mpr zSignHi_pow_hard_le_rat
  simpa only [Rat.cast_pow,Rat.cast_ofNat] using h
 have htgt : (0x1035210b0d58e14c5 : ℝ) / S ≤
   ((zSignHi ^ (a156RowBlocks 0 - 390679) : Rat) : ℝ):=by
  have h:=Rat.cast_le (K := ℝ).mpr sign_target_le_pow_rat
  simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using h
 have htail : ((0x7c3cc70066000000000000067 : ℝ) / 2 ^ 200) * (zSignHi : ℝ) ^ 120000 ≤
   (1 : ℝ) / S :=
  (mul_le_mul_of_nonneg_left hpow (by positivity)).trans fallback_tail_le_inv_S
 have hsum : (0x1035210b0d58e14c4 : ℝ) / S + (1 : ℝ) / S =
   (0x1035210b0d58e14c5 : ℝ) / S:=by
  rw [← add_div]
  norm_num
 exact (add_le_add mo_top_sign htail).trans (hsum.le.trans htgt)
theorem top_key_numeric :
  Mo (project 120) residue (zKeyHi : ℝ) (shape (Frozen.htShape 3)) 1 +
   ((0x7c3cc70066000000000000067 : ℝ) / 2 ^ 200) * (zKeyHi : ℝ) ^ 120000 ≤
   ((zKeyHi ^ (KEYGEN_TOP_BLOCKS - 390679) : Rat) : ℝ):=by
 have hpow : (zKeyHi : ℝ) ^ 120000 ≤ 65536:=by
  have h:=Rat.cast_le (K := ℝ).mpr zKeyHi_pow_hard_le_rat
  simpa only [Rat.cast_pow,Rat.cast_ofNat] using h
 have htgt : (0x121460ae5536c6a36 : ℝ) / S ≤
   ((zKeyHi ^ (KEYGEN_TOP_BLOCKS - 390679) : Rat) : ℝ):=by
  have h:=Rat.cast_le (K := ℝ).mpr key_target_le_pow_rat
  simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using h
 have htail : ((0x7c3cc70066000000000000067 : ℝ) / 2 ^ 200) * (zKeyHi : ℝ) ^ 120000 ≤
   (1 : ℝ) / S :=
  (mul_le_mul_of_nonneg_left hpow (by positivity)).trans fallback_tail_le_inv_S
 have hsum : (0x121460ae5536c6a35 : ℝ) / S + (1 : ℝ) / S =
   (0x121460ae5536c6a36 : ℝ) / S:=by
  rw [← add_div]
  norm_num
 exact (add_le_add mo_top_key htail).trans (hsum.le.trans htgt)
end A156.TopMgf
end
end
section
noncomputable section
namespace A156.Virtual
open A156.Flow A156.Window A156.Sampling
open A156.Frozen (Tr Ctx)
open ShrincsGolfCandidate.Match (Shp)
open ShrincsGolfCandidate.Match.Shp (Inp Orc)
def Cel : Shp→ Type
 | .tip _=>Empty
 | .join _ _ l r=>(Cel l ⊕ Inp Node l) ⊕ (Cel r ⊕ Inp Node r)
noncomputable instance Cel.fin : ∀ s,Fintype (Cel s)
 | .tip _=>inferInstanceAs (Fintype Empty)
 | .join _ _ l r =>
  letI:=Cel.fin l
  letI:=Cel.fin r
  inferInstanceAs (Fintype ((Cel l ⊕ Inp Node l) ⊕ (Cel r ⊕ Inp Node r)))
def ce : ∀ s : Shp,(Cel s→ Answer) ≃ Orc Node Answer s
 | .tip _=>⟨fun _=>(),fun _ e=>e.elim,fun _=>funext fun e=>e.elim,fun _=>rfl⟩
 | .join _ _ l r=>(Equiv.sumArrowEquivProdArrow _ _ Answer).trans
   (((Equiv.sumArrowEquivProdArrow _ _ Answer).trans ((ce l).prodCongr (Equiv.refl _))).prodCongr
    ((Equiv.sumArrowEquivProdArrow _ _ Answer).trans ((ce r).prodCongr (Equiv.refl _))))
variable (h : World) (c : Ctx) (ask : Ask)
def iq : ∀ (t : Tr) (_ _ : Nat),Inp Node (shape t)→ Query
 | .tip r,k,i=>fun n : Fin r=>ask k i n.1 (c.lv k i).1 (c.lv k i).2
 | .join _ _ _ _,k,i=>fun p : Node × Node=>ask k i 0 p.1 p.2
def cq : ∀ (t : Tr) (_ _ : Nat),Cel (shape t)→ Query
 | .tip _,_,_=>fun e=>e.elim
 | .join _ _ l r,k,i=>Sum.elim (Sum.elim (cq l (k - 1) (2 * i)) (iq c ask l (k - 1) (2 * i))) (Sum.elim (cq r (k - 1) (2 * i + 1)) (iq c ask r (k - 1) (2 * i + 1)))
def orcT : ∀ (t : Tr) (_ _ : Nat),Orc Node Answer (shape t) × (Inp Node (shape t)→ Answer)
 | .tip r,k,i=>((),fun n : Fin r=>h (ask k i n.1 (c.lv k i).1 (c.lv k i).2))
 | .join _ _ l r,k,i=>((orcT l (k - 1) (2 * i),orcT r (k - 1) (2 * i + 1)),fun p : Node × Node=>h (ask k i 0 p.1 p.2))
theorem orcT_eq : ∀ (t : Tr) (k i : Nat),orcT h c ask t k i=(ce (shape t) fun x=>h (cq c ask t k i x),fun x=>h (iq c ask t k i x))
 | .tip _,_,_=>rfl
 | .join b n l r,k,i=>by
  rw [orcT,orcT_eq l,orcT_eq r]; rfl
end A156.Virtual
end
end
section
noncomputable section
namespace A156.Virtual
open A156.Flow A156.Window A156.Sampling A156.Trace
open A156.Frozen (Tr Ctx VT St Pick eval addM batchM forL eval_bind eval_pure lone pairs)
open ShrincsGolfCandidate.Match (lon prs)
def entries (g : Pair→ Node) (J : List Pair):=J.map fun p=>(p,g p)
theorem read_entries (g : Pair→ Node) (p : Pair) (J : List Pair) :
   (entries g J).lookup p=if p ∈ J then some (g p) else none:=by
 unfold entries
 induction J with
 | nil=>rfl
 | cons q J ih =>
   rw [List.map_cons,List.lookup_cons,ih]
   by_cases e : p=q
   · subst q; simp
   have ne : (p == q)=false:=by simpa using e
   rw [ne]
   simp [e]
theorem cache_union (h : World) (c : Ctx) (k i : Nat) (g : Pair→ Node)
   (atNode : ∀ p : Pair,eval h (c.ask k i 0 p.1 p.2)=g p)
   (ps J : List Pair) (nd : J.Nodup) :
   ∃ K,eval h (addM c k i ps (entries g J))=entries g K∧K.Nodup ∧
     ∀ x,x ∈ K ↔ x ∈ J∨x ∈ ps:=by
 induction ps generalizing J with
 | nil=>exact ⟨J,rfl,nd,by simp⟩
 | cons p ps ih =>
   rw [addM,read_entries]
   by_cases hp : p ∈ J
   · rw [if_pos hp,if_pos Option.isSome_some]
     obtain ⟨K,stored,distinct,mem⟩:=ih J nd
     refine ⟨K,stored,distinct,fun x => ?_⟩
     rw [mem,List.mem_cons]
     exact ⟨fun t=>t.imp id .inr,fun t=>t.elim .inl fun q =>
       q.elim (fun e => .inl (e ▸ hp)) .inr⟩
   have fresh : (J ++ [p]).Nodup :=
     nd.append (List.nodup_singleton _) (fun _ a b=>hp (List.mem_singleton.mp b ▸ a))
   obtain ⟨K,stored,distinct,mem⟩:=ih _ fresh
   rw [if_neg hp,if_neg (by simp),eval_bind,atNode p]
   have append : entries g J ++ [(p,g p)]=entries g (J ++ [p]):=by
     simp only [entries,List.map_append,List.map_singleton]
   rw [append,stored]
   refine ⟨K,rfl,distinct,fun x => ?_⟩
   rw [mem,List.mem_append,List.mem_singleton,List.mem_cons,or_assoc]
theorem cache_read (h : World) (c : Ctx) (k i : Nat) (g : Pair→ Node)
   (atNode : ∀ p : Pair,eval h (c.ask k i 0 p.1 p.2)=g p) (ps : List Pair) :
   let m:=eval h (addM c k i ps [])
   (∀ p ∈ ps,(m.lookup p).getD 0=g p)∧(m.map Prod.snd).Perm (ps.dedup.map g):=by
 obtain ⟨K,stored,distinct,mem⟩:=cache_union h c k i g atNode ps [] List.nodup_nil
 change eval h (addM c k i ps [])=_ at stored
 dsimp only
 rw [stored]
 have same : K.Perm ps.dedup:=by
   apply (List.perm_ext_iff_of_nodup distinct (List.nodup_dedup _)).mpr
   intro x
   simp only [mem,List.not_mem_nil,false_or,List.mem_dedup]
 constructor
 · intro p present
   rw [read_entries,if_pos ((mem p).mpr (.inr present))]
   rfl
 · unfold entries
   rw [List.map_map]
   exact same.map g
theorem drop_twins {ex other : List Node} (perm : ex.Perm other) (xs : List VT) :
    (lone ex xs).map VT.val=lon other (xs.map VT.val):=by
  unfold lone lon
  rw [List.filter_map]
  simp only [perm.count_eq,Function.comp_def]
theorem match_pairs (b : Nat) (xs ys : List VT) :
  (pairs b xs ys).map Frozen.nodes=prs (Frozen.agree b) (xs.map VT.val) (ys.map VT.val) :=
 (ShrincsGolfCandidate.Match.prs_map VT.val (Frozen.agree b) xs ys).symm
end A156.Virtual
end
end
section
noncomputable section
namespace A156.Virtual
open A156.Flow A156.Window A156.Sampling
open A156.Frozen (Tr Ctx)
open ShrincsGolfCandidate.Match.Shp (Inp Orc)
variable {A B : Type} {floor k i : Nat} {ask : Ask}
def Below (floor : Nat) (ask : Ask) (k i bound : Nat) (q : Query) :=
 ∃ j r n x y,j < bound∧r / 2^(k-j)=i∧safe floor j r n∧q=ask j r n x y
structure Chart (floor : Nat) (ask : Ask) (k i bound : Nat) (q : A→ Query) : Prop where
 below : ∀ a,Below floor ask k i bound (q a)
 inj : Function.Injective q
theorem Below.lift {q : Query} (u : Below floor ask k i (k+1) q) :
    Below floor ask (k+1) (i/2) (k+1) q:=by
  obtain ⟨j,r,n,x,y,lt,loc,range,eq⟩:=u
  refine ⟨j,r,n,x,y,lt,?_,range,eq⟩
  rw [show k+1-j=k-j+1 by omega,Nat.pow_succ,← Nat.div_div_eq_div_mul,loc]
theorem combine (hf : Faithful floor ask)
   {f : A→ Query} {g : B→ Query}
   (left : Chart floor ask k (2*i) (k+1) f)
   (right : Chart floor ask k (2*i+1) (k+1) g) :
   Chart floor ask (k+1) i (k+1) (Sum.elim f g):=by
 constructor
 · rintro (a|b)
   · have h:=(left.below a).lift
     rw [show 2*i/2=i by omega] at h
     exact h
   · have h:=(right.below b).lift
     rw [show (2*i+1)/2=i by omega] at h
     exact h
 apply left.inj.sumElim right.inj
 intro a b eq
 obtain ⟨j,r,n,x,y,_,loc,ran,first⟩:=left.below a
 obtain ⟨j',r',n',x',y',_,loc',ran',last⟩:=right.below b
 rw [first,last] at eq
 obtain ⟨rfl,rfl,_⟩ := hf _ _ _ _ _ _ _ _ _ _ ran ran' eq
 omega
theorem node (c : Ctx) {t : Tr} (ok : Fits floor t k i)
    (z : Inp Node (shape t)) :
    ∃ n x y,safe floor k i n∧iq c ask t k i z=ask k i n x y:=by
  cases t with
  | tip r=>exact ⟨_,_,_,ok z,rfl⟩
  | join b n l r=>exact ⟨_,_,_,ok.2.1,rfl⟩
theorem node_inj (c : Ctx) (hf : Faithful floor ask) {t : Tr} (ok : Fits floor t k i) :
    Function.Injective (iq c ask t k i):=by
  cases t with
  | tip r =>
    intro a b eq
    exact Fin.ext (hf _ _ _ _ _ _ _ _ _ _ (ok a) (ok b) eq).2.2.1
  | join b n l r =>
    intro a b eq
    exact Prod.ext_iff.mpr (hf _ _ _ _ _ _ _ _ _ _ ok.2.1 ok.2.1 eq).2.2.2
theorem extend (c : Ctx) (hf : Faithful floor ask) {t : Tr} (ok : Fits floor t k i)
    {f : A→ Query} (strict : Chart floor ask k i k f) :
    Chart floor ask k i (k+1) (Sum.elim f (iq c ask t k i)):=by
  constructor
  · rintro (a|b)
    · obtain ⟨j,r,n,x,y,h,loc,ran,eq⟩:=strict.below a
      exact ⟨j,r,n,x,y,by omega,loc,ran,eq⟩
    obtain ⟨n,x,y,ran,eq⟩:=node (ask:=ask) c ok b
    exact ⟨k,i,n,x,y,by omega,by simp,ran,eq⟩
  apply strict.inj.sumElim (node_inj c hf ok)
  intro a b eq
  obtain ⟨j,r,n,x,y,h,_,ran,first⟩:=strict.below a
  obtain ⟨n',x',y',ran',last⟩:=node (ask:=ask) c ok b
  rw [first,last] at eq
  have := (hf _ _ _ _ _ _ _ _ _ _ ran ran' eq).1
  omega
end A156.Virtual
end
end
section
noncomputable section
namespace A156.Virtual
open A156.Flow A156.Window A156.Sampling
open A156.Frozen (Tr Ctx)
open ShrincsGolfCandidate.Match.Shp (Inp Orc)
variable {floor : Nat} {ask : Ask}
theorem chart (c : Ctx) (hf : Faithful floor ask) {t : Tr} {k i : Nat}
    (ok : Fits floor t k i) : Chart floor ask k i k (cq c ask t k i):=by
  induction t generalizing k i with
  | tip r=>exact ⟨fun z=>z.elim,fun z=>z.elim⟩
  | join b n l r il ir =>
    rw [Fits] at ok
    cases k with
    | zero=>exact False.elim ((Nat.lt_irrefl 0) ok.1)
    | succ k =>
      rw [cq]
      exact combine hf (extend c hf ok.2.2.1 (il ok.2.2.1))
                       (extend c hf ok.2.2.2 (ir ok.2.2.2))
theorem cq_inj (c : Ctx) (hf : Faithful floor ask) {t : Tr} {k i : Nat}
    (ok : Fits floor t k i) : Function.Injective (cq c ask t k i) :=
  (chart c hf ok).inj
theorem iq_mem (c : Ctx) {ask : Ask} {S : List Query}
    (inside : ∀ k i n x y,ask k i n x y ∈ S)
    (t : Tr) (k i : Nat) (x : Inp Node (shape t)) : iq c ask t k i x ∈ S:=by
  cases t with
  | tip _=>exact inside _ _ _ _ _
  | join _ _ _ _=>exact inside _ _ _ _ _
theorem cq_mem (c : Ctx) {ask : Ask} {S : List Query}
    (inside : ∀ k i n x y,ask k i n x y ∈ S)
    (t : Tr) (k i : Nat) (x : Cel (shape t)) : cq c ask t k i x ∈ S:=by
  induction t generalizing k i with
  | tip _=>exact x.elim
  | join b n l r il ir =>
    rw [cq]
    rcases x with (x|x)|(x|x)
    · exact il _ _ x
    · exact iq_mem c inside _ _ _ x
    · exact ir _ _ x
    · exact iq_mem c inside _ _ _ x
end A156.Virtual
end
end
section
noncomputable section
namespace A156.TopMgf
open A156.Flow A156.Window A156.Sampling A156.Trace A156.Paid A156.P2.Wire
open A156.Frozen (Tr Ctx St Half VT nextM fillM searchM eval)
open A156.Virtual
open ShrincsGolfCandidate.Match
open ShrincsGolfCandidate.Match.Shp (Inp Orc)
theorem agree_eq_eqr (b : Nat) (x y : Node) :
  Frozen.agree b x y=eqr (residue b) x y:=by
 unfold Frozen.agree eqr residue
 apply Bool.eq_iff_iff.mpr
 simp [Fin.ext_iff]
theorem tauH_zero {V : Type} (r : V→ V→ Bool) (xs ys : List V) :
    tauH r xs ys 0=0:=by
  simp [tauH]
theorem tauH_mono {V : Type} (r : V→ V→ Bool) (xs ys : List V) {a b : Nat} (h : a ≤ b) :
    tauH r xs ys a ≤ tauH r xs ys b:=by
  unfold tauH
  exact Finset.card_le_card fun s hs=>by
    simp only [Finset.mem_filter] at hs ⊢
    exact ⟨hs.1,Nat.lt_of_lt_of_le hs.2 h⟩
theorem tauH_le_len {V : Type} (r : V→ V→ Bool) (xs ys : List V) (T : Nat) :
    tauH r xs ys T ≤ xs.length + ys.length:=by
  unfold tauH
  exact (Finset.card_filter_le _ _).trans (by simp)
theorem le_disc_tauH {V : Type} (r : V→ V→ Bool) (xs ys : List V) (T : Nat)
    (h : T ≤ (ShrincsGolfCandidate.Match.disc r xs ys (xs.length + ys.length)).length) :
    T ≤ (ShrincsGolfCandidate.Match.disc r xs ys (tauH r xs ys T)).length:=by
  by_contra hc
  have hle:=tauH_le_len r xs ys T
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · exact Nat.lt_irrefl _ ((lt_tauH r xs ys T _).2 ⟨hlt,Nat.not_le.1 hc⟩)
  · rw [heq] at hc
    exact hc h
theorem vls_len {t : Tr} {o : Orc Node Answer (shape t) × (Inp Node (shape t)→ Answer)}
    (hG : Goodn (project 120) residue (shape t) o.1) :
    (vls (project 120) residue (shape t) o).length=t.cap:=by
  rw [vls,List.length_map,Goodn.len _ _ hG,cap]
theorem take_succ_eq_append {α : Type} (xs : List α) {k : Nat} (hk : k < xs.length) :
    xs.take (k + 1)=xs.take k ++ [xs[k]]:=by
  rw [List.take_add_one,List.getElem?_eq_getElem hk,Option.toList_some]
theorem not_mem_take_of_nodup {α : Type} {xs : List α} (hnd : xs.Nodup) {k : Nat}
    (hk : k < xs.length) : xs[k] ∉ xs.take k:=by
  intro hmem
  rw [List.mem_iff_getElem] at hmem
  obtain ⟨j,hj,hjeq⟩:=hmem
  rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt hk)] at hj
  rw [List.getElem_take] at hjeq
  have hjk:=(List.Nodup.getElem_inj_iff hnd).1 hjeq
  omega
theorem contains_eq_false_of_not_mem {α : Type} [BEq α] [LawfulBEq α] {xs : List α} {x : α}
    (h : x ∉ xs) : xs.contains x=false:=by
  cases hc : xs.contains x with
  | false=>rfl
  | true =>
    exfalso
    exact h (List.mem_of_elem_eq_true hc)
theorem map_filter_val_left (b : Nat) (x : VT) (ys : List VT) :
  ((ys.filter fun y=>Frozen.agree b x.val y.val).map fun y=>(x,y)).map
    (fun p=>(p.1.val,p.2.val)) =
   ((ys.map VT.val).filter fun y=>eqr (residue b) x.val y).map fun y=>(x.val,y):=by
 induction ys with
 | nil=>rfl
 | cons y ys ih =>
  simp only [List.map_cons,List.filter_cons]
  rw [agree_eq_eqr]
  cases eqr (residue b) x.val y.val <;> simp [ih]
theorem map_filter_val_right (b : Nat) (y : VT) (xs : List VT) :
  ((xs.filter fun x=>Frozen.agree b x.val y.val).map fun x=>(x,y)).map
    (fun p=>(p.1.val,p.2.val)) =
   ((xs.map VT.val).filter fun x=>eqr (residue b) x y.val).map fun x=>(x,y.val):=by
 induction xs with
 | nil=>rfl
 | cons x xs ih =>
  simp only [List.map_cons,List.filter_cons]
  rw [agree_eq_eqr]
  cases eqr (residue b) x.val y.val <;> simp [ih]
def costSt : (t : Tr)→ Nat→ Orc Node Answer (shape t)→ Nat
 | .tip _,m,_=>m
 | .join b _ l r,m,o =>
   let τ := tauH (eqr (residue b))
     (vls (project 120) residue (shape l) o.1)
     (vls (project 120) residue (shape r) o.2) m
   m + costSt l ((τ + 1) / 2) o.1.1 + costSt r (τ / 2) o.2.1
theorem costSt_eq_add_lzy : ∀ (t : Tr) (m : Nat) (o : Orc Node Answer (shape t)),
  costSt t m o=m + lzy (project 120) residue (shape t) m o
 | .tip _,m,_=>by simp [costSt,lzy,shape]
 | .join b _ l r,m,o=>by
  dsimp only [costSt,lzy,shape]
  rw [costSt_eq_add_lzy l,costSt_eq_add_lzy r]
  omega
theorem costSt_zero : ∀ (t : Tr) (o : Orc Node Answer (shape t)),costSt t 0 o=0
 | .tip _,_=>rfl
 | .join b _ l r,o=>by
  simp only [costSt,tauH_zero,Nat.zero_add,Nat.zero_div]
  rw [costSt_zero l,costSt_zero r]
def LazyInv (h : World) (c : Ctx) (ask : Ask) : (t : Tr)→ Nat→ Nat→ Nat→ St→ Prop
 | .tip r,k,i,m,.tip seen =>
  m ≤ r∧seen=(vls (project 120) residue (shape (.tip r)) (orcT h c ask (.tip r) k i)).take m
 | .join b n tl tr,k,i,m,.join seen l r xs ys q =>
  let X:=vls (project 120) residue (shape tl) (orcT h c ask tl (k - 1) (2 * i))
  let Y:=vls (project 120) residue (shape tr) (orcT h c ask tr (k - 1) (2 * i + 1))
  let s:=tauH (eqr (residue b)) X Y m
  m ≤ n ∧
  seen.length=m ∧
  seen.map Prod.snd =
   (vls (project 120) residue (shape (.join b n tl tr))
    (orcT h c ask (.join b n tl tr) k i)).take m ∧
  xs.map VT.val=X.take ((s + 1) / 2) ∧
  ys.map VT.val=Y.take (s / 2) ∧
  seen.map Prod.fst ++ q.map (fun p=>(p.1.val,p.2.val)) =
   ShrincsGolfCandidate.Match.disc (eqr (residue b)) X Y s ∧
  LazyInv h c ask tl (k - 1) (2 * i) ((s + 1) / 2) l ∧
  LazyInv h c ask tr (k - 1) (2 * i + 1) (s / 2) r
 | _,_,_,_,_=>False
theorem lazyInv_init (h : World) (c : Ctx) (ask : Ask) :
  ∀ (t : Tr) (k i : Nat),LazyInv h c ask t k i 0 (St.init t)
 | .tip r,_,_=>⟨Nat.zero_le r,rfl⟩
 | .join b n tl tr,k,i=>by
  simp only [St.init,LazyInv,tauH_zero]
  refine ⟨Nat.zero_le n,rfl,rfl,rfl,rfl,rfl,lazyInv_init h c ask tl _ _,
   lazyInv_init h c ask tr _ _⟩
def HalfLazyInv (h : World) (c : Ctx) (ask : Ask) (b : Nat) (tl tr : Tr)
  (k i m s : Nat) (pre : List (Node × Node)) (hf : Half) : Prop :=
 let X:=vls (project 120) residue (shape tl) (orcT h c ask tl (k - 1) (2 * i))
 let Y:=vls (project 120) residue (shape tr) (orcT h c ask tr (k - 1) (2 * i + 1))
 pre.length=m ∧
 hf.xs.map VT.val=X.take ((s + 1) / 2) ∧
 hf.ys.map VT.val=Y.take (s / 2) ∧
 pre ++ hf.q.map (fun p=>(p.1.val,p.2.val)) =
  ShrincsGolfCandidate.Match.disc (eqr (residue b)) X Y s ∧
 LazyInv h c ask tl (k - 1) (2 * i) ((s + 1) / 2) hf.l ∧
 LazyInv h c ask tr (k - 1) (2 * i + 1) (s / 2) hf.r
theorem fillM_lazy (h : World) (c : Ctx) (ask : Ask) (b : Nat) (tl tr : Tr) (k i m : Nat)
   (hc : tl.cap=tr.cap)
   (hGl : Goodn (project 120) residue (shape tl) (orcT h c ask tl (k - 1) (2 * i)).1)
   (hGr : Goodn (project 120) residue (shape tr) (orcT h c ask tr (k - 1) (2 * i + 1)).1)
   (hl_step : ∀ u st (hu : u < tl.cap),
     LazyInv h c ask tl (k - 1) (2 * i) u st→
     ∃ x,(eval h (nextM c tl (k - 1) (2 * i) st)).1=some x ∧
       x.val=(vls (project 120) residue (shape tl) (orcT h c ask tl (k - 1) (2 * i)))[u]'(by
         rw [vls_len hGl]; exact hu) ∧
       LazyInv h c ask tl (k - 1) (2 * i) (u + 1)
         (eval h (nextM c tl (k - 1) (2 * i) st)).2 ∧
       costSt tl u (orcT h c ask tl (k - 1) (2 * i)).1 +
         blocks (play h (nextM c tl (k - 1) (2 * i) st).run).1 ≤
         costSt tl (u + 1) (orcT h c ask tl (k - 1) (2 * i)).1)
   (hr_step : ∀ u st (hu : u < tr.cap),
     LazyInv h c ask tr (k - 1) (2 * i + 1) u st→
     ∃ y,(eval h (nextM c tr (k - 1) (2 * i + 1) st)).1=some y ∧
       y.val=(vls (project 120) residue (shape tr) (orcT h c ask tr (k - 1) (2 * i + 1)))[u]'(by
         rw [vls_len hGr]; exact hu) ∧
       LazyInv h c ask tr (k - 1) (2 * i + 1) (u + 1)
         (eval h (nextM c tr (k - 1) (2 * i + 1) st)).2 ∧
       costSt tr u (orcT h c ask tr (k - 1) (2 * i + 1)).1 +
         blocks (play h (nextM c tr (k - 1) (2 * i + 1) st).run).1 ≤
         costSt tr (u + 1) (orcT h c ask tr (k - 1) (2 * i + 1)).1)
   (pre : List (Node × Node))
   (hreach : m + 1 ≤
     (ShrincsGolfCandidate.Match.disc (eqr (residue b))
       (vls (project 120) residue (shape tl) (orcT h c ask tl (k - 1) (2 * i)))
       (vls (project 120) residue (shape tr) (orcT h c ask tr (k - 1) (2 * i + 1)))
       ((vls (project 120) residue (shape tl) (orcT h c ask tl (k - 1) (2 * i))).length +
        (vls (project 120) residue (shape tr) (orcT h c ask tr (k - 1) (2 * i + 1))).length)).length) :
   ∀ (fuel s : Nat) (hf : Half),
     s ≤ tauH (eqr (residue b))
       (vls (project 120) residue (shape tl) (orcT h c ask tl (k - 1) (2 * i)))
       (vls (project 120) residue (shape tr) (orcT h c ask tr (k - 1) (2 * i + 1))) (m + 1)→
     tauH (eqr (residue b))
       (vls (project 120) residue (shape tl) (orcT h c ask tl (k - 1) (2 * i)))
       (vls (project 120) residue (shape tr) (orcT h c ask tr (k - 1) (2 * i + 1))) (m + 1) - s ≤ fuel→
     HalfLazyInv h c ask b tl tr k i m s pre hf→
     (eval h (fillM b (nextM c tl (k - 1) (2 * i)) (nextM c tr (k - 1) (2 * i + 1)) fuel hf)).1=true ∧
     (eval h (fillM b (nextM c tl (k - 1) (2 * i)) (nextM c tr (k - 1) (2 * i + 1)) fuel hf)).2.q ≠ [] ∧
     HalfLazyInv h c ask b tl tr k i m
       (tauH (eqr (residue b))
         (vls (project 120) residue (shape tl) (orcT h c ask tl (k - 1) (2 * i)))
         (vls (project 120) residue (shape tr) (orcT h c ask tr (k - 1) (2 * i + 1))) (m + 1))
       pre
       (eval h (fillM b (nextM c tl (k - 1) (2 * i)) (nextM c tr (k - 1) (2 * i + 1)) fuel hf)).2 ∧
     costSt tl ((s + 1) / 2) (orcT h c ask tl (k - 1) (2 * i)).1 +
       costSt tr (s / 2) (orcT h c ask tr (k - 1) (2 * i + 1)).1 +
       blocks (play h (fillM b (nextM c tl (k - 1) (2 * i)) (nextM c tr (k - 1) (2 * i + 1)) fuel hf).run).1 ≤
       costSt tl (((tauH (eqr (residue b))
         (vls (project 120) residue (shape tl) (orcT h c ask tl (k - 1) (2 * i)))
         (vls (project 120) residue (shape tr) (orcT h c ask tr (k - 1) (2 * i + 1))) (m + 1)) + 1) / 2)
         (orcT h c ask tl (k - 1) (2 * i)).1 +
       costSt tr ((tauH (eqr (residue b))
         (vls (project 120) residue (shape tl) (orcT h c ask tl (k - 1) (2 * i)))
         (vls (project 120) residue (shape tr) (orcT h c ask tr (k - 1) (2 * i + 1))) (m + 1)) / 2)
         (orcT h c ask tr (k - 1) (2 * i + 1)).1:=by
 have hXlen : (vls (project 120) residue (shape tl) (orcT h c ask tl (k - 1) (2 * i))).length=tl.cap :=
   vls_len hGl
 have hYlen : (vls (project 120) residue (shape tr) (orcT h c ask tr (k - 1) (2 * i + 1))).length=tr.cap :=
   vls_len hGr
 have hτ_le : tauH (eqr (residue b))
     (vls (project 120) residue (shape tl) (orcT h c ask tl (k - 1) (2 * i)))
     (vls (project 120) residue (shape tr) (orcT h c ask tr (k - 1) (2 * i + 1))) (m + 1) ≤
     tl.cap + tr.cap:=by
   have h1:=tauH_le_len (eqr (residue b))
     (vls (project 120) residue (shape tl) (orcT h c ask tl (k - 1) (2 * i)))
     (vls (project 120) residue (shape tr) (orcT h c ask tr (k - 1) (2 * i + 1))) (m + 1)
   omega
 have hτ_disc : m + 1 ≤
     (ShrincsGolfCandidate.Match.disc (eqr (residue b))
       (vls (project 120) residue (shape tl) (orcT h c ask tl (k - 1) (2 * i)))
       (vls (project 120) residue (shape tr) (orcT h c ask tr (k - 1) (2 * i + 1)))
       (tauH (eqr (residue b))
         (vls (project 120) residue (shape tl) (orcT h c ask tl (k - 1) (2 * i)))
         (vls (project 120) residue (shape tr) (orcT h c ask tr (k - 1) (2 * i + 1))) (m + 1))).length :=
   le_disc_tauH _ _ _ _ hreach
 intro fuel
 induction fuel with
 | zero =>
   intro s hf hsτ hfuel hinv
   have hseq : s=tauH (eqr (residue b))
       (vls (project 120) residue (shape tl) (orcT h c ask tl (k - 1) (2 * i)))
       (vls (project 120) residue (shape tr) (orcT h c ask tr (k - 1) (2 * i + 1))) (m + 1):=by
     omega
   subst hseq
   obtain ⟨hpre,hxs,hys,hdisc,hLl,hLr⟩:=hinv
   have hq_ne : hf.q ≠ []:=by
     intro hq
     have hlen:=congrArg List.length hdisc
     simp only [hq,List.map_nil,List.append_nil,hpre] at hlen
     omega
   have hne : (!hf.q.isEmpty)=true:=by
     cases hq : hf.q with
     | nil=>exact False.elim (hq_ne hq)
     | cons _ _=>rfl
   have hfill0 : fillM b (nextM c tl (k - 1) (2 * i)) (nextM c tr (k - 1) (2 * i + 1)) 0 hf =
       pure (!hf.q.isEmpty,hf):=rfl
   rw [hfill0,Frozen.eval_pure,coreJob_pure_blocks,Nat.add_zero]
   exact ⟨hne,hq_ne,⟨hpre,hxs,hys,hdisc,hLl,hLr⟩,Nat.le_refl _⟩
 | succ fuel ih =>
   intro s hf hsτ hfuel hinv
   obtain ⟨hpre,hxs,hys,hdisc,hLl,hLr⟩:=hinv
   rcases Nat.eq_or_lt_of_le hsτ with hseq | hslt
   · subst hseq
     have hq_ne : hf.q ≠ []:=by
       intro hq
       have hlen:=congrArg List.length hdisc
       simp only [hq,List.map_nil,List.append_nil,hpre] at hlen
       omega
     have hne : (!hf.q.isEmpty)=true:=by
       cases hq : hf.q with
       | nil=>exact False.elim (hq_ne hq)
       | cons _ _=>rfl
     have hfill : fillM b (nextM c tl (k - 1) (2 * i)) (nextM c tr (k - 1) (2 * i + 1))
         (fuel + 1) hf=pure (true,hf):=by
       rw [fillM,if_pos hne]
     rw [hfill,Frozen.eval_pure,coreJob_pure_blocks,Nat.add_zero]
     exact ⟨rfl,hq_ne,⟨hpre,hxs,hys,hdisc,hLl,hLr⟩,Nat.le_refl _⟩
   · have hdisc_lt :
         (ShrincsGolfCandidate.Match.disc (eqr (residue b))
           (vls (project 120) residue (shape tl) (orcT h c ask tl (k - 1) (2 * i)))
           (vls (project 120) residue (shape tr) (orcT h c ask tr (k - 1) (2 * i + 1))) s).length < m + 1 :=
       ((lt_tauH _ _ _ _ s).1 hslt).2
     have hq_nil : hf.q=[]:=by
       have hlen:=congrArg List.length hdisc
       simp only [List.length_append,List.length_map,hpre] at hlen
       cases hq : hf.q with
       | nil=>rfl
       | cons _ _ =>
         rw [hq,List.length_cons] at hlen
         omega
     have hne_false : (!hf.q.isEmpty)=false:=by simp [hq_nil]
     have hpre_eq : pre =
         ShrincsGolfCandidate.Match.disc (eqr (residue b))
           (vls (project 120) residue (shape tl) (orcT h c ask tl (k - 1) (2 * i)))
           (vls (project 120) residue (shape tr) (orcT h c ask tr (k - 1) (2 * i + 1))) s:=by
       simpa [hq_nil] using hdisc
     have hslen_lt : s < tl.cap + tr.cap:=by omega
     have hxs_len : hf.xs.length=(s + 1) / 2:=by
       have hlen:=congrArg List.length hxs
       simp only [List.length_map,List.length_take] at hlen
       rw [hXlen] at hlen
       omega
     have hys_len : hf.ys.length=s / 2:=by
       have hlen:=congrArg List.length hys
       simp only [List.length_map,List.length_take] at hlen
       rw [hYlen] at hlen
       omega
     by_cases hev : s % 2=0
     ·
       have hlen_eq : hf.xs.length=hf.ys.length:=by omega
       have hu_lt : (s + 1) / 2 < tl.cap:=by omega
       have hs2 : (s + 1) / 2=s / 2:=by omega
       obtain ⟨x,hx_eq,hx_val,hLl',hcost_l⟩:=hl_step ((s + 1) / 2) hf.l hu_lt hLl
       let nlOut:=eval h (nextM c tl (k - 1) (2 * i) hf.l)
       let hf1 : Half :=
         { l := nlOut.2
           r:=hf.r
           xs:=hf.xs ++ [x]
           ys:=hf.ys
           q:=(hf.ys.filter fun y=>Frozen.agree b x.val y.val).map fun y=>(x,y) }
       have hinv1 : HalfLazyInv h c ask b tl tr k i m (s + 1) pre hf1:=by
         refine ⟨hpre,?_,?_,?_,?_,?_⟩
         · show (hf.xs ++ [x]).map VT.val =
             (vls (project 120) residue (shape tl) (orcT h c ask tl (k - 1) (2 * i))).take ((s + 1 + 1) / 2)
           rw [List.map_append,List.map_singleton,hxs,hx_val,
             show (s + 1 + 1) / 2=(s + 1) / 2 + 1 by omega]
           exact (take_succ_eq_append _ (by omega)).symm
         · show hf.ys.map VT.val =
             (vls (project 120) residue (shape tr) (orcT h c ask tr (k - 1) (2 * i + 1))).take ((s + 1) / 2)
           rw [hys,show (s + 1) / 2=s / 2 by omega]
         · show pre ++ ((hf.ys.filter fun y=>Frozen.agree b x.val y.val).map fun y=>(x,y)).map
               (fun p=>(p.1.val,p.2.val)) =
             ShrincsGolfCandidate.Match.disc (eqr (residue b))
               (vls (project 120) residue (shape tl) (orcT h c ask tl (k - 1) (2 * i)))
               (vls (project 120) residue (shape tr) (orcT h c ask tr (k - 1) (2 * i + 1))) (s + 1)
           rw [ShrincsGolfCandidate.Match.disc,hpre_eq]
           congr 1
           rw [map_filter_val_left,hys,ShrincsGolfCandidate.Match.newp,if_pos hev]
           have hget : (vls (project 120) residue (shape tl) (orcT h c ask tl (k - 1) (2 * i)))[s / 2]? =
               some x.val:=by
             rw [List.getElem?_eq_getElem (by omega),hx_val]
             congr 1
             simp [hs2]
           rw [hget]
           simp
         · show LazyInv h c ask tl (k - 1) (2 * i) ((s + 1 + 1) / 2) nlOut.2
           rw [show (s + 1 + 1) / 2=(s + 1) / 2 + 1 by omega]
           exact hLl'
         · show LazyInv h c ask tr (k - 1) (2 * i + 1) ((s + 1) / 2) hf.r
           rw [show (s + 1) / 2=s / 2 by omega]
           exact hLr
       obtain ⟨hok,hqne,hinv_fin,hcost_rest⟩ :=
         ih (s + 1) hf1 (by omega) (by omega) hinv1
       have hfill_unfold :
           fillM b (nextM c tl (k - 1) (2 * i)) (nextM c tr (k - 1) (2 * i + 1)) (fuel + 1) hf =
           (nextM c tl (k - 1) (2 * i) hf.l >>= fun (x,l') =>
             match x with
             | none => pure (false, { hf with l := l' })
             | some x=>fillM b (nextM c tl (k - 1) (2 * i)) (nextM c tr (k - 1) (2 * i + 1)) fuel
                 { l := l', r := hf.r, xs := hf.xs ++ [x], ys := hf.ys,
                   q:=(hf.ys.filter fun y=>Frozen.agree b x.val y.val).map fun y=>(x,y) }):=by
         rw [fillM,if_neg (by simp [hne_false]),if_pos hlen_eq]; rfl
       have heval_step :
           eval h (fillM b (nextM c tl (k - 1) (2 * i)) (nextM c tr (k - 1) (2 * i + 1)) (fuel + 1) hf) =
           eval h (fillM b (nextM c tl (k - 1) (2 * i)) (nextM c tr (k - 1) (2 * i + 1)) fuel hf1):=by
         rw [hfill_unfold,Frozen.eval_bind]
         change eval h (match nlOut.1 with
           | none=>pure (false,{ hf with l:=nlOut.2 })
           | some x=>fillM b (nextM c tl (k - 1) (2 * i)) (nextM c tr (k - 1) (2 * i + 1)) fuel
               { l := nlOut.2, r := hf.r, xs := hf.xs ++ [x], ys := hf.ys,
                 q:=(hf.ys.filter fun y=>Frozen.agree b x.val y.val).map fun y=>(x,y) })=_
         rw [hx_eq]
       have hblocks_step :
           blocks (play h (fillM b (nextM c tl (k - 1) (2 * i)) (nextM c tr (k - 1) (2 * i + 1)) (fuel + 1) hf).run).1 =
           blocks (play h (nextM c tl (k - 1) (2 * i) hf.l).run).1 +
             blocks (play h (fillM b (nextM c tl (k - 1) (2 * i)) (nextM c tr (k - 1) (2 * i + 1)) fuel hf1).run).1:=by
         rw [hfill_unfold,coreJob_bind_blocks]
         congr 1
         change blocks (play h ((match nlOut.1 with
           | none=>pure (false,{ hf with l:=nlOut.2 })
           | some x=>fillM b (nextM c tl (k - 1) (2 * i)) (nextM c tr (k - 1) (2 * i + 1)) fuel
               { l := nlOut.2, r := hf.r, xs := hf.xs ++ [x], ys := hf.ys,
                 q:=(hf.ys.filter fun y=>Frozen.agree b x.val y.val).map fun y=>(x,y) }) :
           Frozen.CoreJob (Bool × Half)).run).1=_
         rw [hx_eq]
       refine ⟨by rw [heval_step]; exact hok, by rw [heval_step]; exact hqne,
         by rw [heval_step]; exact hinv_fin,?_⟩
       rw [hblocks_step]
       have h1 : (s + 1 + 1) / 2=(s + 1) / 2 + 1:=by omega
       have h2 : (s + 1) / 2=s / 2:=by omega
       rw [h1] at hcost_rest
       rw [h2] at hcost_rest hcost_l ⊢
       omega
     ·
       have hlen_ne : hf.xs.length ≠ hf.ys.length:=by omega
       have hu_lt : s / 2 < tr.cap:=by omega
       obtain ⟨y,hy_eq,hy_val,hLr',hcost_r⟩:=hr_step (s / 2) hf.r hu_lt hLr
       let nrOut:=eval h (nextM c tr (k - 1) (2 * i + 1) hf.r)
       let hf1 : Half :=
         { l := hf.l
           r:=nrOut.2
           xs:=hf.xs
           ys:=hf.ys ++ [y]
           q:=(hf.xs.filter fun x=>Frozen.agree b x.val y.val).map fun x=>(x,y) }
       have hinv1 : HalfLazyInv h c ask b tl tr k i m (s + 1) pre hf1:=by
         refine ⟨hpre,?_,?_,?_,?_,?_⟩
         · show hf.xs.map VT.val =
             (vls (project 120) residue (shape tl) (orcT h c ask tl (k - 1) (2 * i))).take ((s + 1 + 1) / 2)
           rw [hxs,show (s + 1 + 1) / 2=(s + 1) / 2 by omega]
         · show (hf.ys ++ [y]).map VT.val =
             (vls (project 120) residue (shape tr) (orcT h c ask tr (k - 1) (2 * i + 1))).take ((s + 1) / 2)
           rw [List.map_append,List.map_singleton,hys,hy_val,
             show (s + 1) / 2=s / 2 + 1 by omega]
           exact (take_succ_eq_append _ (by omega)).symm
         · show pre ++ ((hf.xs.filter fun x=>Frozen.agree b x.val y.val).map fun x=>(x,y)).map
               (fun p=>(p.1.val,p.2.val)) =
             ShrincsGolfCandidate.Match.disc (eqr (residue b))
               (vls (project 120) residue (shape tl) (orcT h c ask tl (k - 1) (2 * i)))
               (vls (project 120) residue (shape tr) (orcT h c ask tr (k - 1) (2 * i + 1))) (s + 1)
           rw [ShrincsGolfCandidate.Match.disc,hpre_eq]
           congr 1
           rw [map_filter_val_right,hxs,ShrincsGolfCandidate.Match.newp,if_neg hev]
           have hget : (vls (project 120) residue (shape tr) (orcT h c ask tr (k - 1) (2 * i + 1)))[s / 2]? =
               some y.val:=by
             rw [List.getElem?_eq_getElem (by omega),hy_val]
           rw [hget,show (s + 1) / 2=s / 2 + 1 by omega]
           simp
         · show LazyInv h c ask tl (k - 1) (2 * i) ((s + 1 + 1) / 2) hf.l
           rw [show (s + 1 + 1) / 2=(s + 1) / 2 by omega]
           exact hLl
         · show LazyInv h c ask tr (k - 1) (2 * i + 1) ((s + 1) / 2) nrOut.2
           rw [show (s + 1) / 2=s / 2 + 1 by omega]
           exact hLr'
       obtain ⟨hok,hqne,hinv_fin,hcost_rest⟩ :=
         ih (s + 1) hf1 (by omega) (by omega) hinv1
       have hfill_unfold :
           fillM b (nextM c tl (k - 1) (2 * i)) (nextM c tr (k - 1) (2 * i + 1)) (fuel + 1) hf =
           (nextM c tr (k - 1) (2 * i + 1) hf.r >>= fun (y,r') =>
             match y with
             | none => pure (false, { hf with r := r' })
             | some y=>fillM b (nextM c tl (k - 1) (2 * i)) (nextM c tr (k - 1) (2 * i + 1)) fuel
                 { l := hf.l, r := r', xs := hf.xs, ys := hf.ys ++ [y],
                   q:=(hf.xs.filter fun x=>Frozen.agree b x.val y.val).map fun x=>(x,y) }):=by
         rw [fillM,if_neg (by simp [hne_false]),if_neg hlen_ne]; rfl
       have heval_step :
           eval h (fillM b (nextM c tl (k - 1) (2 * i)) (nextM c tr (k - 1) (2 * i + 1)) (fuel + 1) hf) =
           eval h (fillM b (nextM c tl (k - 1) (2 * i)) (nextM c tr (k - 1) (2 * i + 1)) fuel hf1):=by
         rw [hfill_unfold,Frozen.eval_bind]
         change eval h (match nrOut.1 with
           | none=>pure (false,{ hf with r:=nrOut.2 })
           | some y=>fillM b (nextM c tl (k - 1) (2 * i)) (nextM c tr (k - 1) (2 * i + 1)) fuel
               { l := hf.l, r := nrOut.2, xs := hf.xs, ys := hf.ys ++ [y],
                 q:=(hf.xs.filter fun x=>Frozen.agree b x.val y.val).map fun x=>(x,y) })=_
         rw [hy_eq]
       have hblocks_step :
           blocks (play h (fillM b (nextM c tl (k - 1) (2 * i)) (nextM c tr (k - 1) (2 * i + 1)) (fuel + 1) hf).run).1 =
           blocks (play h (nextM c tr (k - 1) (2 * i + 1) hf.r).run).1 +
             blocks (play h (fillM b (nextM c tl (k - 1) (2 * i)) (nextM c tr (k - 1) (2 * i + 1)) fuel hf1).run).1:=by
         rw [hfill_unfold,coreJob_bind_blocks]
         congr 1
         change blocks (play h ((match nrOut.1 with
           | none=>pure (false,{ hf with r:=nrOut.2 })
           | some y=>fillM b (nextM c tl (k - 1) (2 * i)) (nextM c tr (k - 1) (2 * i + 1)) fuel
               { l := hf.l, r := nrOut.2, xs := hf.xs, ys := hf.ys ++ [y],
                 q:=(hf.xs.filter fun x=>Frozen.agree b x.val y.val).map fun x=>(x,y) }) :
           Frozen.CoreJob (Bool × Half)).run).1=_
         rw [hy_eq]
       refine ⟨by rw [heval_step]; exact hok, by rw [heval_step]; exact hqne,
         by rw [heval_step]; exact hinv_fin,?_⟩
       rw [hblocks_step]
       have h1 : (s + 1 + 1) / 2=(s + 1) / 2:=by omega
       have h2 : (s + 1) / 2=s / 2 + 1:=by omega
       rw [h1] at hcost_rest
       rw [← h2] at hcost_r
       omega
theorem nextM_lazy (h : World) (c : Ctx) (ask : Ask)
   (hrep : Represents c ask)
   (hask : ∀ k i n x y,blocks (play h (c.ask k i n x y).run).1 ≤ 1) :
   ∀ (t : Tr) (k i : Nat),(shape t).WF→
     ∀ (hG : Goodn (project 120) residue (shape t) (orcT h c ask t k i).1),
     (vls (project 120) residue (shape t) (orcT h c ask t k i)).Nodup→
     ∀ (m : Nat) (s : St) (hm : m < t.cap),LazyInv h c ask t k i m s→
       ∃ x,(eval h (nextM c t k i s)).1=some x ∧
         x.val=(vls (project 120) residue (shape t) (orcT h c ask t k i))[m]'(by
           rw [vls_len hG]; exact hm) ∧
         LazyInv h c ask t k i (m + 1) (eval h (nextM c t k i s)).2 ∧
         costSt t m (orcT h c ask t k i).1 +
           blocks (play h (nextM c t k i s).run).1 ≤
           costSt t (m + 1) (orcT h c ask t k i).1:=by
 intro t
 induction t with
 | tip r =>
   intro k i _ hG hnd m s hm hinv
   cases s with
   | join=>exact False.elim hinv
   | tip seen =>
     change m < r at hm
     obtain ⟨_,hseen⟩:=hinv
     have hVlen : (vls (project 120) residue (shape (.tip r)) (orcT h c ask (.tip r) k i)).length=r :=
       vls_len hG
     have hm_lt : m < (vls (project 120) residue (shape (.tip r)) (orcT h c ask (.tip r) k i)).length:=by
       omega
     have hseen_len : seen.length=m:=by
       rw [hseen,List.length_take,hVlen,Nat.min_eq_left (Nat.le_of_lt hm)]
     have hlt : seen.length < r:=by omega
     have hVm : (vls (project 120) residue (shape (.tip r)) (orcT h c ask (.tip r) k i))[m]'hm_lt =
         project 120 (h (ask k i m (c.lv k i).1 (c.lv k i).2)):=by
       change ((List.finRange r).map fun n : Fin r =>
         project 120 (h (ask k i n.1 (c.lv k i).1 (c.lv k i).2)))[m]'(by simpa using hm)=_
       simp
     have hv_eq : eval h (c.ask k i seen.length (c.lv k i).1 (c.lv k i).2) =
         (vls (project 120) residue (shape (.tip r)) (orcT h c ask (.tip r) k i))[m]'hm_lt:=by
       unfold eval
       rw [hrep h k i seen.length (c.lv k i).1 (c.lv k i).2,hseen_len,hVm]
     have hnotmem : (vls (project 120) residue (shape (.tip r)) (orcT h c ask (.tip r) k i))[m]'hm_lt ∉
         seen:=by
       rw [hseen]
       exact not_mem_take_of_nodup hnd hm_lt
     have hcont : seen.contains
         ((vls (project 120) residue (shape (.tip r)) (orcT h c ask (.tip r) k i))[m]'hm_lt)=false :=
       contains_eq_false_of_not_mem hnotmem
     have hunfold : nextM c (.tip r) k i (.tip seen) =
         (c.ask k i seen.length (c.lv k i).1 (c.lv k i).2 >>= fun v =>
           pure (if seen.contains v then none else some (VT.low v seen.length),
             St.tip (seen ++ [v]))):=by
       rw [nextM,if_pos hlt]
     refine ⟨VT.low ((vls (project 120) residue (shape (.tip r)) (orcT h c ask (.tip r) k i))[m]'hm_lt)
         seen.length,?_,rfl,?_,?_⟩
     · rw [hunfold,Frozen.eval_bind,hv_eq,Frozen.eval_pure,hcont]
       simp
     · rw [hunfold,Frozen.eval_bind,hv_eq,Frozen.eval_pure]
       refine ⟨by omega,?_⟩
       rw [hseen]
       exact (take_succ_eq_append _ hm_lt).symm
     · rw [hunfold,coreJob_bind_blocks,coreJob_pure_blocks,Nat.add_zero]
       have hb:=hask k i seen.length (c.lv k i).1 (c.lv k i).2
       simp only [costSt]
       omega
 | join b n tl tr ihl ihr =>
   intro k i hwf hG hnd m s hm hinv
   cases s with
   | tip=>exact False.elim hinv
   | join seen l r xs ys q =>
     change m < n at hm
     obtain ⟨_,_,hc_shp,hwfl,hwfr⟩:=hwf
     have hc : tl.cap=tr.cap:=by simpa [cap] using hc_shp
     obtain ⟨⟨hGl,hGr⟩,hndl,hndr,hreach⟩:=hG
     change Goodn (project 120) residue (shape tl) (orcT h c ask tl (k - 1) (2 * i)).1 at hGl
     change Goodn (project 120) residue (shape tr) (orcT h c ask tr (k - 1) (2 * i + 1)).1 at hGr
     change (vls (project 120) residue (shape tl) (orcT h c ask tl (k - 1) (2 * i))).Nodup at hndl
     change (vls (project 120) residue (shape tr) (orcT h c ask tr (k - 1) (2 * i + 1))).Nodup at hndr
     change n ≤ (ShrincsGolfCandidate.Match.disc (eqr (residue b))
       (vls (project 120) residue (shape tl) (orcT h c ask tl (k - 1) (2 * i)))
       (vls (project 120) residue (shape tr) (orcT h c ask tr (k - 1) (2 * i + 1)))
       ((vls (project 120) residue (shape tl) (orcT h c ask tl (k - 1) (2 * i))).length +
        (vls (project 120) residue (shape tr) (orcT h c ask tr (k - 1) (2 * i + 1))).length)).length at hreach
     obtain ⟨_,hseen_len,hseen_val,hxs,hys,hdisc,hLl,hLr⟩:=hinv
     have hVlen : (vls (project 120) residue (shape (.join b n tl tr))
         (orcT h c ask (.join b n tl tr) k i)).length=n :=
       vls_len (t := .join b n tl tr) ⟨⟨hGl,hGr⟩,hndl,hndr,hreach⟩
     have hXlen : (vls (project 120) residue (shape tl) (orcT h c ask tl (k - 1) (2 * i))).length=tl.cap :=
       vls_len hGl
     have hYlen : (vls (project 120) residue (shape tr) (orcT h c ask tr (k - 1) (2 * i + 1))).length=tr.cap :=
       vls_len hGr
     have hτ_mono :
         tauH (eqr (residue b))
           (vls (project 120) residue (shape tl) (orcT h c ask tl (k - 1) (2 * i)))
           (vls (project 120) residue (shape tr) (orcT h c ask tr (k - 1) (2 * i + 1))) m ≤
         tauH (eqr (residue b))
           (vls (project 120) residue (shape tl) (orcT h c ask tl (k - 1) (2 * i)))
           (vls (project 120) residue (shape tr) (orcT h c ask tr (k - 1) (2 * i + 1))) (m + 1) :=
       tauH_mono _ _ _ (Nat.le_succ m)
     have hτ₁_le :
         tauH (eqr (residue b))
           (vls (project 120) residue (shape tl) (orcT h c ask tl (k - 1) (2 * i)))
           (vls (project 120) residue (shape tr) (orcT h c ask tr (k - 1) (2 * i + 1))) (m + 1) ≤
           tl.cap + tr.cap:=by
       have:=tauH_le_len (eqr (residue b))
         (vls (project 120) residue (shape tl) (orcT h c ask tl (k - 1) (2 * i)))
         (vls (project 120) residue (shape tr) (orcT h c ask tr (k - 1) (2 * i + 1))) (m + 1)
       omega
     have hhalf : HalfLazyInv h c ask b tl tr k i m
         (tauH (eqr (residue b))
           (vls (project 120) residue (shape tl) (orcT h c ask tl (k - 1) (2 * i)))
           (vls (project 120) residue (shape tr) (orcT h c ask tr (k - 1) (2 * i + 1))) m)
         (seen.map Prod.fst) ⟨l,r,xs,ys,q⟩ :=
       ⟨by simp [hseen_len],hxs,hys,hdisc,hLl,hLr⟩
     obtain ⟨hok,hqne,hinv_fill,hcost_fill⟩ :=
       fillM_lazy h c ask b tl tr k i m hc hGl hGr
         (ihl (k - 1) (2 * i) hwfl hGl hndl)
         (ihr (k - 1) (2 * i + 1) hwfr hGr hndr)
         (seen.map Prod.fst) (Nat.le_trans hm hreach)
         (tl.cap + tr.cap)
         (tauH (eqr (residue b))
           (vls (project 120) residue (shape tl) (orcT h c ask tl (k - 1) (2 * i)))
           (vls (project 120) residue (shape tr) (orcT h c ask tr (k - 1) (2 * i + 1))) m)
         ⟨l,r,xs,ys,q⟩ hτ_mono (by omega) hhalf
     let fillJob := fillM b (nextM c tl (k - 1) (2 * i)) (nextM c tr (k - 1) (2 * i + 1))
       (tl.cap + tr.cap) ⟨l,r,xs,ys,q⟩
     let fillOut:=eval h fillJob
     cases hq : fillOut.2.q with
     | nil=>exact False.elim (hqne hq)
     | cons p q' =>
       obtain ⟨_,hxs',hys',hdisc',hLl',hLr'⟩:=hinv_fill
       have hG_join : Goodn (project 120) residue (shape (.join b n tl tr))
           (orcT h c ask (.join b n tl tr) k i).1:=⟨⟨hGl,hGr⟩,hndl,hndr,hreach⟩
       have hpair_eq : (p.1.val,p.2.val) =
           (lst (project 120) residue (shape (.join b n tl tr))
             (orcT h c ask (.join b n tl tr) k i).1)[m]'(by
             rw [Goodn.len _ _ hG_join,cap]; exact hm):=by
         have htake:=disc_take (eqr (residue b))
           (vls (project 120) residue (shape tl) (orcT h c ask tl (k - 1) (2 * i)))
           (vls (project 120) residue (shape tr) (orcT h c ask tr (k - 1) (2 * i + 1)))
           (m + 1) (Nat.le_trans hm hreach)
         have hτ1_ge:=le_disc_tauH (eqr (residue b))
           (vls (project 120) residue (shape tl) (orcT h c ask tl (k - 1) (2 * i)))
           (vls (project 120) residue (shape tr) (orcT h c ask tr (k - 1) (2 * i + 1)))
           (m + 1) (Nat.le_trans hm hreach)
         have hq' : (eval h (fillM b (nextM c tl (k - 1) (2 * i))
             (nextM c tr (k - 1) (2 * i + 1)) (tl.cap + tr.cap) ⟨l,r,xs,ys,q⟩)).2.q =
             p :: q' := hq
         have hget1 : (ShrincsGolfCandidate.Match.disc (eqr (residue b))
             (vls (project 120) residue (shape tl) (orcT h c ask tl (k - 1) (2 * i)))
             (vls (project 120) residue (shape tr) (orcT h c ask tr (k - 1) (2 * i + 1)))
             (tauH (eqr (residue b))
               (vls (project 120) residue (shape tl) (orcT h c ask tl (k - 1) (2 * i)))
               (vls (project 120) residue (shape tr) (orcT h c ask tr (k - 1) (2 * i + 1)))
               (m + 1)))[m]'(by omega)=(p.1.val,p.2.val):=by
           have hdisc_cons :
               seen.map Prod.fst ++ (p.1.val,p.2.val) :: q'.map (fun x=>(x.1.val,x.2.val)) =
               ShrincsGolfCandidate.Match.disc (eqr (residue b))
                 (vls (project 120) residue (shape tl) (orcT h c ask tl (k - 1) (2 * i)))
                 (vls (project 120) residue (shape tr) (orcT h c ask tr (k - 1) (2 * i + 1)))
                 (tauH (eqr (residue b))
                   (vls (project 120) residue (shape tl) (orcT h c ask tl (k - 1) (2 * i)))
                   (vls (project 120) residue (shape tr) (orcT h c ask tr (k - 1) (2 * i + 1)))
                   (m + 1)):=by
             simpa [hq'] using hdisc'
           simp_rw [← hdisc_cons]
           rw [List.getElem_append_right (by simp [hseen_len])]
           simp [hseen_len]
         have hget2 :
             ((ShrincsGolfCandidate.Match.disc (eqr (residue b))
               (vls (project 120) residue (shape tl) (orcT h c ask tl (k - 1) (2 * i)))
               (vls (project 120) residue (shape tr) (orcT h c ask tr (k - 1) (2 * i + 1)))
               ((vls (project 120) residue (shape tl) (orcT h c ask tl (k - 1) (2 * i))).length +
                (vls (project 120) residue (shape tr) (orcT h c ask tr (k - 1) (2 * i + 1))).length)).take (m + 1))[m]'(by
               rw [List.length_take,Nat.min_eq_left (Nat.le_trans hm hreach)]; omega) =
             ((ShrincsGolfCandidate.Match.disc (eqr (residue b))
               (vls (project 120) residue (shape tl) (orcT h c ask tl (k - 1) (2 * i)))
               (vls (project 120) residue (shape tr) (orcT h c ask tr (k - 1) (2 * i + 1)))
               (tauH (eqr (residue b))
                 (vls (project 120) residue (shape tl) (orcT h c ask tl (k - 1) (2 * i)))
                 (vls (project 120) residue (shape tr) (orcT h c ask tr (k - 1) (2 * i + 1)))
                 (m + 1))).take (m + 1))[m]'(by
               rw [List.length_take,Nat.min_eq_left hτ1_ge]; omega):=by
           simp_rw [htake]
         simp only [List.getElem_take] at hget2
         change (p.1.val,p.2.val) =
           ((ShrincsGolfCandidate.Match.disc (eqr (residue b))
             (vls (project 120) residue (shape tl) (orcT h c ask tl (k - 1) (2 * i)))
             (vls (project 120) residue (shape tr) (orcT h c ask tr (k - 1) (2 * i + 1)))
             ((vls (project 120) residue (shape tl) (orcT h c ask tl (k - 1) (2 * i))).length +
              (vls (project 120) residue (shape tr) (orcT h c ask tr (k - 1) (2 * i + 1))).length)).take n)[m]'(by
             rw [List.length_take,Nat.min_eq_left hreach]; exact hm)
         rw [List.getElem_take,hget2,hget1]
       have hv_eq : eval h (c.ask k i 0 p.1.val p.2.val) =
           (vls (project 120) residue (shape (.join b n tl tr))
             (orcT h c ask (.join b n tl tr) k i))[m]'(by omega):=by
         unfold eval
         rw [hrep h k i 0 p.1.val p.2.val]
         simp only [vls,List.getElem_map]
         rw [← hpair_eq]
         rfl
       have hnotmem :
           (vls (project 120) residue (shape (.join b n tl tr))
             (orcT h c ask (.join b n tl tr) k i))[m]'(by omega) ∉ seen.map Prod.snd:=by
         rw [hseen_val]
         exact not_mem_take_of_nodup hnd (by omega)
       have hcont : (seen.map Prod.snd).contains
           ((vls (project 120) residue (shape (.join b n tl tr))
             (orcT h c ask (.join b n tl tr) k i))[m]'(by omega))=false :=
         contains_eq_false_of_not_mem hnotmem
       have hlt : seen.length < n:=by omega
       have hunfold : nextM c (.join b n tl tr) k i (.join seen l r xs ys q) =
           (fillJob >>= fun (ok,hf') =>
             match ok,hf'.q with
             | true, p :: q' =>
               c.ask k i 0 p.1.val p.2.val >>= fun v =>
                 pure (if (seen.map Prod.snd).contains v then none else some (VT.up v p.1 p.2),
                   St.join (seen ++ [((p.1.val,p.2.val),v)]) hf'.l hf'.r hf'.xs hf'.ys q')
             | _,_=>pure (none,St.join seen hf'.l hf'.r hf'.xs hf'.ys hf'.q)):=by
         rw [nextM,if_pos hlt]; rfl
       have heval_next : eval h (nextM c (.join b n tl tr) k i (.join seen l r xs ys q)) =
           (some (VT.up ((vls (project 120) residue (shape (.join b n tl tr))
             (orcT h c ask (.join b n tl tr) k i))[m]'(by omega)) p.1 p.2),
            St.join (seen ++ [((p.1.val,p.2.val),
              (vls (project 120) residue (shape (.join b n tl tr))
                (orcT h c ask (.join b n tl tr) k i))[m]'(by omega))])
              fillOut.2.l fillOut.2.r fillOut.2.xs fillOut.2.ys q'):=by
         rw [hunfold,Frozen.eval_bind]
         change eval h (match fillOut.1, fillOut.2.q with
           | true, p :: q' =>
             c.ask k i 0 p.1.val p.2.val >>= fun v =>
               pure (if (seen.map Prod.snd).contains v then none else some (VT.up v p.1 p.2),
                 St.join (seen ++ [((p.1.val,p.2.val),v)]) fillOut.2.l fillOut.2.r fillOut.2.xs fillOut.2.ys q')
           | _,_=>pure (none,St.join seen fillOut.2.l fillOut.2.r fillOut.2.xs fillOut.2.ys fillOut.2.q))=_
         rw [hok,hq,Frozen.eval_bind,hv_eq,Frozen.eval_pure,hcont]
         simp
       have hblocks_next :
           blocks (play h (nextM c (.join b n tl tr) k i (.join seen l r xs ys q)).run).1 =
           blocks (play h fillJob.run).1 +
             blocks (play h (c.ask k i 0 p.1.val p.2.val).run).1:=by
         rw [hunfold,coreJob_bind_blocks]
         congr 1
         change blocks (play h (match fillOut.1, fillOut.2.q with
           | true, p :: q' =>
             c.ask k i 0 p.1.val p.2.val >>= fun v =>
               pure (if (seen.map Prod.snd).contains v then none else some (VT.up v p.1 p.2),
                 St.join (seen ++ [((p.1.val,p.2.val),v)]) fillOut.2.l fillOut.2.r fillOut.2.xs fillOut.2.ys q')
           | _,_=>pure (none,St.join seen fillOut.2.l fillOut.2.r fillOut.2.xs fillOut.2.ys fillOut.2.q)).run).1=_
         rw [hok,hq,coreJob_bind_blocks,coreJob_pure_blocks,Nat.add_zero]
       refine ⟨VT.up ((vls (project 120) residue (shape (.join b n tl tr))
           (orcT h c ask (.join b n tl tr) k i))[m]'(by omega)) p.1 p.2,?_,rfl,?_,?_⟩
       · rw [heval_next]
       · rw [heval_next]
         refine ⟨by omega,by simp [hseen_len],?_,hxs',hys',?_,hLl',hLr'⟩
         · rw [List.map_append,List.map_singleton,hseen_val]
           exact (take_succ_eq_append _ (by omega)).symm
         · rw [List.map_append,List.map_singleton,List.append_assoc,List.singleton_append]
           have hq' : (eval h (fillM b (nextM c tl (k - 1) (2 * i))
               (nextM c tr (k - 1) (2 * i + 1)) (tl.cap + tr.cap) ⟨l,r,xs,ys,q⟩)).2.q =
               p :: q' := hq
           simpa [hq'] using hdisc'
       · rw [hblocks_next]
         have hb:=hask k i 0 p.1.val p.2.val
         dsimp only [costSt,orcT,fillJob]
         omega
theorem searchM_lazy_of_goodn (h : World) (c : Ctx) (ask : Ask)
   (hrep : Represents c ask)
   (hask : ∀ k i n x y,blocks (play h (c.ask k i n x y).run).1 ≤ 1)
   {b n : Nat} {tl tr : Tr} {k : Nat}
   (hwf : (shape (.join b n tl tr)).WF)
   (hG : Goodn (project 120) residue (shape (.join b n tl tr))
     (orcT h c ask (.join b n tl tr) k 0).1) :
   (eval h (searchM c (.join b n tl tr) k)).isSome=true ∧
   blocks (play h (searchM c (.join b n tl tr) k).run).1 ≤
     lzy (project 120) residue (shape (.join b n tl tr)) 1
       (orcT h c ask (.join b n tl tr) k 0).1:=by
 obtain ⟨hn_pos,_,hc_shp,hwfl,hwfr⟩:=hwf
 have hc : tl.cap=tr.cap:=by simpa [cap] using hc_shp
 obtain ⟨⟨hGl,hGr⟩,hndl,hndr,hreach⟩:=hG
 change Goodn (project 120) residue (shape tl) (orcT h c ask tl (k - 1) 0).1 at hGl
 change Goodn (project 120) residue (shape tr) (orcT h c ask tr (k - 1) 1).1 at hGr
 change (vls (project 120) residue (shape tl) (orcT h c ask tl (k - 1) 0)).Nodup at hndl
 change (vls (project 120) residue (shape tr) (orcT h c ask tr (k - 1) 1)).Nodup at hndr
 have hXlen : (vls (project 120) residue (shape tl) (orcT h c ask tl (k - 1) 0)).length=tl.cap :=
   vls_len hGl
 have hYlen : (vls (project 120) residue (shape tr) (orcT h c ask tr (k - 1) 1)).length=tr.cap :=
   vls_len hGr
 have hτ_le : tauH (eqr (residue b))
     (vls (project 120) residue (shape tl) (orcT h c ask tl (k - 1) 0))
     (vls (project 120) residue (shape tr) (orcT h c ask tr (k - 1) 1)) 1 ≤ tl.cap + tr.cap:=by
   have:=tauH_le_len (eqr (residue b))
     (vls (project 120) residue (shape tl) (orcT h c ask tl (k - 1) 0))
     (vls (project 120) residue (shape tr) (orcT h c ask tr (k - 1) 1)) 1
   omega
 have hinit : HalfLazyInv h c ask b tl tr k 0 0 0 []
     ⟨St.init tl,St.init tr,[],[],[]⟩ :=
   ⟨rfl,rfl,rfl,rfl,lazyInv_init h c ask tl _ _,lazyInv_init h c ask tr _ _⟩
 obtain ⟨_,hqne,_,hcost⟩ :=
   fillM_lazy h c ask b tl tr k 0 0 hc hGl hGr
     (nextM_lazy h c ask hrep hask tl (k - 1) 0 hwfl hGl hndl)
     (nextM_lazy h c ask hrep hask tr (k - 1) 1 hwfr hGr hndr)
     [] (Nat.le_trans hn_pos hreach) (tl.cap + tr.cap) 0
     ⟨St.init tl,St.init tr,[],[],[]⟩ (Nat.zero_le _)
     (by simpa using hτ_le) hinit
 let fillJob := fillM b (nextM c tl (k - 1) 0) (nextM c tr (k - 1) 1)
   (tl.cap + tr.cap) ⟨St.init tl,St.init tr,[],[],[]⟩
 let fillOut:=eval h fillJob
 cases hq : fillOut.2.q with
 | nil=>exact False.elim (hqne hq)
 | cons p q' =>
   have hsearch_eval : eval h (searchM c (.join b n tl tr) k)=some p:=by
     rw [searchM,Frozen.eval_bind]
     change eval h (match fillOut.2.q with
       | p :: _=>pure (some p)
       | []=>do
         let L ← Frozen.batchM c tl (k - 1) 0 fillOut.2.l
         let R ← Frozen.batchM c tr (k - 1) 1 fillOut.2.r
         pure (Frozen.pairs b L.2 R.2).head?)=some p
     rw [hq,Frozen.eval_pure]
   have hsearch_blocks :
       blocks (play h (searchM c (.join b n tl tr) k).run).1 =
       blocks (play h fillJob.run).1:=by
     rw [searchM,coreJob_bind_blocks]
     change blocks (play h fillJob.run).1 + blocks (play h (match fillOut.2.q with
       | p :: _=>pure (some p)
       | []=>do
         let L ← Frozen.batchM c tl (k - 1) 0 fillOut.2.l
         let R ← Frozen.batchM c tr (k - 1) 1 fillOut.2.r
         pure (Frozen.pairs b L.2 R.2).head?).run).1=_
     rw [hq,coreJob_pure_blocks,Nat.add_zero]
   refine ⟨by rw [hsearch_eval]; rfl,?_⟩
   rw [hsearch_blocks]
   have hcost' : blocks (play h fillJob.run).1 ≤
       costSt tl
         ((tauH (eqr (residue b))
           (vls (project 120) residue (shape tl) (orcT h c ask tl (k - 1) 0))
           (vls (project 120) residue (shape tr) (orcT h c ask tr (k - 1) 1)) 1 + 1) / 2)
         (orcT h c ask tl (k - 1) 0).1 +
       costSt tr
         (tauH (eqr (residue b))
           (vls (project 120) residue (shape tl) (orcT h c ask tl (k - 1) 0))
           (vls (project 120) residue (shape tr) (orcT h c ask tr (k - 1) 1)) 1 / 2)
         (orcT h c ask tr (k - 1) 1).1:=by
     simpa [costSt_zero,fillJob] using hcost
   rw [costSt_eq_add_lzy tl,costSt_eq_add_lzy tr] at hcost'
   dsimp only [lzy,shape,orcT]
   simp only [Nat.mul_zero,Nat.zero_add]
   omega
end A156.TopMgf
end
end
section
noncomputable section
namespace A156.Virtual
open A156.Flow A156.Window A156.Sampling A156.Trace A156.Frequency
open A156.Frozen (Tr Ctx)
open A156.Supply (privQueries)
open ShrincsGolfCandidate.Match (pr)
open ShrincsGolfCandidate.Match.Shp (Orc)
theorem orcT_mass {floor : Nat} {ask : Ask} {t : Tr} {k i : Nat} {S : List Query}
    (z : World) (c : Ctx) (hf : Faithful floor ask) (ok : Fits floor t k i)
    (inside : ∀ j r n x y,ask j r n x y ∈ S)
    (P : Orc Node Answer (shape t)→ Prop) :
    (mass (Support.allTables z S) (fun h=>P (orcT h c ask t k i).1) : ℝ) =
       (Support.allTables z S).length * pr P:=by
  simp only [orcT_eq]
  exact allTables_pushforward S z (cq c ask t k i) (cq_inj c hf ok)
    (cq_mem c inside t k i) (ce _) P
theorem owner_mass (z : World) (p : Position) (tops : List Pair)
   (P : Orc Node Answer (shape (Frozen.ownerShape (Frozen.ownerLog p)))→ Prop) :
   let xs:=Support.allTables z (privQueries p 0)
   (mass xs (fun h=>P (orcT h (Frozen.ownerCtx (positionWord p) tops)
     (ownerAsk (positionWord p)) (Frozen.ownerShape (Frozen.ownerLog p)) (Frozen.ownerLog p) 0).1) : ℝ) =
     xs.length * pr P :=
 orcT_mass z _ (owner_faithful _) (owner_fit _ (by have := owner_depth p; omega))
   (owner_private p) P
theorem tree_mass (z : World) (p : Position) (l : Layer) (nz : l ≠ 0) (rs : List Node)
  (P : Orc Node Answer (shape (Frozen.htShape (Frozen.lower l).val))→ Prop) :
  let xs:=Support.allTables z (privQueries p l)
  let v:=Frozen.lower l
  let t:=treeAt p v
  (mass xs (fun h=>P (orcT h (Frozen.treeCtx v.val t rs)
   (treeAsk v.val t) (Frozen.htShape v.val) (Frozen.ht v.val) 0).1) : ℝ) =
   xs.length * pr P :=
 orcT_mass z _ (tree_faithful _ _) (tree_fit _) (tree_private p l nz) P
theorem top_mass_of (z : World) (rs : List Node) {S : List Query}
    (inside : ∀ j r n x y,treeAsk 3 0 j r n x y ∈ S)
    (P : Orc Node Answer (shape (Frozen.htShape 3))→ Prop) :
    let xs:=Support.allTables z S
    (mass xs (fun h=>P (orcT h (Frozen.treeCtx 3 0 rs)
      (treeAsk 3 0) (Frozen.htShape 3) (Frozen.ht 3) 0).1) : ℝ) =
      xs.length * pr P :=
  orcT_mass z _ (tree_faithful 3 0) (tree_fit 3) inside P
end A156.Virtual
end
end
section
noncomputable section
namespace A156.Virtual
open A156.Flow A156.Window A156.Sampling A156.Frequency A156.Supply A156.Support
open A156.Frozen (Tr Cursor ownerShape ownerLog htShape lower ht treeCtx ownerCtx)
def ownerOracle (p : Position) (tops : List Pair) (g : World) :
  Oracle (ownerShape (ownerLog p)) :=
 (orcT g (ownerCtx (positionWord p) tops) (ownerAsk (positionWord p))
  (ownerShape (ownerLog p)) (ownerLog p) 0).1
def treeOracle (l : Layer) (p : Position) (rs : List Node) (g : World) :
  Oracle (htShape (lower l).val) :=
 let v:=lower l
 let t:=treeAt p v
 (orcT g (treeCtx v.val t rs) (treeAsk v.val t)
  (htShape v.val) (ht v.val) 0).1
theorem owner_law (z : World) (p : Position) (tops : List Pair) :
  Law (allTables z (privQueries p 0)) (ownerShape (ownerLog p)) (ownerOracle p tops) :=
 owner_mass z p tops
theorem tree_law (z : World) (l : Layer) (nz : l ≠ 0) (p : Position) (rs : List Node) :
  Law (allTables z (privQueries p l)) (htShape (lower l).val) (treeOracle l p rs) :=
 tree_mass z p l nz rs
def OwnerLive : Prop :=
 ∀ (p : Position) (tops : List Pair) (g : World),
  Healthy (ownerShape (ownerLog p)) (ownerOracle p tops g)→
  ∀ i < limit 0,(cursorPair (ownerInitCursor p tops) g i).isSome=true
end A156.Virtual
end
end
section
noncomputable section
namespace A156.Virtual
open A156.Flow A156.Window A156.Sampling A156.Frequency A156.Supply A156.Support
open A156.Frozen (Tr ownerShape ownerLog htShape lower)
open ShrincsGolfCandidate.Match
variable (A : Scan (project 120) residue)
def shortRisk (t : Tr) :=
 pr (fun o : Oracle t => ¬ Ready A (shape t) o)
theorem joint_owner_price (p : Position) :
   shortRisk A (ownerShape (ownerLog p)) ≤ 1/2^25:=by
 have h : ownerLog p=4∨ownerLog p=5∨ownerLog p=6:=by
   unfold ownerLog Frozen.shorten
   split <;> split <;> omega
 rcases h with h|h|h
 · rw [h]; exact (joint_4 A).trans (by norm_num)
 · rw [h]; exact (joint_5 A).trans (by norm_num)
 · rw [h]; exact (joint_6 A).trans (by norm_num)
theorem joint_tree_price (l : Layer) (nz : l ≠ 0) :
   shortRisk A (htShape (lower l).val) ≤ 1/2^(need l):=by
 fin_cases l
 · exact False.elim (nz rfl)
 · exact (joint_0 A).trans (show (1:ℝ)/2^32 ≤ 1/2^32 by norm_num)
 · exact (joint_1 A).trans (show (1:ℝ)/2^36 ≤ 1/2^36 by norm_num)
 · exact (joint_2 A).trans (show (1:ℝ)/2^40 ≤ 1/2^40 by norm_num)
theorem owner_ready_mass (z : World) (p : Position) (tops : List Pair) :
  2^25 * mass (allTables z (privQueries p 0))
   (fun g => ¬ Ready A (shape (ownerShape (ownerLog p))) (ownerOracle p tops g)) ≤
   (allTables z (privQueries p 0)).length :=
 law_dyadic (owner_law z p tops) (fun w => ¬ Ready A _ w) (joint_owner_price A p)
theorem tree_ready_mass (z : World) (l : Layer) (nz : l ≠ 0)
  (p : Position) (rs : List Node) :
  2^(need l) * mass (allTables z (privQueries p l))
   (fun g => ¬ Ready A (shape (htShape (lower l).val)) (treeOracle l p rs g)) ≤
   (allTables z (privQueries p l)).length :=
 law_dyadic (tree_law z l nz p rs) (fun w => ¬ Ready A _ w) (joint_tree_price A l nz)
def OwnerReady : Prop :=
 ∀ (p : Position) (tops : List Pair) (g : World),
  Ready A (shape (ownerShape (ownerLog p))) (ownerOracle p tops g)→
  ∀ i < limit 0,(cursorPair (ownerInitCursor p tops) g i).isSome=true
def TreeReady : Prop :=
 ∀ (l : Layer),l ≠ 0→ ∀ (p : Position) (rs : List Node) (g : World),
  Ready A (shape (htShape (lower l).val)) (treeOracle l p rs g)→
  ∀ i < limit l,(cursorPair (treeInitCursor l p rs) g i).isSome=true
theorem owner_ready_short (z : World) (h : OwnerReady A) (p : Position) (tops : List Pair) :
  2^25 * mass (allTables z (privQueries p 0))
   (fun g=>cursorSupply (ownerInitCursor p tops) g (limit 0) < limit 0) ≤
   (allTables z (privQueries p 0)).length :=
 shortage_bound_of_goodEvent (fun _ a=>a)
  (owner_cursorSupply_depends_only_on_private p tops _)
  (fun g _=>h p tops g) (owner_ready_mass A z p tops)
theorem tree_ready_short (z : World) (h : TreeReady A) (l : Layer) (nz : l ≠ 0)
  (p : Position) (rs : List Node) :
  2^(need l) * mass (allTables z (privQueries p l))
   (fun g=>cursorSupply (treeInitCursor l p rs) g (limit l) < limit l) ≤
   (allTables z (privQueries p l)).length :=
 shortage_bound_of_goodEvent (fun _ a=>a)
  (tree_cursorSupply_depends_only_on_private nz p rs _)
  (fun g _=>h l nz p rs g) (tree_ready_mass A z l nz p rs)
theorem joint_sameLayer (pack : Frozen.Packer) (sk : Secret) (u : Verifier)
  (z : World) (a : Leaves.Atlas) (owner : OwnerReady A) (tree : TreeReady A) :
  Pools.sameLayer a (Shared.worlds pack sk u z) (Physical.view (Shared.control pack) sk) :=
 shared_sameLayer_of_fullCap pack sk u z z a (owner_ready_short A z owner)
  (tree_ready_short A z tree 1 (by decide)) (tree_ready_short A z tree 2 (by decide))
  (tree_ready_short A z tree 3 (by decide))
end A156.Virtual
end
end
section
noncomputable section
namespace A156.TopMgf
open A156.Flow A156.Window A156.Sampling A156.Trace A156.Frequency A156.Paid
open A156.Frozen (Tr Ctx)
open A156.P2 (ratSum mgfSum mgfLe)
open A156.Virtual
open ShrincsGolfCandidate.Match Finset BigOperators
open ShrincsGolfCandidate.Match.Shp (Inp Orc)
open scoped Classical
variable {α X Y : Type}
theorem ratSum_cast_real (xs : List α) (w : α → Rat) :
  ((ratSum xs w : Rat) : ℝ)=(xs.map (fun a=>(w a : ℝ))).sum:=by
 induction xs with
 | nil=>simp [ratSum]
 | cons a xs ih =>
  rw [A156.P2.ratSum_cons,Rat.cast_add,List.map_cons,List.sum_cons,ih]
theorem list_sum_le_of_forall (xs : List α) (u v : α → ℝ) (h : ∀ a ∈ xs,u a ≤ v a) :
  (xs.map u).sum ≤ (xs.map v).sum:=by
 induction xs with
 | nil=>simp
 | cons a xs ih =>
  simp only [List.map_cons,List.sum_cons]
  exact add_le_add (h a List.mem_cons_self) (ih fun b hb=>h b (List.mem_cons_of_mem a hb))
theorem mass_cons_eq (a : α) (xs : List α) (P : α → Prop) :
   mass (a :: xs) P=(if P a then 1 else 0) + mass xs P:=by
 unfold mass
 rw [List.countP_cons]
 by_cases h : P a
 · simp [h,Nat.add_comm]
 · simp [h]
theorem list_sum_eq_sum_mass_mul [Fintype Y] (xs : List α) (d : α → Y) (F : Y→ ℝ) :
  (xs.map (fun a=>F (d a))).sum =
   ∑ y : Y,(mass xs (fun a=>d a=y) : ℝ) * F y:=by
 induction xs with
 | nil =>
  simp [mass]
 | cons a xs ih =>
  simp only [List.map_cons,List.sum_cons,ih]
  have hstep : ∀ y : Y,
    (mass (a :: xs) (fun b=>d b=y) : ℝ) * F y =
     (if d a=y then F y else 0) + (mass xs (fun b=>d b=y) : ℝ) * F y:=by
   intro y
   rw [mass_cons_eq]
   split_ifs <;> push_cast <;> ring
  simp_rw [hstep]
  rw [Finset.sum_add_distrib]
  congr 1
  simp
theorem balanced_expect_pushforward [Fintype X] [Fintype Y] [Nonempty Y]
  (xs : List World) (q : X→ Query) (inj : Function.Injective q)
  (bal : ∀ x,Balanced xs (q x)) (e : (X→ Answer) ≃ Y) (F : Y→ ℝ) :
  (xs.map (fun g=>F (e (observe q g)))).sum=(xs.length : ℝ) * 𝔼 y : Y,F y:=by
 let d : World→ Y:=fun g=>e (observe q g)
 let k : Nat:=mass xs (fun g=>observe q g=fun _=>0)
 have same : ∀ y : Y,mass xs (fun g=>d g=y)=k:=by
  intro y
  unfold d k
  simp only [← Equiv.eq_symm_apply]
  exact observe_uniform xs q inj bal _ _
 have tot : xs.length=Fintype.card Y * k:=by
  have h:=mass_finite xs d k same univ
  simpa [mass] using h
 rw [list_sum_eq_sum_mass_mul xs d F]
 simp_rw [same,← Finset.mul_sum,Fintype.expect_eq_sum_div_card]
 rw [tot]
 push_cast
 have hpos : (Fintype.card Y : ℝ) ≠ 0:=by exact_mod_cast Fintype.card_ne_zero
 field_simp
theorem balanced_ratSum_le_expect [Fintype X] [Fintype Y] [Nonempty Y]
  (xs : List World) (q : X→ Query) (inj : Function.Injective q)
  (bal : ∀ x,Balanced xs (q x)) (e : (X→ Answer) ≃ Y)
  (w : World→ Rat) (F : Y→ ℝ)
  (hdom : ∀ g ∈ xs,(w g : ℝ) ≤ F (e (observe q g))) :
  ((ratSum xs w : Rat) : ℝ) ≤ (xs.length : ℝ) * 𝔼 y : Y,F y:=by
 rw [ratSum_cast_real,← balanced_expect_pushforward xs q inj bal e F]
 exact list_sum_le_of_forall xs (fun g=>(w g : ℝ)) (fun g=>F (e (observe q g))) hdom
theorem balanced_orcT_mgf_le_expect {A : Type} {floor : Nat} {ask : Ask}
    {t : Tr} {k i : Nat} (xs : List World) (c : Ctx)
    (hf : Faithful floor ask) (ok : Fits floor t k i)
    (hbal : ∀ j r n x y,Balanced xs (ask j r n x y))
    (z : Rat) (p : Plan Query Answer A) (B : Rat)
    (F : Orc Node Answer (shape t)→ ℝ)
    (hdom : ∀ g ∈ xs,(z : ℝ) ^ blocks (play g p).1 ≤ F (orcT g c ask t k i).1)
    (hB : 𝔼 o : Orc Node Answer (shape t),F o ≤ (B : ℝ)) :
    mgfLe z p xs B:=by
  have hreal : ((mgfSum z p xs : Rat) : ℝ) ≤ ((B * (xs.length : Rat) : Rat) : ℝ):=by
    have hbal_cq : ∀ x : Cel (shape t),Balanced xs (cq c ask t k i x):=by
      have hbal_iq : ∀ (u : Tr) (ku iu : Nat) (x : Inp Node (shape u)),
          Balanced xs (iq c ask u ku iu x):=by
        intro u ku iu x
        cases u <;> exact hbal _ _ _ _ _
      have hrec : ∀ (u : Tr) (ku iu : Nat) (x : Cel (shape u)),
          Balanced xs (cq c ask u ku iu x):=by
        intro u
        induction u with
        | tip _=>intro _ _ x; exact x.elim
        | join b n l r il ir =>
          intro ku iu x
          rw [cq]
          rcases x with (x | x) | (x | x)
          · exact il _ _ x
          · exact hbal_iq _ _ _ x
          · exact ir _ _ x
          · exact hbal_iq _ _ _ x
      exact hrec t k i
    have hdom' : ∀ g ∈ xs,
        ((z ^ blocks (play g p).1 : Rat) : ℝ) ≤
          F (ce (shape t) (observe (cq c ask t k i) g)):=by
      intro g hg
      have heq:=congrArg Prod.fst (orcT_eq g c ask t k i)
      rw [Rat.cast_pow]
      exact (hdom g hg).trans (le_of_eq (congrArg F heq))
    have hpush:=balanced_ratSum_le_expect xs (cq c ask t k i) (cq_inj c hf ok)
      hbal_cq (ce (shape t)) (fun g=>z ^ blocks (play g p).1) F hdom'
    have hmul : (xs.length : ℝ) * 𝔼 o,F o ≤ (xs.length : ℝ) * (B : ℝ) :=
      mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _)
    calc ((mgfSum z p xs : Rat) : ℝ)
        ≤ (xs.length : ℝ) * 𝔼 o,F o:=hpush
      _ ≤ (xs.length : ℝ) * (B : ℝ):=hmul
      _=((B * (xs.length : Rat) : Rat) : ℝ):=by
          rw [Rat.cast_mul,Rat.cast_natCast,mul_comm]
  exact Rat.cast_le.mp hreal
theorem balanced_orcT_mgf_le_total_moment {A : Type} {floor : Nat} {ask : Ask}
    {t : Tr} {k i : Nat} (xs : List World) (c : Ctx)
    (hf : Faithful floor ask) (ok : Fits floor t k i)
    (hbal : ∀ j r n x y,Balanced xs (ask j r n x y))
    (z : Rat) (hz : (1 : Rat) ≤ z) (p : Plan Query Answer A)
    (C u : Nat) (B : Rat)
    (hprice : Priced (shape t) u)
    (hgood : ∀ g ∈ xs,
      Goodn (project 120) residue (shape t) (orcT g c ask t k i).1→
      blocks (play g p).1 ≤ lzy (project 120) residue (shape t) 1 (orcT g c ask t k i).1)
    (hcap : ∀ g ∈ xs,blocks (play g p).1 ≤ C)
    (hnum : Mo (project 120) residue (z : ℝ) (shape t) 1 +
      ((u : ℝ) / 2 ^ 200) * (z : ℝ) ^ C ≤ (B : ℝ)) :
    mgfLe z p xs B:=by
  have hzR : (1 : ℝ) ≤ (z : ℝ):=by exact_mod_cast hz
  let F : Orc Node Answer (shape t) → ℝ := fun o =>
    if Goodn (project 120) residue (shape t) o
    then (z : ℝ) ^ lzy (project 120) residue (shape t) 1 o
    else (z : ℝ) ^ C
  refine balanced_orcT_mgf_le_expect xs c hf ok hbal z p B F ?_ ?_
  · intro g hg
    dsimp only [F]
    split_ifs with hG
    · exact pow_le_pow_right₀ hzR (hgood g hg hG)
    · exact pow_le_pow_right₀ hzR (hcap g hg)
  · have hF_eq : 𝔼 o : Orc Node Answer (shape t),F o =
        Mo (project 120) residue (z : ℝ) (shape t) 1 +
          pr (fun o : Orc Node Answer (shape t) =>
            ¬ Goodn (project 120) residue (shape t) o) * (z : ℝ) ^ C:=by
      rw [Mo,pr,expect_mul,← expect_add_distrib]
      refine expect_congr rfl fun o _ => ?_
      dsimp only [F]
      by_cases hG : Goodn (project 120) residue (shape t) o
      · simp [hG]
      · simp [hG]
    have hfail : pr (fun o : Orc Node Answer (shape t) =>
        ¬ Goodn (project 120) residue (shape t) o) ≤ (u : ℝ) / 2 ^ 200 :=
      (good_fail (project 120) residue (1 / 2 ^ 126) share_merkle
        (shape t) hprice.1 hprice.2.1).trans hprice.2.2
    have hpow0 : (0 : ℝ) ≤ (z : ℝ) ^ C:=pow_nonneg (by linarith) C
    rw [hF_eq]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hfail hpow0)).trans hnum
theorem allTables_orcT_mgf_le_total_moment {A : Type} {floor : Nat} {ask : Ask}
    {t : Tr} {k i : Nat} (S : List Query) (z₀ : World) (c : Ctx)
    (hf : Faithful floor ask) (ok : Fits floor t k i)
    (inside : ∀ j r n x y,ask j r n x y ∈ S)
    (z : Rat) (hz : (1 : Rat) ≤ z) (p : Plan Query Answer A)
    (C u : Nat) (B : Rat)
    (hprice : Priced (shape t) u)
    (hgood : ∀ g ∈ Support.allTables z₀ S,
      Goodn (project 120) residue (shape t) (orcT g c ask t k i).1→
      blocks (play g p).1 ≤ lzy (project 120) residue (shape t) 1 (orcT g c ask t k i).1)
    (hcap : ∀ g ∈ Support.allTables z₀ S,blocks (play g p).1 ≤ C)
    (hnum : Mo (project 120) residue (z : ℝ) (shape t) 1 +
      ((u : ℝ) / 2 ^ 200) * (z : ℝ) ^ C ≤ (B : ℝ)) :
    mgfLe z p (Support.allTables z₀ S) B :=
  balanced_orcT_mgf_le_total_moment (Support.allTables z₀ S) c hf ok
    (fun j r n x y=>Support.balanced z₀ (inside j r n x y))
    z hz p C u B hprice hgood hcap hnum
end A156.TopMgf
end
end
section
noncomputable section
namespace A156.Virtual
open A156.Flow A156.Window A156.Sampling A156.Trace
open A156.Frozen (Tr Ctx VT St Pick eval addM batchM forL eval_bind eval_pure lone pairs dl)
open ShrincsGolfCandidate.Match (Shp eqr vls lst luv sel exl scan prs lon)
theorem eval_ask (h : World) (c : Ctx) (ask : Ask) (rep : Represents c ask)
  (k i n : Nat) (x y : Node) :
  eval h (c.ask k i n x y)=project 120 (h (ask k i n x y)) :=
 congrArg Prod.snd (rep h k i n x y)
theorem agree_eq (b : Nat) : Frozen.agree b=eqr (residue b):=by
 funext x y
 apply Bool.eq_iff_iff.mpr
 simpa only [eqr,decide_eq_true_eq] using agreement b x y
theorem discovery_eq (b : Nat) (L R : List Node) (n : Nat) :
  Frozen.disc (Frozen.agree b) L R n =
   ShrincsGolfCandidate.Match.disc (eqr (residue b)) L R n:=by
 rw [agree_eq]
 induction n with
 | zero=>rfl
 | succ n ih =>
  rw [Frozen.disc,ShrincsGolfCandidate.Match.disc,ih]
  rfl
theorem eval_for {α β : Type} (h : World) (f : α → Frozen.CoreJob β) (xs : List α) :
    eval h (forL f xs)=xs.map fun x=>eval h (f x):=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>rw [forL,eval_bind,eval_bind,ih,eval_pure,List.map_cons]
theorem tip_values (r : Nat) (g : Nat→ Node) :
  ((List.range r).map (fun i=>VT.low (((List.range r).map g).getD i 0) i)).map VT.val =
   (List.range r).map g:=by
 rw [List.map_map]
 apply List.map_congr_left
 intro j hj
 simp only [Function.comp_apply,VT.val,List.getD_eq_getElem?_getD,List.getElem?_map,
  List.getElem?_range (List.mem_range.mp hj),Option.map_some,Option.getD_some]
abbrev bat (h : World) (c : Ctx) (t : Tr) (k i : Nat) :=
  eval h (batchM c t k i (St.init t))
def seenAndUsable (B : List Node × List VT) : List Node × List Node :=
  (B.1,B.2.map VT.val)
def idealLists (s : Shp) (p : Shp.Orc Node Answer s × (Shp.Inp Node s→ Answer)) :=
  (vls (project 120) residue s p,luv (project 120) residue s p)
theorem tip_scan (h : World) (c : Ctx) (ask : Ask) (rep : Represents c ask)
  (r k i : Nat) :
  seenAndUsable (bat h c (.tip r) k i) =
   idealLists (shape (.tip r)) (orcT h c ask (.tip r) k i):=by
 simp only [bat,St.init,batchM,eval_bind,eval_pure,List.length_nil,List.drop_zero,
  List.nil_append,eval_for,eval_ask h c ask rep]
 let g (j : Nat):=project 120 (h (ask k i j (c.lv k i).1 (c.lv k i).2))
 change (((List.range r).map g),(lone ((List.range r).map g) ((List.range r).map
   fun j=>VT.low (((List.range r).map g).getD j 0) j)).map VT.val)=_
 rw [drop_twins (List.Perm.refl _),tip_values,← List.map_coe_finRange_eq_range,List.map_map]
 rfl
end A156.Virtual
end
end
section
noncomputable section
namespace A156.Virtual
open A156.Flow A156.Window A156.Sampling A156.Trace
open A156.Frozen (Tr Ctx VT St Pick eval addM batchM forL eval_bind eval_pure lone pairs dl)
open ShrincsGolfCandidate.Match (Shp eqr vls lst luv sel exl scan prs lon)
def afterCache (h : World) (c : Ctx) (k i : Nat) (F : List Pair) (C : List Pick) :=
 let m:=eval h (addM c k i (F ++ C.map Frozen.nodes) [])
 let got:=fun p : Pair=>(m.lookup p).getD 0
 (F.map got,lone (m.map Prod.snd)
  (C.map fun p=>VT.up (got (Frozen.nodes p)) p.1 p.2))
theorem resolved (h : World) (c : Ctx) (k i : Nat) (g : Pair→ Node)
   (atNode : ∀ p : Pair,eval h (c.ask k i 0 p.1 p.2)=g p)
   (F : List Pair) (C : List Pick) :
   seenAndUsable (afterCache h c k i F C) =
     (F.map g,lon ((F ++ C.map Frozen.nodes).dedup.map g) ((C.map Frozen.nodes).map g)):=by
 obtain ⟨got,perm⟩:=cache_read h c k i g atNode (F ++ C.map Frozen.nodes)
 dsimp only [seenAndUsable,afterCache]
 rw [drop_twins perm]
 congr 1
 · apply List.map_congr_left
   intro p hp
   exact got p (List.mem_append_left _ hp)
 · rw [List.map_map,List.map_map]
   apply congrArg (lon _)
   apply List.map_congr_left
   intro p hp
   exact got (Frozen.nodes p)
     (List.mem_append_right _ (List.mem_map_of_mem (f:=Frozen.nodes) hp))
def joined (b n : Nat) (L R : List Node × List Node) (g : Pair→ Node) :=
 let F:=dl b n L.1 R.1
 let C:=(prs (eqr (residue b)) L.2 R.2).take n
 (F.map g,lon ((F ++ C).dedup.map g) (C.map g))
theorem physical_join (h : World) (c : Ctx) (ask : Ask) (rep : Represents c ask)
  (b n k i : Nat) (l r : Tr) :
  seenAndUsable (bat h c (.join b n l r) k i) =
   joined b n (seenAndUsable (bat h c l (k-1) (2*i)))
    (seenAndUsable (bat h c r (k-1) (2*i+1)))
    (fun p=>project 120 (h (ask k i 0 p.1 p.2))):=by
 let L:=bat h c l (k-1) (2*i)
 let R:=bat h c r (k-1) (2*i+1)
 let g:=fun p : Pair=>project 120 (h (ask k i 0 p.1 p.2))
 rw [bat,St.init,batchM,eval_bind,eval_bind,eval_bind,eval_pure]
 change seenAndUsable (afterCache h c k i (dl b n L.1 R.1) ((pairs b L.2 R.2).take n))=_
 rw [resolved h c k i g (fun p=>eval_ask h c ask rep k i 0 p.1 p.2),List.map_take,
  match_pairs,agree_eq]
 rfl
theorem ideal_join (b n : Nat) (l r : Shp) (o : Shp.Orc Node Answer (.join b n l r))
  (a : Pair→ Answer) :
  idealLists (.join b n l r) (o,a) =
   joined b n (idealLists l o.1) (idealLists r o.2) (fun p=>project 120 (a p)):=by
 unfold joined
 dsimp only [idealLists,dl]
 rw [discovery_eq]
 rfl
end A156.Virtual
end
end
section
noncomputable section
namespace A156.Virtual
open A156.Flow A156.Window A156.Sampling A156.Trace
open A156.Frozen (Tr Ctx VT St Pick eval addM batchM forL eval_bind eval_pure lone pairs dl)
open ShrincsGolfCandidate.Match (Shp eqr vls lst luv sel exl scan prs lon)
theorem aligned (h : World) (c : Ctx) (ask : Ask) (rep : Represents c ask)
  (t : Tr) (k i : Nat) :
  seenAndUsable (bat h c t k i)=idealLists (shape t) (orcT h c ask t k i):=by
 induction t generalizing k i with
 | tip r=>exact tip_scan h c ask rep r k i
 | join b n l r il ir =>
  rw [physical_join h c ask rep,il,ir]
  exact (ideal_join b n (shape l) (shape r)
   (orcT h c ask l (k-1) (2*i),orcT h c ask r (k-1) (2*i+1))
   (fun p=>h (ask k i 0 p.1 p.2))).symm
theorem batch_scan (h : World) (c : Ctx) (ask : Ask) (rep : Represents c ask)
  (t : Tr) (k i : Nat) :
  (eval h (batchM c t k i (St.init t))).1 =
   vls (project 120) residue (shape t) (orcT h c ask t k i) ∧
  (eval h (batchM c t k i (St.init t))).2.map VT.val =
   luv (project 120) residue (shape t) (orcT h c ask t k i) :=
 Prod.mk.inj (aligned h c ask rep t k i)
end A156.Virtual
end
end
section
noncomputable section
namespace A156.Virtual
open A156.Flow A156.Window A156.Sampling A156.Trace
open A156.Frozen (Tr Ctx VT St Pick eval addM batchM forL eval_bind eval_pure lone pairs dl)
open ShrincsGolfCandidate.Match (Shp eqr vls lst luv sel exl scan prs lon)
open ShrincsGolfCandidate.Match (Fulln)
open A156.P2.CursorBridge (BatchCap topMatch_isSome_of_batch)
theorem full_batch (h : World) (c : Ctx) (ask : Ask) (rep : Represents c ask)
  (t : Tr) (k i : Nat)
  (ok : Fulln (scan (project 120) residue) (shape t) (orcT h c ask t k i).1) :
  BatchCap h c t k i:=by
 cases t with
 | tip r=>exact True.intro
 | join b n l r =>
  exact full_pairs (b:=b) (n:=n) (l:=shape l) (r:=shape r)
   (orcT h c ask l (k-1) (2*i),orcT h c ask r (k-1) (2*i+1))
   (bat h c l (k-1) (2*i)).2 (bat h c r (k-1) (2*i+1)).2
   (batch_scan h c ask rep l (k-1) (2*i)).2 (batch_scan h c ask rep r (k-1) (2*i+1)).2 ok
def topPhysical (rows : List Node) (h : World) :
  Shp.Orc Node Answer (shape (Frozen.htShape 3)) :=
 (orcT h (Frozen.treeCtx 3 0 rows) (treeAsk 3 0)
  (Frozen.htShape 3) (Frozen.ht 3) 0).1
theorem top_success (h : World) (rows : List Node)
  (ok : Fulln (scan (project 120) residue) (shape (Frozen.htShape 3)) (topPhysical rows h)) :
  (eval h (Frozen.topMatch rows)).isSome=true :=
 topMatch_isSome_of_batch h rows (full_batch h _ _ (tree_rep 3 0 rows)
  (Frozen.htShape 3) (Frozen.ht 3) 0 ok)
end A156.Virtual
end
end
section
noncomputable section
namespace A156.Virtual
open A156.Flow A156.Window A156.Sampling A156.Frequency A156.Supply A156.Support
open A156.Frozen (Tr Ctx VT St Pick eval batchM ownerShape ownerLog htShape lower
 startCursor ownerCtx treeCtx ht)
open ShrincsGolfCandidate.Match (Shp vls scan)
open A156.P2.CursorBridge (evalNodes CleanBatch CleanRoot BatchCap evalNodes_eq_batchM_init
 owner_cursorPair_of_batch tree_cursorPair_of_batch)
theorem discovered_eq (g : World) (c : Ctx) (ask : Ask) (rep : Represents c ask)
  (t : Tr) (k i : Nat) :
  evalNodes g c t k i=vls (project 120) residue (shape t) (orcT g c ask t k i) :=
 (evalNodes_eq_batchM_init g c t k i).trans (batch_scan g c ask rep t k i).1
theorem clean_root_iff (g : World) (c : Ctx) (ask : Ask) (rep : Represents c ask)
  (t : Tr) (k i : Nat) :
  CleanRoot g c t k i ↔ CleanLists (shape t) (orcT g c ask t k i).1:=by
 have sub (s : Tr) (u v : Nat) : CleanBatch g c s u v ↔
   CleanRoot g c s u v∧(vls (project 120) residue (shape s) (orcT g c ask s u v)).Nodup:=by
  rw [← discovered_eq g c ask rep]
  cases s <;> simp only [CleanBatch,CleanRoot,true_and,and_assoc]
 induction t generalizing k i with
 | tip r=>exact Iff.rfl
 | join b n l r il ir =>
  rw [CleanRoot,sub l,sub r]
  have left:=il (k-1) (2*i)
  have right:=ir (k-1) (2*i+1)
  simp only [orcT,shape,CleanLists]
  exact ⟨fun h=>⟨⟨left.mp h.1.1,right.mp h.2.1⟩,h.1.2,h.2.2⟩,
   fun h=>⟨⟨left.mpr h.1.1,h.2.1⟩,⟨right.mpr h.1.2,h.2.2⟩⟩⟩
theorem ready_physical (g : World) (c : Ctx) (ask : Ask) (rep : Represents c ask)
  (t : Tr) (k i : Nat)
  (ok : Ready (scan (project 120) residue) (shape t) (orcT g c ask t k i).1) :
  CleanRoot g c t k i∧BatchCap g c t k i :=
 ⟨(clean_root_iff g c ask rep t k i).mpr ok.1,full_batch g c ask rep t k i ok.2⟩
theorem owner_ready : OwnerReady (scan (project 120) residue):=by
 intro p tops g ok
 have h:=ready_physical g _ _ (owner_rep (positionWord p) tops)
  (ownerShape (ownerLog p)) (ownerLog p) 0 ok
 exact owner_cursorPair_of_batch p tops g h.1 h.2
theorem tree_ready : TreeReady (scan (project 120) residue):=by
 intro l nz p rs g ok
 have h:=ready_physical g _ _ (tree_rep (lower l).val (treeAt p (lower l)) rs)
  (htShape (lower l).val) (ht (lower l).val) 0 ok
 exact tree_cursorPair_of_batch l nz p rs g h.1 h.2
theorem concrete_sameLayer (pack : Frozen.Packer) (sk : Secret) (u : Verifier)
  (z : World) (a : Leaves.Atlas) :
  Pools.sameLayer a (Shared.worlds pack sk u z) (Physical.view (Shared.control pack) sk) :=
 joint_sameLayer _ pack sk u z a owner_ready tree_ready
end A156.Virtual
end
end
section
noncomputable section
namespace A156.P2.FreshFail
open A156.Trace A156.Frequency A156.Window A156.Paid A156.Sampling A156.Finite
open A156.Flow A156.Detach A156.Frozen A156.Support A156.Supply A156.TopSep
open A156.Offer A156.OfferFresh A156.OfferCheck A156.Numbers A156.Shared
open A156.Virtual A156.P2 A156.P2.Wire A156.P2.Hard
open ShrincsGolfCandidate.Match (scan)
open scoped Classical
attribute [local irreducible] Frozen.advance Frozen.ownerShape Frozen.htShape Flow.search
theorem spare_eq_need (l : Layer) : OfferCheck.spare true l=A156.Virtual.need l:=by
 rcases l with ⟨l,hl⟩
 match l with
 | 0=>rfl
 | 1=>rfl
 | 2=>rfl
 | 3=>rfl
 | _ + 4=>omega
theorem frozen_fts_fresh_fail_den (sk : Secret) (msg : Message)
  (p : Position) (nd : Node) (f : Forest) (x : Material) (xs : List World)
  (hbal : ∀ q,(flowQueryLayout1 sk msg).isCov 0 p q∨(flowQueryLayout1 sk msg).isFQ p q→
   Balanced xs q) :
  Numbers.den 0 * failMass (pausedFtsSearch (seedOf sk) p nd f x) xs ≤
   Numbers.num 0 * xs.length:=by
 unfold pausedFtsSearch
 rw [ownerCursor_eq_ownerInitCursor p f]
 exact paused_search_den_num_of_supply (seedOf sk) p 0 nd x (.fts f)
  (ownerInitCursor p (ownerPairs f)) xs
  (OfferFresh.initial _ _ _)
  (ownerInitCursor_reads_private p (ownerPairs f))
  (fun pair=>hbal _ (.inl (wotsKey_isCov1 sk msg p 0 pair)))
  (privQueries_balanced_of_isFQ1 (fun q hq=>hbal q (.inr hq)))
  (fun g₀ _=>owner_ready_short (scan (project 120) residue) g₀ owner_ready p (ownerPairs f))
theorem frozen_fts_fresh_fail (sk : Secret) (msg : Message)
  (p : Position) (nd : Node) (f : Forest) (x : Material) (xs : List World)
  (hbal : ∀ q,(flowQueryLayout1 sk msg).isCov 0 p q∨(flowQueryLayout1 sk msg).isFQ p q→
   Balanced xs q) :
  failLe (pausedFtsSearch (seedOf sk) p nd f x) xs (a156pL 0) :=
 failLe_of_den_num (frozen_fts_fresh_fail_den sk msg p nd f x xs hbal)
theorem frozen_tree_fresh_fail_den (sk : Secret) (msg : Message)
   (v : Fin 3) (p : Position) (nd : Node) (rs : List Row) (x : Material) (xs : List World)
   (hbal : ∀ q, (flowQueryLayout1 sk msg).isCov ⟨v.val + 1, by omega⟩ p q ∨
     (flowQueryLayout1 sk msg).isTQ v p q→ Balanced xs q) :
   Numbers.den ⟨v.val + 1, by omega⟩ *
     failMass (pausedTreeSearch (seedOf sk) p v nd rs x) xs ≤
     Numbers.num ⟨v.val + 1,by omega⟩ * xs.length:=by
 let l : Layer:=⟨v.val + 1,by omega⟩
 unfold pausedTreeSearch
 rw [treeCursor_eq_treeInitCursor v p rs]
 exact paused_search_den_num_of_supply (seedOf sk) p l nd x (.lower rs)
   (treeInitCursor l p (rs.map Row.node)) xs
   (OfferFresh.initial _ _ _)
   (treeInitCursor_reads_private (layer_succ_ne_zero v) p (rs.map Row.node))
   (fun pair=>hbal _ (.inl (wotsKey_isCov1 sk msg p l pair)))
   (privQueries_balanced_of_isTQ1 (fun q hq=>hbal q (.inr hq)))
   (fun g₀ _=>by
     rw [spare_eq_need l]
     exact tree_ready_short (scan (project 120) residue) g₀ tree_ready l
       (layer_succ_ne_zero v) p (rs.map Row.node))
theorem frozen_tree_fresh_fail (sk : Secret) (msg : Message)
   (v : Fin 3) (p : Position) (nd : Node) (rs : List Row) (x : Material) (xs : List World)
   (hbal : ∀ q, (flowQueryLayout1 sk msg).isCov ⟨v.val + 1, by omega⟩ p q ∨
     (flowQueryLayout1 sk msg).isTQ v p q→ Balanced xs q) :
   failLe (pausedTreeSearch (seedOf sk) p v nd rs x) xs (a156pL ⟨v.val + 1,by omega⟩) :=
 failLe_of_den_num (frozen_tree_fresh_fail_den sk msg v p nd rs x xs hbal)
end A156.P2.FreshFail
end
end
section
noncomputable section
namespace A156.Matcher
open A156.Flow A156.Trace A156.Window A156.Sampling A156.Paid
open A156.Frozen (Ctx CoreJob Tr VT St Half eval nextM fillM eval_bind eval_pure agree)
open A156.Virtual (Ask Represents shape orcT residue agree_eq)
open ShrincsGolfCandidate.Match (disc newp tauH prs lon lt_tauH disc_prefix mem_disc Goodn lzy eqr vls)
structure Framed where
 base : Ctx
 ask : Ask
 rep : Represents base ask
def asked {α : Type} (h : World) (p : CoreJob α) :=
  (play h p.run).1.map Prod.fst
theorem asked_bind {α β : Type} (h : World) (p : CoreJob α) (k : α → CoreJob β) :
    asked h (p >>= k)=asked h p ++ asked h (k (eval h p)):=by
  change (play h (link p.run (fun x=>(k x).run))).1.map Prod.fst=_
  rw [play_link]
  exact List.map_append
theorem asked_pure {α : Type} (h : World) (a : α) :
    asked h (pure a : CoreJob α)=[]:=rfl
theorem asked_hQuery (h : World) (c : Framed) (k i n : Nat) (x y : Node) :
  asked h (c.base.ask k i n x y)=[c.ask k i n x y]:=by
 unfold asked
 rw [c.rep]
 rfl
theorem eval_hQuery (h : World) (c : Framed) (k i n : Nat) (x y : Node) :
  eval h (c.base.ask k i n x y)=project 120 (h (c.ask k i n x y)) :=
 Virtual.eval_ask h _ _ c.rep k i n x y
def dl (b n : Nat) (X Y : List Node):=(disc (agree b) X Y (X.length+Y.length)).take n
section
variable (h : World) (c : Framed)
def tv (k i n : Nat) : Node:=project 120 (h (c.ask k i n (c.base.lv k i).1 (c.base.lv k i).2))
def jv (k i : Nat) (p : Node × Node) : Node:=project 120 (h (c.ask k i 0 p.1 p.2))
def E : Tr→ Nat→ Nat→ List Node
 | .tip r,k,i=>(List.range r).map (tv h c k i)
 | .join b n l r,k,i=>(dl b n (E l (k - 1) (2 * i)) (E r (k - 1) (2 * i + 1))).map (jv h c k i)
def D (b : Nat) (l r : Tr) (k i : Nat) : List (Node × Node) :=
 disc (agree b) (E h c l (k - 1) (2 * i)) (E h c r (k - 1) (2 * i + 1)) ((E h c l (k - 1) (2 * i)).length + (E h c r (k - 1) (2 * i + 1)).length)
def ta (b : Nat) (l r : Tr) (k i m : Nat) : Nat:=tauH (agree b) (E h c l (k - 1) (2 * i)) (E h c r (k - 1) (2 * i + 1)) m
inductive Lt
 | tip (l : List Nat)
 | join (J : List (Node × Node)) (a b : Lt)
def Lt.qs : Lt→ Nat→ Nat→ List Query
 | .tip l,k,i=>l.map fun n=>c.ask k i n (c.base.lv k i).1 (c.base.lv k i).2
 | .join J a b,k,i=>J.map (fun p=>c.ask k i 0 p.1 p.2) ++ (a.qs (k - 1) (2 * i) ++ b.qs (k - 1) (2 * i + 1))
def lt : St→ Lt
 | .tip seen => .tip (List.range seen.length)
 | .join seen l r _ _ _ => .join (seen.map Prod.fst) (lt l) (lt r)
def Lz : Tr→ Nat→ Nat→ Nat→ Lt
 | .tip _,_,_,m => .tip (List.range m)
 | .join b _ l r,k,i,m => .join ((D h c b l r k i).take m) (Lz l (k - 1) (2 * i) ((ta h c b l r k i m + 1) / 2))
   (Lz r (k - 1) (2 * i + 1) (ta h c b l r k i m / 2))
def Lt.sz : Lt→ Nat
 | .tip l=>l.length
 | .join J a b=>J.length + (a.sz + b.sz)
theorem Lt.length_qs : ∀ (L : Lt) (k i : Nat),(L.qs c k i).length=L.sz
 | .tip _,_,_=>List.length_map _
 | .join J a b,k,i=>by simp only [qs,sz,List.length_append,List.length_map,length_qs a,length_qs b]
end
section
variable {α : Type} (r : α → α → Bool) (X Y : List α)
theorem tauH_eq {T s : Nat} (hs : s ≤ X.length + Y.length) (h1 : ∀ s' < s, (disc r X Y s').length < T) (h2 : T ≤ (disc r X Y s).length) :
    tauH r X Y T=s:=by
  rcases lt_trichotomy (tauH r X Y T) s with h | h | h
  · exact absurd ((lt_tauH r X Y T _).2 ⟨by omega,h1 _ h⟩) (lt_irrefl _)
  · exact h
  · have:=((lt_tauH r X Y T s).1 h).2; omega
theorem tauH_mono {T T' : Nat} (h : T ≤ T') : tauH r X Y T ≤ tauH r X Y T' := by
  by_contra hc
  have:=(lt_tauH r X Y T _).1 (not_le.1 hc)
  exact absurd ((lt_tauH r X Y T' _).2 ⟨this.1, this.2.trans_le h⟩) (lt_irrefl _)
theorem take_disc {T s : Nat} (hs : s ≤ X.length + Y.length) (h : T ≤ (disc r X Y s).length) :
    (disc r X Y (X.length + Y.length)).take T=(disc r X Y s).take T:=by
  obtain ⟨z,hz⟩:=disc_prefix r X Y hs
  rw [← hz,List.take_append_of_le_length h]
theorem disc_trunc (u v : Nat) : ∀ s,(s + 1) / 2 ≤ u→ s / 2 ≤ v→ disc r (X.take u) (Y.take v) s=disc r X Y s
 | 0,_,_=>rfl
 | s + 1,hu,hv=>by
   rw [disc,disc,disc_trunc u v s (by omega) (by omega)]
   congr 1
   unfold newp
   split_ifs with hp
   · rw [List.getElem?_take_of_lt (by omega),List.take_take,min_eq_left (by omega)]
   · rw [List.getElem?_take_of_lt (by omega),List.take_take,min_eq_left (by omega)]
theorem disc_left {s : Nat} (hs : s % 2=0) {x : α} (hx : X[s / 2]? = some x) :
    disc r X Y (s + 1)=disc r X Y s ++ ((Y.take (s / 2)).filter fun y=>r x y).map fun y=>(x,y):=by
  simp [disc,newp,hs,hx]
theorem disc_right {s : Nat} (hs : s % 2=1) {y : α} (hy : Y[s / 2]? = some y) :
    disc r X Y (s + 1)=disc r X Y s ++ ((X.take ((s + 1) / 2)).filter fun x=>r x y).map fun x=>(x,y):=by
  simp [disc,newp,hs,hy,show (s + 1) / 2=s / 2 + 1 by omega]
end
section
variable (h : World) (c : Framed)
def Mk : Tr→ Nat→ Nat→ Nat→ VT→ Prop
 | .tip _,k,i,m,.low v n=>n < m∧v=tv h c k i n
 | .join b _ tl tr,k,i,m,.up v x y=>v=jv h c k i (x.val,y.val)∧(x.val,y.val) ∈ (D h c b tl tr k i).take m ∧
   Mk tl (k - 1) (2 * i) ((ta h c b tl tr k i m + 1) / 2) x∧Mk tr (k - 1) (2 * i + 1) (ta h c b tl tr k i m / 2) y
 | _,_,_,_,_=>False
theorem Mk.mono : ∀ {t : Tr} {k i m m' : Nat} {v : VT}, m ≤ m' → Mk h c t k i m v → Mk h c t k i m' v
  | .tip _,_,_,_,_,.low _ _,hm,e=>⟨e.1.trans_le hm,e.2⟩
  | .join b _ tl tr,k,i,m,m',.up _ _ _,hm,e=>by
    have ht : ta h c b tl tr k i m ≤ ta h c b tl tr k i m' := tauH_mono _ _ _ hm
    exact ⟨e.1,(List.take_prefix_take_left hm).subset e.2.1,e.2.2.1.mono (by omega),e.2.2.2.mono (by omega)⟩
  | .tip _,_,_,_,_,.up ..,_,e=>e.elim
  | .join ..,_,_,_,_,.low ..,_,e=>e.elim
structure Fl (PL PR : Nat→ St→ Prop) (ML MR : Nat→ VT→ Prop) (X Y : List Node) (b m s : Nat) (H : Half) : Prop where
 l : PL ((s + 1) / 2) H.l
 r : PR (s / 2) H.r
 xs : H.xs.map VT.val=X.take ((s + 1) / 2)
 ys : H.ys.map VT.val=Y.take (s / 2)
 q : H.q.map (Prod.map VT.val VT.val)=(disc (agree b) X Y s).drop m
 gx : ∀ x ∈ H.xs,ML ((s + 1) / 2) x
 gy : ∀ y ∈ H.ys,MR (s / 2) y
 gq : ∀ p ∈ H.q,p.1 ∈ H.xs∧p.2 ∈ H.ys
 lx : (s + 1) / 2 ≤ X.length
 ly : s / 2 ≤ Y.length
 lm : m ≤ (disc (agree b) X Y s).length
def Inv : Tr→ Nat→ Nat→ Nat→ St→ Prop
 | .tip r,k,i,m,.tip seen=>m ≤ r∧seen=(List.range m).map (tv h c k i)∧seen.Nodup
 | .join b n tl tr,k,i,m,.join seen l r xs ys q=>m ≤ n∧m ≤ (D h c b tl tr k i).length ∧
   seen=((D h c b tl tr k i).take m).map (fun p=>(p,jv h c k i p))∧(((D h c b tl tr k i).take m).map (jv h c k i)).Nodup ∧
   Fl (fun m s=>Inv tl (k - 1) (2 * i) m s) (fun m s=>Inv tr (k - 1) (2 * i + 1) m s) (Mk h c tl (k - 1) (2 * i)) (Mk h c tr (k - 1) (2 * i + 1))
    (E h c tl (k - 1) (2 * i)) (E h c tr (k - 1) (2 * i + 1)) b m (ta h c b tl tr k i m) ⟨l,r,xs,ys,q⟩
 | _,_,_,_,_=>False
def Pre : Tr→ Nat→ Nat→ St→ Prop
 | .tip r,k,i,.tip seen=>seen.length ≤ r∧seen=(List.range seen.length).map (tv h c k i)
 | .join b n tl tr,k,i,.join seen l r _ _ _=>(∃ m ≤ n,seen=((D h c b tl tr k i).take m).map (fun p=>(p,jv h c k i p)) ∧
   ((D h c b tl tr k i).take m).Nodup)∧Pre tl (k - 1) (2 * i) l∧Pre tr (k - 1) (2 * i + 1) r
 | _,_,_,_=>False
theorem Inv.pre : ∀ {t : Tr} {k i m : Nat} {s : St},Inv h c t k i m s→ Pre h c t k i s
  | .tip _,_,_,_,.tip _,e=>by
    obtain ⟨h1,rfl,_⟩:=e
    simpa [Pre] using h1
  | .join ..,_,_,m,.join ..,e=>⟨⟨m,e.1,e.2.2.1,e.2.2.2.1.of_map⟩,Inv.pre e.2.2.2.2.l,Inv.pre e.2.2.2.2.r⟩
  | .tip _,_,_,_,.join ..,e=>e.elim
  | .join ..,_,_,_,.tip _,e=>e.elim
theorem Inv.lt : ∀ {t : Tr} {k i m : Nat} {s : St},Inv h c t k i m s→ lt s=Lz h c t k i m
  | .tip _,_,_,_,.tip _,e=>by
    obtain ⟨h1,rfl,_⟩:=e
    simp [Matcher.lt,Lz]
  | .join ..,_,_,m,.join ..,e=>by
    obtain ⟨_,_,rfl,_,e⟩:=e
    simp only [Matcher.lt,Lz,Inv.lt e.l,Inv.lt e.r,List.map_map]
    congr 1
    exact List.map_id _
  | .tip _,_,_,_,.join ..,e=>e.elim
  | .join ..,_,_,_,.tip _,e=>e.elim
theorem Inv.nodup : ∀ {t : Tr} {k i m : Nat} {s : St},Inv h c t k i m s→ ((E h c t k i).take m).Nodup
  | .tip _,_,_,_,.tip _,e=>by
    obtain ⟨h1,rfl,h2⟩:=e
    rw [E,← List.map_take,List.take_range,min_eq_left h1]; exact h2
  | .join b n tl tr,k,i,m,.join ..,e=>by
    have : (E h c (.join b n tl tr) k i).take m=((D h c b tl tr k i).take m).map (jv h c k i):=by
      rw [E,← List.map_take,dl,List.take_take,min_eq_left e.1]; rfl
    rw [this]; exact e.2.2.2.1
  | .tip _,_,_,_,.join ..,e=>e.elim
  | .join ..,_,_,_,.tip _,e=>e.elim
theorem inv_init : ∀ (t : Tr) (k i : Nat),Inv h c t k i 0 (St.init t)
 | .tip _,_,_=>⟨Nat.zero_le _,rfl,List.nodup_nil⟩
 | .join b n tl tr,k,i=>by
  have e : ta h c b tl tr k i 0=0:=tauH_eq _ _ _ (Nat.zero_le _) (fun _ h=>absurd h (Nat.not_lt_zero _)) (Nat.zero_le _)
  refine ⟨Nat.zero_le _,Nat.zero_le _,rfl,List.nodup_nil,?_⟩
  rw [e]
  exact ⟨inv_init tl _ _,inv_init tr _ _,rfl,rfl,rfl,by simp,by simp,by simp,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
def WFt : Tr→ Prop
 | .tip _=>True
 | .join _ n l r=>0 < n∧0 < l.cap∧l.cap=r.cap∧WFt l∧WFt r
def Gd : Tr→ Nat→ Nat→ Prop
 | .tip _,_,_=>True
 | .join b n l r,k,i=>(Gd l (k - 1) (2 * i)∧Gd r (k - 1) (2 * i + 1))∧(E h c l (k - 1) (2 * i)).Nodup∧(E h c r (k - 1) (2 * i + 1)).Nodup ∧
   n ≤ (D h c b l r k i).length
theorem E_len : ∀ (t : Tr) (k i : Nat),(E h c t k i).length ≤ t.cap
 | .tip _,_,_=>by simp [E,Tr.cap]
 | .join ..,_,_=>by rw [E,List.length_map]; exact List.length_take_le _ _
theorem Gd.len : ∀ {t : Tr} {k i : Nat},Gd h c t k i→ (E h c t k i).length=t.cap
  | .tip _,_,_,_=>by simp [E,Tr.cap]
  | .join ..,_,_,e=>by rw [E,List.length_map]; exact List.length_take.trans (min_eq_left e.2.2.2)
def Bad (t : Tr) (k i m : Nat) : Prop:=WFt t→ Gd h c t k i→ (E h c t k i).Nodup→ t.cap ≤ m
def Nx (t : Tr) (k i : Nat) (nx : St→ CoreJob (Option VT × St)) : Prop := ∀ m s,Inv h c t k i m s→
 (asked h (nx s) ++ (lt s).qs c k i).Perm ((lt (eval h (nx s)).2).qs c k i) ∧
 ((∃ v,(eval h (nx s)).1=some v∧(E h c t k i)[m]? = some v.val∧Mk h c t k i (m + 1) v∧Inv h c t k i (m + 1) (eval h (nx s)).2) ∨
  ((eval h (nx s)).1=none∧Pre h c t k i (eval h (nx s)).2∧Bad h c t k i m))
abbrev Flt (b : Nat) (tl tr : Tr) (k i m s : Nat) (H : Half) : Prop :=
 Fl (fun m s=>Inv h c tl (k - 1) (2 * i) m s) (fun m s=>Inv h c tr (k - 1) (2 * i + 1) m s) (Mk h c tl (k - 1) (2 * i)) (Mk h c tr (k - 1) (2 * i + 1))
  (E h c tl (k - 1) (2 * i)) (E h c tr (k - 1) (2 * i + 1)) b m s H
theorem take_next {α : Type} {X : List α} {j : Nat} {x : α} (hx : X[j]? = some x) : X.take (j + 1)=X.take j ++ [x]:=by
  rw [List.take_add_one,hx]; rfl
theorem lt_of_get {α : Type} {X : List α} {j : Nat} {x : α} (hx : X[j]? = some x) : j + 1 ≤ X.length:=by
  by_contra hc
  rw [List.getElem?_eq_none (by omega)] at hx; cases hx
theorem new_left (b : Nat) (x : VT) (ys : List VT) : ((ys.filter fun y=>agree b x.val y.val).map fun y=>(x,y)).map (Prod.map VT.val VT.val) =
  ((ys.map VT.val).filter fun y=>agree b x.val y).map fun y=>(x.val,y):=by
 rw [List.filter_map,List.map_map,List.map_map]; rfl
theorem new_right (b : Nat) (y : VT) (xs : List VT) : ((xs.filter fun x=>agree b x.val y.val).map fun x=>(x,y)).map (Prod.map VT.val VT.val) =
  ((xs.map VT.val).filter fun x=>agree b x y.val).map fun x=>(x,y.val):=by
 rw [List.filter_map,List.map_map,List.map_map]; rfl
theorem fill_spec {b : Nat} {tl tr : Tr} {k i : Nat} {nl nr : St→ CoreJob (Option VT × St)} (hl : Nx h c tl (k - 1) (2 * i) nl)
    (hr : Nx h c tr (k - 1) (2 * i + 1) nr) (m : Nat) : ∀ fuel H s,Flt h c b tl tr k i m s H→
      (∀ s' < s, (disc (agree b) (E h c tl (k - 1) (2 * i)) (E h c tr (k - 1) (2 * i + 1)) s').length ≤ m) → tl.cap + tr.cap ≤ fuel + s →
      (asked h (fillM b nl nr fuel H) ++ ((lt H.l).qs c (k - 1) (2 * i) ++ (lt H.r).qs c (k - 1) (2 * i + 1))).Perm
        ((lt (eval h (fillM b nl nr fuel H)).2.l).qs c (k - 1) (2 * i) ++ (lt (eval h (fillM b nl nr fuel H)).2.r).qs c (k - 1) (2 * i + 1)) ∧
      (((eval h (fillM b nl nr fuel H)).1=true∧(eval h (fillM b nl nr fuel H)).2.q ≠ [] ∧
          ∃ s', Flt h c b tl tr k i m s' (eval h (fillM b nl nr fuel H)).2 ∧
            ∀ s'' < s', (disc (agree b) (E h c tl (k - 1) (2 * i)) (E h c tr (k - 1) (2 * i + 1)) s'').length ≤ m) ∨
        ((eval h (fillM b nl nr fuel H)).1=false∧(eval h (fillM b nl nr fuel H)).2.q=[] ∧
          Pre h c tl (k - 1) (2 * i) (eval h (fillM b nl nr fuel H)).2.l∧Pre h c tr (k - 1) (2 * i + 1) (eval h (fillM b nl nr fuel H)).2.r ∧
          (tl.cap=tr.cap→ WFt tl→ WFt tr→ Gd h c tl (k - 1) (2 * i)→ Gd h c tr (k - 1) (2 * i + 1)→ (E h c tl (k - 1) (2 * i)).Nodup→
            (E h c tr (k - 1) (2 * i + 1)).Nodup→ (D h c b tl tr k i).length ≤ m)))
  | fuel,H,s,e,hs,hf=>by
    by_cases hq : H.q=[]
    swap
    ·
      have : fillM b nl nr fuel H=pure (true,H):=by
        have : (!H.q.isEmpty)=true:=by simpa [List.isEmpty_iff] using hq
        cases fuel <;> simp [fillM,this]
      rw [this]
      exact ⟨by simp [asked_pure,eval_pure],.inl ⟨rfl,hq,s,e,hs⟩⟩
    have hd : (disc (agree b) (E h c tl (k - 1) (2 * i)) (E h c tr (k - 1) (2 * i + 1)) s).length=m:=by
      have:=e.q
      rw [hq] at this
      exact le_antisymm (List.drop_eq_nil_iff.1 this.symm) e.lm
    have hK : (E h c tl (k - 1) (2 * i)).length + (E h c tr (k - 1) (2 * i + 1)).length ≤ s→ (D h c b tl tr k i).length ≤ m:=fun hk=>by
      have a := e.lx; have a' := e.ly
      rw [D,show (E h c tl (k - 1) (2 * i)).length + (E h c tr (k - 1) (2 * i + 1)).length=s by omega,hd]
    have ha : H.xs.length=(s + 1) / 2:=by
      rw [← List.length_map (f:=VT.val),e.xs,List.length_take,min_eq_left e.lx]
    have hb : H.ys.length=s / 2:=by
      rw [← List.length_map (f:=VT.val),e.ys,List.length_take,min_eq_left e.ly]
    have hne : (!H.q.isEmpty)=false:=by simp [hq]
    match fuel with
    | 0 =>
      have : fillM b nl nr 0 H=pure (false,H):=by simp [fillM,hq]
      rw [this]
      refine ⟨by simp [asked_pure,eval_pure],.inr ⟨rfl,hq,e.l.pre,e.r.pre,fun _ _ _ _ _ _ _=>hK ?_⟩⟩
      have:=E_len h c tl (k - 1) (2 * i); have:=E_len h c tr (k - 1) (2 * i + 1); omega
    | fuel + 1 =>
      rw [fillM,if_neg (by simp [hne])]
      by_cases hp : s % 2=0
      · rw [if_pos (by omega)]
        obtain ⟨p1,p2⟩:=hl _ _ e.l
        simp only [asked_bind,eval_bind]
        generalize eval h (nl H.l)=y at p1 p2 ⊢
        obtain ⟨y,l'⟩:=y
        rcases p2 with ⟨v,rfl,g1,g2,g3⟩ | ⟨rfl,g1,g2⟩
        · have e2 : (s + 1) / 2 = s / 2 := by omega
          have e3 : (s + 1 + 1) / 2=s / 2 + 1:=by omega
          rw [e2] at g1 g2 g3
          have dn:=disc_left (agree b) _ (E h c tr (k - 1) (2 * i + 1)) hp g1
          have key := fill_spec hl hr m fuel { H with l := l', xs := H.xs ++ [v], q := (H.ys.filter fun y => agree b v.val y.val).map fun y => (v, y) } (s + 1)
            ⟨by rw [e3]; exact g3, by rw [e2]; exact e.r, by rw [e3, take_next g1, List.map_append, e.xs, e2]; rfl, by rw [e2]; exact e.ys,
              by
                show List.map _ _=_
                rw [new_left,e.ys,dn,← hd,List.drop_left],
              by
                intro x hx
                rw [e3]
                rcases List.mem_append.1 hx with hx | hx
                · exact (e.gx x hx).mono _ _ (by omega)
                · rw [List.mem_singleton.1 hx]; exact g2,
              by rw [e2]; exact e.gy,
              by
                intro p hp
                simp only [List.mem_map,List.mem_filter] at hp
                obtain ⟨y,hy,rfl⟩:=hp
                exact ⟨List.mem_append_right _ (List.mem_singleton.2 rfl),hy.1⟩,
              by rw [e3]; exact lt_of_get g1,by rw [e2]; exact e.ly,by rw [dn,List.length_append]; omega⟩
            (fun s' hs' => (Nat.lt_succ_iff_lt_or_eq.1 hs').elim (hs s') fun e => by rw [e, hd]) (by omega)
          refine ⟨List.Perm.trans ?_ key.1,key.2⟩
          dsimp only at p1 ⊢
          rw [List.append_assoc]
          refine (List.perm_append_comm_assoc _ _ _).trans (List.Perm.append_left _ ?_)
          rw [← List.append_assoc]
          exact p1.append_right _
        · refine ⟨?_,.inr ⟨rfl,hq,g1,e.r.pre,fun c1 w1 w2 d1 d2 n1 n2=>hK ?_⟩⟩
          · simp only [asked_pure,List.append_nil,eval_pure]
            rw [← List.append_assoc]
            exact p1.append_right _
          · have:=g2 w1 d1 n1; have:=d1.len; have:=d2.len; omega
      · rw [if_neg (by omega)]
        obtain ⟨p1,p2⟩:=hr _ _ e.r
        simp only [asked_bind,eval_bind]
        generalize eval h (nr H.r)=y at p1 p2 ⊢
        obtain ⟨y,r'⟩:=y
        have mv : ∀ A B C : List Query,(A ++ (B ++ C)).Perm (B ++ (A ++ C)):=fun _ _ _=>List.perm_append_comm_assoc _ _ _
        rcases p2 with ⟨v,rfl,g1,g2,g3⟩ | ⟨rfl,g1,g2⟩
        · have e2 : (s + 1 + 1) / 2 = (s + 1) / 2 := by omega
          have e3 : (s + 1) / 2=s / 2 + 1:=by omega
          have dn:=disc_right (agree b) (E h c tl (k - 1) (2 * i)) _ (by omega : s % 2=1) g1
          have key := fill_spec hl hr m fuel { H with r := r', ys := H.ys ++ [v], q := (H.xs.filter fun x => agree b x.val v.val).map fun x => (x, v) } (s + 1)
            ⟨by rw [e2]; exact e.l, by rw [e3]; exact g3, by rw [e2]; exact e.xs, by rw [e3, take_next g1, List.map_append, e.ys]; rfl,
              by
                show List.map _ _=_
                rw [new_right,e.xs,dn,← hd,List.drop_left],
              by rw [e2]; exact e.gx,
              by
                intro x hx
                rw [e3]
                rcases List.mem_append.1 hx with hx | hx
                · exact (e.gy x hx).mono _ _ (by omega)
                · rw [List.mem_singleton.1 hx]; exact g2,
              by
                intro p hp
                simp only [List.mem_map,List.mem_filter] at hp
                obtain ⟨y,hy,rfl⟩:=hp
                exact ⟨hy.1,List.mem_append_right _ (List.mem_singleton.2 rfl)⟩,
              by rw [e2]; exact e.lx,by rw [e3]; exact lt_of_get g1,by rw [dn,List.length_append]; omega⟩
            (fun s' hs' => (Nat.lt_succ_iff_lt_or_eq.1 hs').elim (hs s') fun e => by rw [e, hd]) (by omega)
          refine ⟨List.Perm.trans ?_ key.1,key.2⟩
          dsimp only at p1 ⊢
          rw [List.append_assoc]
          refine (mv _ _ _).trans (List.Perm.append_left _ ?_)
          exact (mv _ _ _).trans (p1.append_left _)
        · refine ⟨?_,.inr ⟨rfl,hq,e.l.pre,g1,fun c1 w1 w2 d1 d2 n1 n2 => ?_⟩⟩
          · simp only [asked_pure,List.append_nil,eval_pure]
            exact (mv _ _ _).trans (p1.append_left _)
          · have:=g2 w2 d2 n2; have:=d1.len; have:=d2.len; have:=e.lx; omega
theorem fl_ta {b : Nat} {tl tr : Tr} {k i m s : Nat} {H : Half} (e : Flt h c b tl tr k i m s H) (hq : H.q ≠ [])
    (hs : ∀ s' < s, (disc (agree b) (E h c tl (k - 1) (2 * i)) (E h c tr (k - 1) (2 * i + 1)) s').length ≤ m) :
    s ≤ (E h c tl (k - 1) (2 * i)).length + (E h c tr (k - 1) (2 * i + 1)).length ∧
      m + 1 ≤ (disc (agree b) (E h c tl (k - 1) (2 * i)) (E h c tr (k - 1) (2 * i + 1)) s).length∧ta h c b tl tr k i (m + 1)=s:=by
  have h1:=e.lx
  have h2:=e.ly
  have h3 : m + 1 ≤ (disc (agree b) (E h c tl (k - 1) (2 * i)) (E h c tr (k - 1) (2 * i + 1)) s).length:=by
    by_contra hc
    have:=e.q
    rw [List.drop_eq_nil_of_le (by omega)] at this
    exact hq (List.map_eq_nil_iff.1 this)
  exact ⟨by omega, h3, tauH_eq _ _ _ (by omega) (fun s' hs' => Nat.lt_succ_of_le (hs s' hs')) h3⟩
theorem next_spec : ∀ t k i,Nx h c t k i (nextM c.base t k i)
 | .tip r,k,i,m,.tip seen,e=>by
   obtain ⟨e1,rfl,e2⟩:=e
   rw [nextM]
   simp only [List.length_map,List.length_range]
   by_cases hm : m < r
   · rw [if_pos hm]
     simp only [asked_bind,eval_bind,asked_hQuery h c,asked_pure,eval_hQuery h c,eval_pure,List.append_nil]
     have ev : project 120 (h (c.ask k i m (c.base.lv k i).1 (c.base.lv k i).2))=tv h c k i m:=rfl
     have eE : (E h c (.tip r) k i)[m]? = some (tv h c k i m):=by simp [E,hm]
     have es : (List.range m).map (tv h c k i) ++ [tv h c k i m]=(List.range (m + 1)).map (tv h c k i):=by simp [List.range_succ]
     simp only [ev,es]
     refine ⟨?_,?_⟩
     · simp only [lt,Lt.qs,List.length_append,List.length_singleton,List.length_map,List.length_range,List.range_succ,List.map_append,List.map_singleton]
       exact List.perm_append_comm
     · by_cases hc : tv h c k i m ∈ (List.range m).map (tv h c k i)
       · right
         refine ⟨by rw [if_pos (by simpa using hc)],⟨by simpa using hm,by simp⟩,fun _ _ hn => ?_⟩
         exfalso
         have : ((List.range (m + 1)).map (tv h c k i)).Nodup:=hn.sublist ((List.range_sublist.2 hm).map _)
         rw [← es] at this
         exact (List.nodup_append'.1 this).2.2 hc (List.mem_singleton.2 rfl)
       · left
         refine ⟨.low (tv h c k i m) m,by rw [if_neg (by simpa using hc)],eE,⟨Nat.lt_succ_self m,rfl⟩,hm,rfl,?_⟩
         rw [← es]
         exact List.nodup_append'.2 ⟨e2, List.nodup_singleton _, fun x hx hx' => hc (List.mem_singleton.1 hx' ▸ hx)⟩
   · rw [if_neg hm]
     refine ⟨by simp [asked_pure,eval_pure],.inr ⟨rfl,⟨by simpa using e1,by simp⟩,fun _ _ _=>not_lt.1 hm⟩⟩
 | .tip _,_,_,_,.join ..,e=>e.elim
 | .join ..,_,_,_,.tip _,e=>e.elim
 | .join b n tl tr,k,i,m,.join seen l r xs ys q,e=>by
   have e0:=e
   obtain ⟨e1,e2,e3,e4,e5⟩:=e
   have hlen : seen.length=m:=by rw [e3,List.length_map,List.length_take,min_eq_left e2]
   rw [nextM,hlen]
   by_cases hm : m < n
   swap
   · rw [if_neg hm]
     exact ⟨by simp [asked_pure,eval_pure],.inr ⟨rfl,e0.pre,fun _ _ _=>not_lt.1 hm⟩⟩
   rw [if_pos hm]
   obtain ⟨p1,p2⟩:=fill_spec h c (b:=b) (next_spec tl (k - 1) (2 * i)) (next_spec tr (k - 1) (2 * i + 1)) m (tl.cap + tr.cap) ⟨l,r,xs,ys,q⟩ _ e5
     (fun s' hs' => (((lt_tauH _ _ _ _ _).1 hs').2).le) (Nat.le_add_right _ _)
   simp only [asked_bind,eval_bind]
   generalize eval h (fillM b (nextM c.base tl (k - 1) (2 * i)) (nextM c.base tr (k - 1) (2 * i + 1)) (tl.cap + tr.cap) ⟨l,r,xs,ys,q⟩)=y at p1 p2 ⊢
   obtain ⟨ok,⟨l',r',xs',ys',q'⟩⟩:=y
   have mv : ∀ A B C : List Query,(A ++ (B ++ C)).Perm (B ++ (A ++ C)):=fun _ _ _=>List.perm_append_comm_assoc _ _ _
   rcases p2 with ⟨o1,o2,s,f1,f2⟩ | ⟨o1,o2,f1,f2,f3⟩
   · dsimp only at o1 o2 f1 p1
     subst o1
     obtain ⟨t1,t2,t3⟩:=fl_ta h c f1 o2 f2
     obtain ⟨p,q',rfl⟩:=List.exists_cons_of_ne_nil o2
     have hq:=f1.q
     rw [List.drop_eq_getElem_cons (by omega),List.map_cons] at hq
     obtain ⟨hp,hq'⟩:=List.cons.inj hq
     have tk : (D h c b tl tr k i).take (m + 1)=(disc (agree b) (E h c tl (k - 1) (2 * i)) (E h c tr (k - 1) (2 * i + 1)) s).take (m + 1) :=
       take_disc _ _ _ t1 t2
     have hDl : m + 1 ≤ (D h c b tl tr k i).length:=t2.trans (disc_prefix _ _ _ t1).length_le
     have hg : (D h c b tl tr k i)[m]? = some (p.1.val,p.2.val):=by
       have a : ((D h c b tl tr k i).take (m + 1))[m]? = (D h c b tl tr k i)[m]? := List.getElem?_take_of_lt (Nat.lt_succ_self m)
       rw [← a,tk,List.getElem?_take_of_lt (Nat.lt_succ_self m),List.getElem?_eq_getElem (by omega),← hp]; rfl
     have tn:=take_next hg
     have hE : (E h c (.join b n tl tr) k i)[m]? = some (jv h c k i (p.1.val,p.2.val)):=by
       rw [E,dl,List.getElem?_map,List.getElem?_take_of_lt hm]
       show Option.map _ ((D h c b tl tr k i)[m]?)=_
       rw [hg]; rfl
     simp only [asked_bind,eval_bind,asked_hQuery h c,asked_pure,eval_hQuery h c,eval_pure,List.append_nil]
     have ev : project 120 (h (c.ask k i 0 p.1.val p.2.val))=jv h c k i (p.1.val,p.2.val):=rfl
     have es : seen ++ [((p.1.val,p.2.val),jv h c k i (p.1.val,p.2.val))]=((D h c b tl tr k i).take (m + 1)).map (fun p=>(p,jv h c k i p)):=by
       rw [tn,List.map_append,e3]; rfl
     have e6 : seen.map Prod.snd=((D h c b tl tr k i).take m).map (jv h c k i):=by rw [e3,List.map_map]; rfl
     have pm:=f1.gq p (List.mem_cons_self ..)
     simp only [ev,es]
     refine ⟨?_,?_⟩
     · rw [← es]
       simp only [lt,Lt.qs,List.map_append,List.map_singleton]
       refine List.Perm.trans ?_ (List.Perm.append_left _ p1)
       simp only [List.append_assoc]
       exact (mv _ _ _).trans (((mv _ _ _).append_left _).trans (mv _ _ _))
     · by_cases hc : jv h c k i (p.1.val,p.2.val) ∈ seen.map Prod.snd
       · right
         refine ⟨by rw [if_pos (by simpa using hc)],⟨⟨m + 1,hm,rfl,?_⟩,f1.l.pre,f1.r.pre⟩,fun _ _ hn => ?_⟩
         · rw [tk,← disc_trunc (agree b) _ _ ((s + 1) / 2) (s / 2) s le_rfl le_rfl]
           exact (ShrincsGolfCandidate.Match.disc_nodup _ _ _ f1.l.nodup f1.r.nodup _).sublist (List.take_sublist _ _)
         · exfalso
           have a : (((D h c b tl tr k i).take (m + 1)).map (jv h c k i)).Nodup:=hn.sublist (((List.take_sublist_take_left hm)).map _)
           rw [tn,List.map_append] at a
           rw [e6] at hc
           exact (List.nodup_append'.1 a).2.2 hc (List.mem_singleton.2 rfl)
       · left
         refine ⟨.up (jv h c k i (p.1.val,p.2.val)) p.1 p.2,by rw [if_neg (by simpa using hc)],hE,?_,hm,hDl,rfl,?_,?_⟩
         · refine ⟨rfl,?_,?_,?_⟩
           · rw [tn]; exact List.mem_append_right _ (List.mem_singleton.2 rfl)
           · rw [t3]; exact f1.gx _ pm.1
           · rw [t3]; exact f1.gy _ pm.2
         · rw [tn,List.map_append]
           rw [e6] at hc
           exact List.nodup_append'.2 ⟨e4, List.nodup_singleton _, fun x hx hx' => hc (List.mem_singleton.1 hx' ▸ hx)⟩
         · rw [t3]
           exact ⟨f1.l,f1.r,f1.xs,f1.ys,hq',f1.gx,f1.gy,fun p hp=>f1.gq p (List.mem_cons_of_mem _ hp),f1.lx,f1.ly,t2⟩
   · dsimp only at o1 o2 f1 f2 p1
     subst o1 o2
     simp only [asked_pure,eval_pure,List.append_nil]
     refine ⟨?_,.inr ⟨trivial,⟨⟨m,e1,e3,e4.of_map⟩,f1,f2⟩,fun w g _ => ?_⟩⟩
     · simp only [lt,Lt.qs]
       exact (mv _ _ _).trans (p1.append_left _)
     · exact absurd (f3 w.2.2.1 w.2.2.2.1 w.2.2.2.2 g.1.1 g.1.2 g.2.1 g.2.2.1) (by have:=g.2.2.2; omega)
end
end A156.Matcher
end
end

