import ShrincsGolfCandidate.Caps2833.Logical.Honest
import ShrincsGolfCandidate.Caps2833.Semantics.OracleSites
import ShrincsGolfCandidate.Caps2833.Security.ForestFrame
import ShrincsGolfCandidate.Caps2833.Forest.Properties
import ShrincsGolfCandidate.F5_2871.Completeness
import ShrincsGolfCandidate.Caps2833.Logical.WotsMass
import ShrincsGolfCandidate.Caps2833.Logical.Conditioning
import ShrincsGolfCandidate.Caps2833.Logical.GateMass
import ShrincsGolfCandidate.Caps2833.Logical.Count
import ShrincsGolfCandidate.Caps2833.Forest.Decode
import ShrincsGolfCandidate.Caps2833.Forest.Root
import ShrincsGolfCandidate.Caps2833.Logical.OracleLaw
import ShrincsGolfCandidate.Caps2833.Logical.BlockDeadline
import ShrincsGolfCandidate.Caps2833.Signer.ForestCanonicalDomain

set_option Elab.async false

section

namespace ShrincsGolfCandidate.Caps2833.Logical.Coordinates
open ShrincsGolf F5Caps2833 F5_2871.Completeness
set_option autoImplicit false
set_option maxHeartbeats 1500000

def rawChild (v : Dig) : Challenge.Child := ⟨v.toNat,v.isLt⟩
def cap (p : Position) (l : Fin 4) := (params (route p) l.val).block*183
def counter (p : Position) (l : Fin 4) (c : Fin (cap p l)) : Challenge.Counter :=
  ⟨c.val, c.isLt.trans (layerFacts (route p) l).2.2.2.2.2.2.2⟩

theorem actual (p : Position) (l : Fin 4) (c : Challenge.Counter) (v : Dig) :
  digestQuery l.val (leafId p l) (treeId p l) c.val v=Challenge.challenge p l c (rawChild v) := by
  have ht := OracleSites.location_bound p l
  have hh:=Challenge.head_bound p l c
  simp only [digestQuery,Challenge.challenge,Challenge.payload,leafId,treeId,
    show (36+256*l.val+4096*(Address.physical p l).2+2^24*c.val)%2^64=Challenge.firstWord p l c from Nat.mod_eq_of_lt hh,
    Nat.mod_eq_of_lt ht,rawChild]

def challenge (p : Position) (v : Fin 4 → Dig) :
    (Σ l : Fin 4, Fin (cap p l)) ↪ BoundedQuery where
  toFun := fun j=>bounded (Challenge.challenge p j.1 (counter p j.1 j.2) (rawChild (v j.1))) (by exact (show 0<6 by decide))
  inj' := by
    rintro ⟨l,c⟩ ⟨m,d⟩ h
    obtain ⟨eq,eqc,_,_⟩:=Challenge.equal_addresses.mp (congrArg asQuery h)
    change l=m at eq
    subst m
    have :=congrArg Fin.val eqc
    congr 1;exact Fin.ext this

def salt (m : Message) (seed : Dig) : Fin (2^25) ↪ BoundedQuery where
  toFun := fun i=>bounded (Forest.hmsgQuery (Forest.initialSalt seed ^^^ i.val) m) (by exact (show 0<6 by decide))
  inj' := by
    intro i j h
    have hi := (Forest.trial_salt_lt seed i.val i.isLt).trans_le (by decide : ChainSize≤2^129)
    have hj := (Forest.trial_salt_lt seed j.val j.isLt).trans_le (by decide : ChainSize≤2^129)
    have eq:=(Security.ForestFrame.hmsg_injective hi hj (congrArg asQuery h)).1
    apply Fin.ext
    have :=congrArg (fun x=>Forest.initialSalt seed ^^^ x) eq
    simpa [← Nat.xor_assoc] using this

theorem digest_tag (p : Position) (l : Fin 4) (c : Fin (cap p l)) (child : Dig) :
    tag (asQuery (challenge p (fun _=>child) ⟨l,c⟩))=36 := by
  change (Challenge.challenge p l (counter p l c) (rawChild child)).2.toNat%256=36
  rw [Challenge.value];unfold Challenge.payload Challenge.firstWord;omega

theorem salt_tag (m : Message) (seed : Dig) (i : Fin (2^25)) : tag (asQuery (salt m seed i))=3 := by
  change (Forest.hmsgQuery (Forest.initialSalt seed ^^^ i.val) m).2.toNat%256=3
  simp only [Forest.hmsgQuery,Forest.frame,BitVec.toNat_ofNat]
  omega

theorem seed_tag (sk : SecretKey) (m : Message) : tag (Forest.seedQuery sk m)=2 := by
  simp only [tag,Forest.seedQuery,Forest.frame,BitVec.toNat_ofNat]
  omega

#print axioms challenge
#print axioms salt
#print axioms actual
end ShrincsGolfCandidate.Caps2833.Logical.Coordinates
end

section

namespace ShrincsGolfCandidate.Caps2833.Logical.BlockSite
open ShrincsGolf F5_2871.Completeness
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 850000

abbrev B (p : Position) (l : Fin 4) := (params (route p) l.val).block
abbrev Packet (p : Position) (l : Fin 4) := Fin (B p l)→Dig
abbrev Arrays (p : Position) := (l : Fin 4) → Fin 183 → Packet p l

def pred (p : Position) (t : Fin 4→Nat) (l : Fin 4) :=
 BlockReads.hitBlock (WotsMass.accepts (params (route p) l.val) (t l)) (B p l)

def tape (h : Hash) (p : Position) (v : Fin 4→Dig) : Arrays p :=
  fun l i j=>h (digestQuery l.val (leafId p l) (treeId p l) (BlockReads.cell (B p l) i j).val (v l))

def children (h : Hash) (sk : SecretKey) (p : Position) (child : Dig) : Fin 4→Dig :=
 ![child,rootAt h (start h sk) p 0,rootAt h (start h sk) p 1,rootAt h (start h sk) p 2]

theorem actual (h : Hash) (sk : SecretKey) (p : Position) (child : Dig) (l : Fin 4) :
 CoarseLaw.misses p l (CoarseLaw.row h (start h sk) p child l)=
 BlockDeadline.misses (pred p (ReadLaw.target h sk p) l) (tape h p (children h sk p child) l) := by
   let v:=children h sk p child
   have row : CoarseLaw.row h (start h sk) p child l=signOpening h (start h sk) p l (v l) := by
     fin_cases l <;> rfl
   rw [row]
   cases au:authWith h (start h sk) p l with
   | nil=>
      have hs:=authWith_size h (start h sk) p l
      have hp:=(layerFacts (route p) l).2.2.2.1
      rw [au] at hs;simp only [List.length_nil] at hs;omega
   | cons a xs=>
     let t:=ReadLaw.target h sk p l
     let z:=params (route p) l.val
     let f:=fun i=>h (digestQuery l.val (leafId p l) (treeId p l) i (v l))
     let g:=WotsMass.accepts z t
     have equal : a%z.divisor=t := by simp [z,t,ReadLaw.target,au]
     have eq:=actual_attempt h (start h sk) p l (v l) a xs au
     change (signOpening h (start h sk) p l (v l)).map Opening.counter=firstSome (selected h p l (v l) (a%z.divisor)) (z.block*183) 0 at eq
     rw [equal,show selected h p l (v l) t=(fun i=>if g (f i) then some i else none) from funext (ReadLaw.selected' h p l (v l) t)] at eq
     have b:=BlockReads.grouped g z.block (layerFacts (route p) l).2.2.1 f
     rw [←eq] at b
     change CoarseLaw.misses p l (signOpening h (start h sk) p l (v l))=_
     apply Eq.trans _ b
     cases o:signOpening h (start h sk) p l (v l) <;> rfl

noncomputable def cost (p : Position) (t : Fin 4→Nat) (x : Arrays p) : ℚ :=
 if 183≤∑l : Fin 4,BlockDeadline.misses (pred p t l) (x l) then 1 else 0

theorem observed (h : Hash) (sk : SecretKey) (p : Position) (child : Dig) :
 (if CoarseLaw.late h (start h sk) p child then (1:ℚ) else 0)=
 cost p (ReadLaw.target h sk p) (tape h p (children h sk p child)) := by
    unfold CoarseLaw.late cost
    simp_rw [actual] <;> rfl

#print axioms actual
#print axioms observed
end ShrincsGolfCandidate.Caps2833.Logical.BlockSite
end

section

namespace ShrincsGolfCandidate.Caps2833.Logical.MomentTable
open ShrincsGolf F5_2871.Completeness
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 450000

noncomputable def joined (tagN : Nat) (left right : FinHash) : Hash :=
  extend ∅ (TableAverage.splice (fun q : BoundedQuery=>decide (tag (asQuery q)≠tagN)) left right)

theorem left {n : Nat} (a b : FinHash) (q : Query) (ne : tag q≠n) :
 joined n a b q=extend ∅ a q := by
   by_cases valid:q.1<6 <;> simp [joined,extend,TableAverage.splice,valid,asQuery,bounded,ne]

theorem right {n : Nat} (a b : FinHash) (q : BoundedQuery) (eq : tag (asQuery q)=n) :
 joined n a b (asQuery q)=b q := by
   rcases q with ⟨⟨k,small⟩,data⟩
   change (if hk:k<6 then TableAverage.splice (fun z : BoundedQuery=>decide (tag (asQuery z)≠n)) a b ⟨⟨k,hk⟩,data⟩ else 0)=_
   rw [dif_pos small]
   simp [TableAverage.splice,eq]

end ShrincsGolfCandidate.Caps2833.Logical.MomentTable
end

section

namespace ShrincsGolfCandidate.Caps2833.Logical.DomainAverage
open ShrincsGolf F5_2871.Completeness ScanMoment MomentTable
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 450000

private theorem splitAt {A V : Type} [Fintype A] [Fintype V] [Nonempty V]
    (fi : Fintype (A→V)) (p : A→Bool) (f : (A→V)→ℚ) :
 @avg _ fi f=@avg _ fi (fun a=>@avg _ fi (fun b=>f (TableAverage.splice p a b))) := by
  have stock:=TableAverage.split p f
  refine (TableAverage.avg_instance fi _ f).trans (stock.trans ?_)
  refine (TableAverage.avg_instance _ fi _).trans ?_
  apply congrArg (@avg _ fi)
  exact funext (fun a=>TableAverage.avg_instance _ fi _)

theorem chain (price middle : Hash→ℚ) (C : ℚ)
   (w : ∀a:FinHash,avg (fun b:FinHash=>price (joined 36 a b))≤middle (extend ∅ a))
   (m : ∀a:FinHash,avg (fun b:FinHash=>middle (joined 3 a b))≤C) :
   avg (fun h:FinHash=>price (extend ∅ h))≤C := by
  rw [splitAt _ (fun q : BoundedQuery=>decide (tag (asQuery q)≠36)) (fun h : FinHash=>price (extend ∅ h))]
  calc
   _ ≤ avg (fun a : FinHash=>middle (extend ∅ a)) := avg_le _ _ w
   _ ≤ _ := by
     rw [splitAt _ (fun q : BoundedQuery=>decide (tag (asQuery q)≠3)) (fun h : FinHash=>middle (extend ∅ h))]
     exact (avg_le _ _ m).trans_eq (avg_const C)

#print axioms chain
end ShrincsGolfCandidate.Caps2833.Logical.DomainAverage
end

section

namespace ShrincsGolfCandidate.Caps2833.Logical.SaltMoment
open ShrincsGolf F5Caps2833 F5_2871.Completeness MomentArithmetic ScanMoment
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000

noncomputable def pay (raw : Dig) : Option ℚ :=
 (Forest.decode raw).map (fun d=>MomentPrice.conditional d.route)

theorem indicator (r : Bool) :
 avg (fun x : Dig=>if GateMass.routeClass x=some r then (1:ℚ) else 0)=
    (if r then 143948 else 73377)/2^34 := by
   have cnt := GateMass.raw_count r
   have card : (Finset.univ.filter (fun x:Dig=>GateMass.routeClass x=some r)).card=Fintype.card (GateMass.Accepted r) :=
     (Fintype.card_subtype _).symm
   unfold avg
   simp only [Finset.sum_boole,card,cnt]
   cases r <;> norm_num [Dig,GateMass.gate,GateMass.span]

private theorem mean_add {A : Type} [Fintype A] (f g : A→ℚ) :
 avg (fun a=>f a+g a)=avg f+avg g := by unfold avg;rw [Finset.sum_add_distrib,add_div]

theorem mix (a b c : ℚ) :
 avg (fun x : Dig=>((GateMass.routeClass x).map (fun r=>if r then b else a)).getD c)=
  73377/2^34*a+143948/2^34*b+(1-(73377/2^34+143948/2^34))*c := by
   let f:=fun x : Dig=>if GateMass.routeClass x=some false then (1:ℚ) else 0
   let g:=fun x : Dig=>if GateMass.routeClass x=some true then (1:ℚ) else 0
   have e (x : Dig) : ((GateMass.routeClass x).map (fun r=>if r then b else a)).getD c =
     (a-c)*f x + (b-c)*g x+c := by
       cases h:GateMass.routeClass x with
       | none=>simp [h,f,g]
       | some r=>cases r <;> simp [h,f,g]
   simp_rw [e];rw [mean_add,mean_add,avg_const,avg_mul,avg_mul]
   change (a-c)*avg (fun _=>_)+(b-c)*avg (fun _=>_)+c=_
   rw [indicator false,indicator true];norm_num;ring

theorem finite (n : Nat) :
 avg (fun f : Fin n→Dig=> scan R pay R f)≤MomentPrice.total := by
   apply scan_bound R (by decide +kernel) pay R MomentPrice.total (by decide +kernel) _ n
   have point (x : Dig) : (pay x).getD MomentPrice.total=
       ((GateMass.routeClass x).map (fun r=>if r then MomentPrice.conditional true else MomentPrice.conditional false)).getD MomentPrice.total := by
     rw [←GateMass.actual_class];cases h:Forest.decode x with
     | none=>simp [pay,h]
     | some d=>cases r:d.route <;> simp [pay,h,r]
   simp_rw [point];rw [mix];decide +kernel

theorem id_bind {A B : Type} (x : Id A) (f : A → Id B) : (x >>= f)=f x := rfl
theorem id_pure {A : Type} (x : A) : (pure x : Id A)=x := rfl

theorem seek (h : Hash) (msg : Message) (seed start n : Nat) :
  scan R pay R (fun j : Fin n=>h (Forest.hmsgQuery (seed ^^^ (start+j.val)) msg)) =
   match Forest.seekSalt (m:=Id) h msg seed start n with
   | none=>R^n*R
   | some (_,j,d)=>R^(j-start)*MomentPrice.conditional d.route := by
  induction n generalizing start with
  | zero=>simp [scan,Forest.seekSalt,id_pure]
  | succ n ih=>
    simp only [scan,Fin.val_zero,Nat.add_zero,Forest.seekSalt,id_bind,id_pure]
    cases hit : Forest.decode (h (Forest.hmsgQuery (seed^^^start) msg)) with
    | some d=>simp [pay,hit]
    | none=>
      simp only [pay,hit,Option.map_none,Option.getD_none]
      have prev:=ih (start+1)
      have tail : (fun i : Fin n=>h (Forest.hmsgQuery (seed^^^(start+i.succ.val)) msg))=
             (fun i : Fin n=>h (Forest.hmsgQuery (seed^^^(start+1+i.val)) msg)) := by
          funext i;rw [show start+i.succ.val=start+1+i.val by simp only [Fin.val_succ];omega]
      rw [tail]
      rw [prev]
      cases y : Forest.seekSalt (m:=Id) h msg seed (start+1) n with
      | none=>simp [pow_succ];ring
      | some tup=>
        rcases tup with ⟨salt,j,d⟩
        obtain ⟨_,i,lo,_,_,jt⟩:=Forest.seek_hit h msg seed (start+1) n salt j d y
        change R*(R^(j-(start+1))*MomentPrice.conditional d.route)=R^(j-start)*MomentPrice.conditional d.route
        rw [show j-start=j-(start+1)+1 by omega,pow_succ];ring

#print axioms finite
#print axioms seek
end ShrincsGolfCandidate.Caps2833.Logical.SaltMoment
end

section

namespace ShrincsGolfCandidate.Caps2833.Logical.MomentTable
open ShrincsGolf F5Caps2833 F5_2871.Completeness MomentArithmetic ScanMoment
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000

noncomputable def middle (h : Hash) (sk : SecretKey) (m : Message) : ℚ :=
 match Forest.sign h sk m with
 | none=>R^(2^25)*R
 | some f=>R^f.trials * MomentPrice.conditional (route f.decode.position)

/-- Masking H_MSG independently cannot change the prior seed, and the remaining
inner cost pays only the accepted route and the number of salt trials. -/
theorem salts (a : FinHash) (sk : SecretKey) (m : Message) :
 avg (fun b : FinHash=>middle (joined 3 a b) sk m)≤MomentPrice.total := by
   let seed:=extend ∅ a (Forest.seedQuery sk m)
   let pay:=fun (g : Fin (2^25)→Dig)=>scan R SaltMoment.pay R g
   have one (b : FinHash) : middle (joined 3 a b) sk m=pay (fun i=>b (Coordinates.salt m seed i)) := by
     let h:=joined 3 a b
     have e: h (Forest.seedQuery sk m)=seed := left a b _ (by rw [Coordinates.seed_tag];decide)
     have q (i : Fin (2^25)) : h (Forest.hmsgQuery (Forest.initialSalt seed^^^i.val) m)=b (Coordinates.salt m seed i):=
       right a b (Coordinates.salt m seed i) (Coordinates.salt_tag m seed i)
     let samples := fun i : Fin (2^25)=>h (Forest.hmsgQuery (Forest.initialSalt seed ^^^ (0+i.val)) m)
     have tape : samples=(fun i=>b (Coordinates.salt m seed i)) := by
       funext i
       exact (congrArg (fun k : Nat=>h (Forest.hmsgQuery (Forest.initialSalt seed ^^^ k) m)) (Nat.zero_add i.val)).trans (q i)
     have scanEq := (congrArg (fun g : Fin (2^25)→Dig=>scan R SaltMoment.pay R g) tape).symm.trans
       (SaltMoment.seek h m (Forest.initialSalt seed) 0 (2^25))
     change middle h sk m=scan R SaltMoment.pay R _
     rw [scanEq];cases hs : Forest.sign h sk m with
     | some f=>
       have got:=Forest.sign_seek _ _ _ _ hs
       rw [e] at got
       simp only [got,middle,hs,Nat.sub_zero]
       rw [show route f.decode.position=f.decode.route from (Forest.sign_route _ _ _ _ hs).symm]
     | none=>
       have missed : Forest.seekSalt (m:=Id) h m (Forest.initialSalt seed) 0 (2^25)=none := by
         unfold Forest.sign Forest.signWith at hs
         simp only [SaltMoment.id_bind,SaltMoment.id_pure,e] at hs
         cases ha:Forest.seekSalt (m:=Id) h m (Forest.initialSalt seed) 0 (2^25) with
         | none=>rfl
         | some u=>rw [ha] at hs;rcases u with ⟨salt,n,d⟩;contradiction
       simp only [middle,hs,missed]
   simp_rw [one]
   rw [Instances.sample _ _ (Coordinates.salt m seed) pay]
   exact SaltMoment.finite _

#print axioms salts
end ShrincsGolfCandidate.Caps2833.Logical.MomentTable
end

section

namespace ShrincsGolfCandidate.Caps2833.Logical
open ShrincsGolf
set_option autoImplicit false
set_option maxHeartbeats 450000

private theorem some_not_none {A : Type} (x : A) : (some x : Option A)≠none := by intro e;cases e

theorem sign_missed (h : Hash) (sk : SecretKey) (m : Message) (miss : Forest.sign h sk m=none) :
  Forest.seekSalt (m:=Id) h m (Forest.initialSalt (h (Forest.seedQuery sk m))) 0 (2^25)=none := by
  cases found : Forest.seekSalt (m:=Id) h m (Forest.initialSalt (h (Forest.seedQuery sk m))) 0 (2^25) with
  | none=>rfl
  | some triple=>
    obtain ⟨salt,k,d⟩:=triple
    unfold Forest.sign Forest.signWith at miss
    simp only [SaltMoment.id_bind,SaltMoment.id_pure,found] at miss
    let material:=Forest.authMaterial h sk d
    exact False.elim (some_not_none (⟨d,salt,material.1,material.2,k⟩ : Forest.Signed) miss)

#print axioms sign_missed
end ShrincsGolfCandidate.Caps2833.Logical
end

section

namespace ShrincsGolfCandidate.Caps2833.Logical.SaltFailure
open ShrincsGolf F5_2871.Completeness OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option exponentiation.threshold 1024

def fail (x : Dig) : Prop := Forest.decode x=none

theorem none_iff (h : Hash) (m : Message) (seed start n : Nat) :
 Forest.seekSalt (m:=Id) h m seed start n=none ↔ ∀i : Fin n, fail (h (Forest.hmsgQuery (seed^^^(start+i.val)) m)) := by
   induction n generalizing start with
   | zero=>simp [Forest.seekSalt,SaltMoment.id_pure]
   | succ n ih=>
     simp only [Forest.seekSalt,SaltMoment.id_bind,SaltMoment.id_pure,Fin.forall_fin_succ,Fin.val_zero,Nat.add_zero,Fin.val_succ,fail]
     cases found : Forest.decode (h (Forest.hmsgQuery (seed^^^start) m)) with
     | some d=>simp
     | none=>
       simp only [true_and]
       rw [ih]
       apply forall_congr';intro i
       rw [show (start+1)+i.val=start+(i.val+1) by omega]
       rfl

theorem one_raw :
   Pr[fail | ($ᵗ Dig : ProbComp Dig)]=ENNReal.ofReal (1-217325/(2:ℝ)^34) := by
   classical
   have e (x : Dig) : (if fail x then (1:ℚ) else 0) = ((GateMass.routeClass x).map (fun _=>0)).getD 1 := by
      rw [←GateMass.actual_class];cases hd:Forest.decode x <;> simp [fail,hd]
   have mix:=SaltMoment.mix 0 0 1
   have hm : ScanMoment.avg (fun x : Dig=>if fail x then (1:ℚ) else 0)=1-217325/(2:ℚ)^34 := by
      simp_rw [e];convert mix using 1 <;> norm_num
   rw [probEvent_uniformSample]
   have sum : (∑x : Dig,if fail x then (1:ℚ) else 0)=((Finset.univ.filter fail).card:ℚ) := by simp only [Finset.sum_boole]
   unfold ScanMoment.avg at hm
   rw [sum] at hm
   have hp : (0:ℝ)<Fintype.card Dig:=by exact_mod_cast Fintype.card_pos
   have he : (((Finset.univ.filter fail).card:ℝ)/(Fintype.card Dig:ℝ))=1-217325/(2:ℝ)^34 := by
     have cast:=congrArg (fun x : ℚ=>(x:ℝ)) hm
     simpa only [Rat.cast_sub,Rat.cast_one,Rat.cast_div,Rat.cast_pow,Rat.cast_natCast,Rat.cast_ofNat] using cast
   rw [←he,ENNReal.ofReal_div_of_pos hp];simp only [ENNReal.ofReal_natCast]

theorem capped (n : Nat) :
 Pr[fun f : Fin n→Dig=>∀i,fail (f i) | ($ᵗ (Fin n→Dig) : ProbComp _)] =
 Pr[fail | ($ᵗ Dig : ProbComp _)]^n := by
   classical
   let eq : {f : Fin n→Dig // ∀i,fail (f i)} ≃ (Fin n→{x : Dig // fail x}) :=
     ⟨fun f i=>⟨f.val i,f.property i⟩,fun g=>⟨fun i=>(g i).val,fun i=>(g i).property⟩,fun _=>rfl,fun _=>rfl⟩
   simp only [probEvent_uniformSample,←Fintype.card_subtype]
   rw [Fintype.card_congr eq,Fintype.card_pi_const,Fintype.card_pi_const,cast_div_pow]

theorem per_message (sk : SecretKey) (m : Message) :
 Pr[fun t=>Forest.sign (extend ∅ t) sk m=none | drawTable]≤1/(2:ENNReal)^(512:Nat) := by
  let pred:=fun q : Query=>tag q≠3
  apply event_merge pred
  intro a
  let seed:=extend ∅ a (Forest.seedQuery sk m)
  let c:=Coordinates.salt m seed
  have kin:=c.injective
  have law : 𝒮[(fun f : FinHash=>f ∘ c) <$> drawTable]=𝒮[$ᵗ (Fin (2^25)→Dig)] := by
     rw [map_eq_bind_pure_comp]
     exact @evalSPMF_uniformSample_map_comp_injective (Fin (2^25)) BoundedQuery Dig _ _ _ _ _ _ tableSampler _ kin
  refine (probEvent_mono (q:=fun b : FinHash=>∀i,fail (b (c i))) ?_).trans ?_
  · intro b _ hh
    let h:=extend ∅ (F5_2871.Completeness.merge pred a b)
    have hs : h (Forest.seedQuery sk m)=seed := by
      change extend ∅ (F5_2871.Completeness.merge pred a b) _=_
      rw [answer_merge]
      have key:pred (Forest.seedQuery sk m):=by simp [pred,Coordinates.seed_tag]
      simp [key,seed]
    have hn : Forest.seekSalt (m:=Id) h m (Forest.initialSalt seed) 0 (2^25)=none := by
      simpa only [hs] using sign_missed h sk m hh
    intro i
    have eq: h (asQuery (c i))=b (c i) := by
      change extend ∅ (F5_2871.Completeness.merge pred a b) _=_
      rw [answer_merge]
      have neg : ¬pred (asQuery (c i)) := fun neq=>neq (Coordinates.salt_tag m seed i)
      simp only [decide_eq_true_eq,if_neg neg]
      simp [extend,asQuery,bounded]
    rw [←eq]
    have base := (none_iff h m (Forest.initialSalt seed) 0 (2^25)).mp hn i
    have ieq := congrArg (fun k : Nat=>h (Forest.hmsgQuery (Forest.initialSalt seed ^^^ k) m)) (Nat.zero_add i.val)
    exact (congrArg fail ieq).mp base
  · have eq : Pr[fun b : FinHash=>∀i,fail (b (c i)) | drawTable] =
        Pr[fun f : Fin (2^25)→Dig=>∀i,fail (f i) | ($ᵗ (Fin (2^25)→Dig) : ProbComp _)] := by
      change Pr[(fun f : Fin (2^25)→Dig=>∀i,fail (f i)) ∘ (fun b : FinHash=>b ∘ c) | drawTable]=_
      rw [←probEvent_map,event_eq_of_law law]
    rw [eq,capped,one_raw,←ENNReal.ofReal_pow (by norm_num)]
    exact (ENNReal.ofReal_le_ofReal FailurePrice.hash_tail).trans_eq (by
      rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_pow (by norm_num)]
      norm_num)

#print axioms per_message
end ShrincsGolfCandidate.Caps2833.Logical.SaltFailure
end

section

namespace ShrincsGolfCandidate.Caps2833.Logical.WotsProduct
open ShrincsGolf F5Caps2833 F5_2871.Completeness MomentArithmetic ScanMoment
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem independent {I : Type} [Fintype I] {A : I→Type} [∀i,Fintype (A i)]
    (v : (i:I)→A i→ℚ) :
 avg (fun p : (i:I)→A i=>∏ i,v i (p i))=∏i,avg (v i) := by
   simp only [avg,Fintype.card_pi,Nat.cast_prod,←Finset.prod_div_distrib,←Fintype.prod_sum]

theorem sigma_product {I V : Type} [Fintype I] [Fintype V] (A : I→Type) [∀i,Fintype (A i)]
    (v : (i:I)→(A i→V)→ℚ) :
 avg (fun f : (Σi,A i)→V=>∏ i,v i (fun j=>f ⟨i,j⟩))=∏i,avg (v i) := by
   let e : ((Σ i,A i)→V) ≃ ((i:I)→A i→V) :=
     ⟨fun g i a=>g ⟨i,a⟩,fun g j=>g j.1 j.2,fun _=>rfl,fun _=>rfl⟩
   rw [←independent v]
   exact Instances.equiv _ _ e (fun x : (i:I)→A i→V =>∏i,v i (x i))

theorem sigma_any {I V : Type} [Fintype I] [Fintype V] (A : I→Type) [∀i,Fintype (A i)]
    (ft : Fintype ((Σi,A i)→V)) (fs : ∀ i,Fintype (A i→V))
    (v : (i:I)→(A i→V)→ℚ) :
 @avg _ ft (fun g=>∏i,v i (fun j=>g ⟨i,j⟩))=∏i,@avg _ (fs i) (v i) := by
  exact (TableAverage.avg_instance ft _ _).trans ((sigma_product A v).trans
     (Finset.prod_congr rfl (fun i _=>TableAverage.avg_instance _ (fs i) (v i))))

theorem step_rate (r : Bool) (l : Fin 4) (t : Nat) (inside : t<(params r l.val).divisor) :
 unit*(params r l.val).words ≤ Geometric.rate (WotsMass.accepts (params r l.val) t) := by
   have b:=WotsMass.cardinal_lower r l t inside
   have tr : (65536:ℚ)*(params r l.val).words*(2^128/36079:Nat) ≤ ((WotsMass.hits r l t).card:ℚ) := by exact_mod_cast b
   change unit*(params r l.val).words ≤ ((WotsMass.hits r l t).card:ℚ)/(Fintype.card Dig)
   rw [show Fintype.card Dig=2^256 by simp [Dig]]
   unfold unit
   linarith only [tr]

theorem scalar (r : Bool) (l : Fin 4) :
 0<unit*(params r l.val).words ∧ 0<1-R*(1-unit*(params r l.val).words) := by
  cases r <;> fin_cases l <;> decide +kernel

noncomputable def factor (r : Bool) (l : Fin 4) (t n : Nat) (z : Fin n→Dig) : ℚ :=
 R^ReadLaw.reads (WotsMass.accepts (params r l.val) t) z

theorem layer (r : Bool) (l : Fin 4) (t n : Nat) (inside : t<(params r l.val).divisor) :
 avg (factor r l t n)≤geom (unit*(params r l.val).words) := by
   change avg (fun z=>R^ReadLaw.reads _ z)≤_
   simp_rw [ReadLaw.powered]
   exact Geometric.bounded_reads _ _ _ (by decide +kernel) (scalar r l).1 (step_rate r l t inside) (scalar r l).2 n

theorem factor_nonneg (r : Bool) (l : Fin 4) (t n : Nat) (z : Fin n→Dig) : 0≤factor r l t n z :=
 pow_nonneg (by decide +kernel) _

/-- Four independent queried coordinate sets of a single total random function,
at the actual position and the actual children selected by the outside tree. -/
theorem four (p : Position) (v : Fin 4→Dig) (t : Fin 4→Nat)
    (inside : ∀l,t l<(params (route p) l.val).divisor) :
 avg (fun h : FinHash=>∏ l : Fin 4,factor (route p) l (t l) (Coordinates.cap p l)
       (fun j=>h (Coordinates.challenge p v ⟨l,j⟩)))≤
   ∏ l : Fin 4,geom (unit*(params (route p) l.val).words) := by
   let c:=Coordinates.challenge p v
   let val:=fun (l : Fin 4)=>factor (route p) l (t l) (Coordinates.cap p l)
   let joint:=fun g : (Σl,Fin (Coordinates.cap p l))→Dig=>∏ l, val l (fun j=>g ⟨l,j⟩)
   change avg (fun h : FinHash=>joint (fun i=>h (c i)))≤_
   have eq : avg (fun h : FinHash=>joint (fun i=>h (c i)))=avg joint := Instances.sample _ _ c joint
   rw [eq]
   have sh : avg joint=∏l,avg (val l) := sigma_any (fun l : Fin 4=>Fin (Coordinates.cap p l)) _ (fun _=>inferInstance) val
   rw [sh]
   apply Finset.prod_le_prod
   · intro i _;unfold avg;exact div_nonneg (Finset.sum_nonneg fun j _=>factor_nonneg _ _ _ _ _) (Nat.cast_nonneg _)
   · exact fun i _=>layer _ i (t i) _ (inside i)

#print axioms layer
#print axioms four
end ShrincsGolfCandidate.Caps2833.Logical.WotsProduct
end

section

namespace ShrincsGolfCandidate.Caps2833.Logical.BlockRate
open ShrincsGolf F5Caps2833 MomentArithmetic Geometric
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000

theorem miss_rate {A : Type} [Fintype A] [Nonempty A] (g : A→Bool) :
    1-rate g=(Fintype.card {a : A // g a=false}:ℚ)/(Fintype.card A:ℚ) := by
   have h:=Finset.card_filter_add_card_filter_not (s:=(Finset.univ:Finset A)) (fun a=>g a=true)
   simp only [Finset.card_univ,Bool.not_eq_true] at h
   rw [Fintype.card_subtype]
   have n:(Fintype.card A:ℚ)≠0:=by exact_mod_cast Fintype.card_ne_zero
   unfold rate
   apply (eq_div_iff n).mpr
   rw [sub_mul,one_mul,div_mul_cancel₀ _ n]
   exact sub_eq_of_eq_add (by exact_mod_cast h.symm.trans (Nat.add_comm ..))

private theorem miss_nonneg {A : Type} [Fintype A] [Nonempty A] (g : A→Bool) : 0≤1-rate g := by
  rw [miss_rate]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem all_miss {A : Type} [Fintype A] [Nonempty A] (g : A→Bool) (B : Nat) :
 1-rate (BlockReads.hitBlock g B) = (1-rate g)^B := by
   rw [miss_rate,miss_rate]
   have e:{v : Fin B→A // BlockReads.hitBlock g B v=false} ≃ (Fin B→{a : A // g a=false}) :=
     ⟨fun f i=>⟨f.val i,(BlockReads.missBlock g B f.val).mp f.property i⟩,
      fun f=>⟨fun i=>(f i).val,(BlockReads.missBlock g B _).mpr (fun i=>(f i).property)⟩,fun _=>rfl,fun _=>rfl⟩
   rw [Fintype.card_congr e,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_pow,div_pow]

theorem calibrated (r : Bool) (l : Fin 4) :
 (6931471808:ℚ)/10000000000≤(params r l.val).block*(unit*(params r l.val).words) := by
 cases r <;> fin_cases l <;> decide +kernel

theorem half (r : Bool) (l : Fin 4) (t : Nat) (inside : t<(params r l.val).divisor) :
  1/2≤rate (BlockReads.hitBlock (WotsMass.accepts (params r l.val) t) (params r l.val).block) := by
  let g:=WotsMass.accepts (params r l.val) t
  let B:=(params r l.val).block
  have p := WotsProduct.step_rate r l t inside
  have scaled : (6931471808:ℚ)/10000000000≤(B:ℚ)*rate g :=
    (calibrated r l).trans (mul_le_mul_of_nonneg_left p (Nat.cast_nonneg _))
  have lr : Real.log 2≤(B:ℝ)*(rate g:ℝ) := calc
    _ ≤ 0.6931471808:=Real.log_two_lt_d9.le
    _ = ((6931471808/10000000000:ℚ):ℝ):=by norm_num
    _ ≤ _ := by exact_mod_cast scaled
  have no := miss_nonneg g
  have h : ((1-(rate g:ℝ))^B)≤1/2 := calc
   _ ≤ Real.exp (-(rate g:ℝ))^B := by
      apply pow_le_pow_left₀ (by exact_mod_cast no) _ _;linarith [Real.add_one_le_exp (-(rate g:ℝ))]
   _ = Real.exp ((B:ℝ)*(-(rate g:ℝ))) := (Real.exp_nat_mul _ _).symm
   _ ≤ Real.exp (-Real.log 2) := by apply Real.exp_le_exp.mpr;linarith
   _ = _ := by rw [Real.exp_neg,Real.exp_log (by norm_num),one_div]
  have hq : (1-rate g)^B≤1/2 := by
    apply (Rat.cast_le (K:=ℝ)).mp
    simpa only [Rat.cast_pow,Rat.cast_sub,Rat.cast_one,Rat.cast_div,Rat.cast_ofNat] using h
  rw [←all_miss] at hq
  change _≤rate (BlockReads.hitBlock g B);linarith

#print axioms half
end ShrincsGolfCandidate.Caps2833.Logical.BlockRate
end

section

namespace ShrincsGolfCandidate.Caps2833.Logical.SiteDistribution
open F5_2871.Completeness ShrincsGolf BlockSite ScanMoment
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 850000

abbrev Cells (p : Position) := Σ l : Fin 4,Fin 183×Fin (B p l)
abbrev Tapes (p : Position) := (Fin 183→Packet p 0)×(Fin 183→Packet p 1)×(Fin 183→Packet p 2)×(Fin 183→Packet p 3)

def unstack (p : Position) : Tapes p→Arrays p := fun x i=>match i with
 | ⟨0,_⟩=>x.1 | ⟨1,_⟩=>x.2.1 | ⟨2,_⟩=>x.2.2.1 | ⟨3,_⟩=>x.2.2.2 | ⟨n+4,h⟩=>False.elim (by omega)

def arrayEquiv (p : Position) : Tapes p ≃ Arrays p :=
 ⟨unstack p,fun f=>(f 0,f 1,f 2,f 3),fun _=>rfl,fun _=>funext (fun l=>by fin_cases l <;> rfl)⟩

def groupEquiv (p : Position) : (Cells p→Dig) ≃ Arrays p :=
 ⟨fun f l i j=>f ⟨l,i,j⟩,fun f a=>f a.1 a.2.1 a.2.2,fun _=>rfl,fun _=>rfl⟩

theorem packed_injective (b : Nat) (live : 0<b) {i i' : Fin 183} {j j' : Fin b}
   (eq : BlockReads.cell b i j=BlockReads.cell b i' j') : i=i' ∧ j=j' := by
   have e:=congrArg Fin.val eq
   change i.val*b+j.val=i'.val*b+j'.val at e
   have hi := congrArg (· /b) e
   have hj := congrArg (· %b) e
   have div (i : Fin 183) (j : Fin b) : (i.val*b+j.val)/b=i.val := by
     rw [Nat.add_comm,Nat.add_mul_div_right _ _ live,Nat.div_eq_of_lt j.isLt,Nat.zero_add]
   have rem (i : Fin 183) (j : Fin b) : (i.val*b+j.val)%b=j.val := by
     rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt j.isLt]
   exact ⟨Fin.ext (by simpa only [div] using hi),Fin.ext (by simpa only [rem] using hj)⟩

def packetIndex (width : Nat) (live : 0<width) : (Fin 183×Fin width) ↪ Fin (width*183) where
  toFun := fun x=>BlockReads.cell width x.1 x.2
  inj' := fun _ _ e=>Prod.ext (packed_injective width live e).1 (packed_injective width live e).2

def stack {L : Type} (width : L→Nat) (live : ∀l,0<width l) :
 (Σ l : L,Fin 183×Fin (width l)) ↪ (Σ l : L,Fin (width l*183)) :=
 Function.Embedding.sigmaMap (Function.Embedding.refl L) (fun l=>packetIndex (width l) (live l))

def index (p : Position) (v : Fin 4→Dig) : Cells p ↪ BoundedQuery :=
 (stack (B p) (fun l=>(layerFacts (route p) l).2.2.1)).trans (Coordinates.challenge p v)

theorem bound (p : Position) (v : Fin 4→Dig) (t : Fin 4→Nat) (inside : ∀l,t l<(params (route p) l.val).divisor) :
 avg (fun h : FinHash=>cost p t (fun l i j=>h (index p v ⟨l,i,j⟩)))≤1072632/(2:ℚ)^186 := by
   let c:=index p v
   let obs:=fun g : Cells p→Dig=>cost p t (groupEquiv p g)
   have apply' (l : Fin 4) : 1/2≤Geometric.rate (pred p t l) := BlockRate.half _ _ _ (inside l)
   have fin:=FourDeadline.deadline (pred p t 0) (pred p t 1) (pred p t 2) (pred p t 3)
       (apply' 0) (apply' 1) (apply' 2) (apply' 3)
   have eq (z : Tapes p) : cost p t (arrayEquiv p z)=
      (if 183≤BlockDeadline.misses (pred p t 0) z.1+BlockDeadline.misses (pred p t 1) z.2.1+
          BlockDeadline.misses (pred p t 2) z.2.2.1+BlockDeadline.misses (pred p t 3) z.2.2.2 then 1 else 0) := by
      simp only [cost,Fin.sum_univ_four] <;> rfl
   have ca : avg (fun h : FinHash=>obs (fun a=>h (c a)))=avg obs := Instances.sample _ _ c obs
   have gr : avg obs=avg (cost p t) := Instances.equiv _ _ (groupEquiv p) (cost p t)
   have ar : avg (fun z : Tapes p=>cost p t (arrayEquiv p z))=avg (cost p t) := Instances.equiv _ _ (arrayEquiv p) (cost p t)
   change avg (fun h : FinHash=>obs (fun a=>h (c a)))≤_
   have reorder : avg (cost p t)=avg (fun z : Tapes p=>cost p t (arrayEquiv p z)) := ar.symm
   rw [ca,show avg obs=avg (cost p t) from gr,reorder]
   simpa only [eq] using fin

#print axioms index
#print axioms bound
end ShrincsGolfCandidate.Caps2833.Logical.SiteDistribution
end

section

namespace ShrincsGolfCandidate.Caps2833.Logical.SiteFailure
open ShrincsGolf F5_2871.Completeness OracleComp OracleSpec OracleComp.EvalDist BlockSite ScanMoment
open scoped ENNReal BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem merge_eq (n : Nat) (a b : FinHash) :
 extend ∅ (F5_2871.Completeness.merge (fun q=>tag q≠n) a b)=MomentTable.joined n a b := by
   apply congrArg (extend ∅)
   funext q;by_cases eq:tag (asQuery q)=n <;> simp [F5_2871.Completeness.merge,MomentTable.joined,TableAverage.splice,eq]

theorem projected (sk : SecretKey) (p : Position) (root : Hash→SecretKey→Position→Dig)
   (congrRoot : ∀ a b : Hash,(∀q,tag q≠36→a q=b q) → root a sk p=root b sk p) :
 Pr[fun t=>let h:=extend ∅ t;CoarseLaw.late h (start h sk) p (root h sk p) | drawTable]≤1072632/(2:ENNReal)^(186:Nat) := by
   apply event_merge (fun q=>tag q≠36);intro a
   let h:=extend ∅ a
   let t:=ReadLaw.target h sk p
   let v:=children h sk p (root h sk p)
   let g:=fun b : FinHash=>cost p t (fun l i j=>b (SiteDistribution.index p v ⟨l,i,j⟩))
   have fixed (b : FinHash) : offAgree (MomentTable.joined 36 a b) h:=fun q _ ne=>MomentTable.left a b q ne
   have observed (b : FinHash) : (if CoarseLaw.late (MomentTable.joined 36 a b) (start (MomentTable.joined 36 a b) sk) p (root (MomentTable.joined 36 a b) sk p) then (1:ℚ) else 0)=g b := by
       rw [BlockSite.observed]
       have targets : ReadLaw.target (MomentTable.joined 36 a b) sk p=t := funext (fun l=>by simp only [t,ReadLaw.target,auth_agrees _ _ (fixed b)])
       have ch : children (MomentTable.joined 36 a b) sk p (root (MomentTable.joined 36 a b) sk p)=v := by
           simp only [v,children,congrRoot _ _ (fun q ne=>MomentTable.left a b q ne),root_agrees _ _ (fixed b)] <;> rfl
       rw [targets,ch]
       apply congrArg (cost p t);funext l i j
       let u:=BlockReads.cell (B p l) i j
       change MomentTable.joined 36 a b (digestQuery _ _ _ (Coordinates.counter p l u).val _)=_
       rw [Coordinates.actual];apply MomentTable.right a b (Coordinates.challenge p v ⟨l,u⟩)
       exact Coordinates.digest_tag p l u (v l)
   let val:=fun b=>let z:=MomentTable.joined 36 a b;CoarseLaw.late z (start z sk) p (root z sk p)
   have inside (l : Fin 4) : t l<(params (route p) l.val).divisor:=Nat.mod_lt _ (layerFacts _ _).1
   have pb : avg g≤1072632/(2:ℚ)^186 :=SiteDistribution.bound p v t inside
   have nonneg (b : FinHash) : 0≤g b:=by rw [←observed];split <;> norm_num
   have indicator (P : Prop) [Decidable P] : (if P then (1:ENNReal) else 0)=
       (fun x : ℚ=>ENNReal.ofReal (x:ℝ)) (if P then 1 else 0) := by
       by_cases good:P <;> simp [good]
   have oe (b : FinHash) : (if val b then (1:ENNReal) else 0)=ENNReal.ofReal (g b:ℝ) :=
       (indicator (val b)).trans (congrArg (fun x : ℚ=>ENNReal.ofReal (x:ℝ)) (observed b))
   simp only [merge_eq]
   change Pr[val | drawTable]≤_
   rw [←expectedValue_ite_one,show (fun b=>if val b then (1:ENNReal) else 0)=(fun b=>ENNReal.ofReal (g b:ℝ)) from funext oe,MeanToLaw.table g nonneg]
   have realBound : (avg g:ℝ)≤1072632/(2:ℝ)^186 := by
     simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using ((Rat.cast_le (K:=ℝ)).mpr pb)
   exact (ENNReal.ofReal_le_ofReal realBound).trans_eq (by
      rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_pow (by norm_num)]
      norm_num)

#print axioms projected
end ShrincsGolfCandidate.Caps2833.Logical.SiteFailure
end

section

namespace ShrincsGolfCandidate.Caps2833.Logical
set_option autoImplicit false
set_option maxHeartbeats 500000

theorem all_messages_failure : OracleLaw.FailureLaw := by
   apply FailureAssembly.assembly Forest.rootAt Forest.sign_root SaltFailure.per_message
   intro sk p
   exact SiteFailure.projected sk p Forest.rootAt (fun a b eq=>Forest.Domain.root_congr eq sk p)

#print axioms all_messages_failure
end ShrincsGolfCandidate.Caps2833.Logical
end

section

namespace ShrincsGolfCandidate.Caps2833.Logical.MomentTable
open ShrincsGolf F5Caps2833 F5_2871.Completeness MomentArithmetic ScanMoment
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem product_def (r : Bool) :
 MomentPrice.detCap r*(∏ l : Fin 4,geom (unit*(params r l.val).words))=MomentPrice.conditional r := by
   cases r <;> decide +kernel

/-- All four WOTS searches are sampled after fixing every non-WOTS hash input.
Only physically distinct digest frames are integrated at the selected position. -/
theorem wots (a : FinHash) (sk : SecretKey) (m : Message)
   (fixedForest : ∀ b : FinHash,Forest.sign (joined 36 a b) sk m=Forest.sign (extend ∅ a) sk m) :
 avg (fun b : FinHash=>WorkPrice.price (joined 36 a b) sk m)≤(match Forest.sign (extend ∅ a) sk m with
    | none=>R^(2^25)*R
    | some f=>R^f.trials*MomentPrice.conditional (route f.decode.position)) := by
   let h:=extend ∅ a
   cases z : Forest.sign h sk m with
   | none=>
     have all (b : FinHash) : Forest.sign (joined 36 a b) sk m=none := (fixedForest b).trans z
     simp only [WorkPrice.price,all,z,avg_const,le_refl]
   | some f=>
     let p:=f.decode.position
     let r:=route p
     let v:=WorkPrice.children h sk f
     let t:=ReadLaw.target h sk p
     let factor:=fun (b : FinHash) (l : Fin 4)=>WotsProduct.factor r l (t l) (Coordinates.cap p l)
       (fun j=>b (Coordinates.challenge p v ⟨l,j⟩))
     have inside (l : Fin 4) : t l<(params r l.val).divisor := Nat.mod_lt _ (layerFacts r l).1
     have all (b : FinHash) : Forest.sign (joined 36 a b) sk m=some f := (fixedForest b).trans z
     have off (b : FinHash) : offAgree (joined 36 a b) h := fun q _ neq=>left a b q neq
     have children (b : FinHash) : WorkPrice.children (joined 36 a b) sk f=v := by
       simp only [v,WorkPrice.children,root_agrees _ _ (off b)]
     have bill (b : FinHash) : WorkPrice.bills (joined 36 a b) sk f=∏l,factor b l := by
       unfold WorkPrice.bills;apply Finset.prod_congr rfl;intro l _
       rw [children,ReadLaw.actual]
       have target : ReadLaw.target (joined 36 a b) sk p l=t l := by
         simp only [t,ReadLaw.target,auth_agrees _ _ (off b)]
       change R^(ReadLaw.reads (WotsMass.accepts (params r l.val) (ReadLaw.target (joined 36 a b) sk p l))
         (fun j : Fin (Coordinates.cap p l)=>joined 36 a b (digestQuery l.val (leafId p l) (treeId p l) j.val (v l))))=_
       rw [target]
       apply congrArg (fun z=>R^ReadLaw.reads (WotsMass.accepts (params r l.val) (t l)) z)
       funext j
       change joined 36 a b (digestQuery _ _ _ (Coordinates.counter p l j).val _)=_
       rw [Coordinates.actual];apply right a b (Coordinates.challenge p v ⟨l,j⟩)
       exact Coordinates.digest_tag p l j (v l)
     simp only [WorkPrice.price,all,bill,z,avg_mul]
     rw [←product_def]
     calc
       _ ≤ R^f.trials*MomentPrice.detCap r*(∏l : Fin 4,geom (unit*(params r l.val).words)) := by
         apply mul_le_mul_of_nonneg_left (WotsProduct.four p v t inside)
         have positive (d : Bool) : 0≤MomentPrice.detCap d := by cases d <;> decide +kernel
         exact mul_nonneg (pow_nonneg (by decide +kernel) _) (positive _)
       _ = _ := by ring

#print axioms wots
end ShrincsGolfCandidate.Caps2833.Logical.MomentTable
end
