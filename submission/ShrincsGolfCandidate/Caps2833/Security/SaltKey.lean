import ShrincsGolfCandidate.Caps2833.Security.ForestFrame
import ShrincsGolfCandidate.Caps2833.Security.SaltPrice
import ShrincsGolfCandidate.Caps2833.Security.CoinTable
import ShrincsGolfCandidate.Caps2833.Security.SharedReplay
import ShrincsGolfCandidate.F5_2871.SecTransfer
import ShrincsGolfCandidate.Caps2833.PacketModel
import ShrincsGolfCandidate.Caps2833.Security.LabelSession
import ShrincsGolfCandidate.Caps2833.Security.GameObserved
import ShrincsGolfCandidate.Caps2833.Logical.Path
import ShrincsGolfCandidate.Caps2833.Security.LabelForest

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Security.Salt
open ShrincsGolf OracleComp F5Caps2833.OracleSites F5Caps2833.FrameSites
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

def halves : SecretKey ≃ Key×Key where
  toFun sk:=(⟨sk.toNat%2^128,Nat.mod_lt _ (by decide)⟩,
                ⟨sk.toNat/2^128,by have b:=sk.isLt;omega⟩)
  invFun v:=BitVec.ofNat 256 (v.1.val+2^128*v.2.val)
  left_inv sk:=by apply BitVec.eq_of_toNat_eq;have b:=sk.isLt;simp only [BitVec.toNat_ofNat];omega
  right_inv v:=by
    obtain ⟨a,b⟩:=v;have ra:=a.isLt;have rb:=b.isLt
    apply Prod.ext <;> apply Fin.ext <;> simp only [BitVec.toNat_ofNat] <;> omega

def seedFrame (k : Key) (m : Message) : Query :=
  Forest.frame 2 0 k.val (k.val/2^64) (Forest.word64 m 0) (Forest.word64 m 1)
    (Forest.word64 m 2) (Forest.word64 m 3)

theorem true_seed (sk : SecretKey) (m : Message) : Forest.seedQuery sk m=seedFrame (halves sk).2 m := by
   change Forest.frame 2 0 (Forest.word64 sk 2) (Forest.word64 sk 3) _ _ _ _=
      Forest.frame 2 0 (sk.toNat/2^128) (sk.toNat/2^128/2^64) _ _ _ _
   have lo : Forest.word64 sk 2=sk.toNat/2^128%2^64 := by
     simp only [Forest.word64,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
   have hi : Forest.word64 sk 3=sk.toNat/2^128/2^64%2^64 := by
     simp only [Forest.word64,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul];rfl
   rw [lo,hi]
   simp only [Forest.frame,Nat.mod_mod]

def queryTag (q : Query) := q.2.toNat%256
def namedKey (q : Query) : Key := ⟨q.2.toNat/2^128%2^128,Nat.mod_lt _ (by decide)⟩

theorem seed_tag (k : Key) (m : Message) : queryTag (seedFrame k m)=2 := by
   unfold queryTag seedFrame Forest.frame
   simp only [BitVec.toNat_ofNat]
   omega

theorem names (k : Key) (m : Message) : namedKey (seedFrame k m)=k := by
   apply Fin.ext
   have b:=k.isLt
   simp only [namedKey,seedFrame,Forest.frame,BitVec.toNat_ofNat]
   omega

theorem packet_tag (s : Key) (x : Point) :
   queryTag (F5Caps2833.OracleSites.query s x)=45 ∨ queryTag (F5Caps2833.OracleSites.query s x)=46 := by
   unfold queryTag
   rw [(frame_value s x).2]
   rcases x with ⟨a,j⟩|t
   · have enum (i:Fin 5):code i%256=45∨code i%256=46 := by fin_cases i <;> decide
     have c:=enum a.val.1
     simp only [payload,cell,words];omega
   · simp only [payload,cell,words];omega

theorem disjoint (s k : Key) (x : Point) (m : Message) :
   F5Caps2833.OracleSites.query s x≠seedFrame k m := by
   intro eq
   have hh:=packet_tag s x
   rw [eq,seed_tag] at hh
   omega

def probes (qs : List Query) := qs.filter (fun q=>queryTag q=2)
def Hits (s : Key) (qs : List Query) : Prop := ∃q∈qs,∃m : Message,seedFrame s m=q

theorem count (qs : List Query) :
    (Finset.univ.filter (fun k : Key=>Hits k qs)).card≤(probes qs).length := by
    classical
    let ks:=(probes qs).map namedKey
    have incl : Finset.univ.filter (fun k : Key=>Hits k qs)⊆ks.toFinset := by
      intro k hk
      obtain ⟨q,hq,m,eq⟩:=(Finset.mem_filter.mp hk).2
      subst q
      apply List.mem_toFinset.mpr
      exact List.mem_map.mpr ⟨seedFrame k m,List.mem_filter.mpr ⟨hq,decide_eq_true (seed_tag k m)⟩,names k m⟩
    exact (Finset.card_le_card incl).trans (by simpa [ks] using List.toFinset_card_le ks)

private theorem filters {A : Type} (p q : A→Bool) (disj : ∀ a,p a=true → q a=false) (xs : List A) :
    (xs.filter p).length+(xs.filter q).length≤xs.length := by
   induction xs with
   | nil=>simp
   | cons a xs ih=>
     cases h:p a with
     | true=>simpa [h,disj a h,Nat.succ_add] using ih
     | false=>cases k:q a <;> simp [h,k] <;> omega

theorem probes_disjoint (qs : List Query) :
    (SecretRead.probes qs).length+(probes qs).length≤qs.length := by
   unfold SecretRead.probes probes
   apply filters
   intro q lo
   obtain ⟨s,x,eq⟩:=of_decide_eq_true lo
   have t:=packet_tag s x
   rw [eq] at t
   exact decide_eq_false (by omega)

#print axioms true_seed
#print axioms probes_disjoint
#print axioms count
end
end ShrincsGolfCandidate.Caps2833.Security.Salt
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Salt
open ShrincsGolf OracleComp F5Caps2833.OracleSites PacketHybrid
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

def EitherHit (keys : Key×Key) (qs : List Query) := SecretRead.Hits keys.1 qs ∨ Hits keys.2 qs

private theorem fixed_count {K : Type} [Fintype K] (pos : 0<Fintype.card K) (p : K→Prop) (n : Nat)
    (cnt : (Finset.univ.filter p).card≤n) :
    mean (fun k:K=>indicator (decide (p k)))≤(n:ℚ)/(Fintype.card K:ℚ) := by
   simp only [mean,indicator,decide_eq_true_eq,Finset.sum_boole]
   exact div_le_div_of_nonneg_right (by exact_mod_cast cnt) (by positivity)

theorem one_trace (qs : List Query) :
    mean (fun k:Key×Key=>indicator (decide (EitherHit k qs))) ≤
        ((SecretRead.probes qs).length+(probes qs).length:Nat)/(2:ℚ)^128 := by
   let lo (k:Key):=indicator (decide (SecretRead.Hits k qs))
   let hi (k:Key):=indicator (decide (Hits k qs))
   have each (z:Key×Key) : indicator (decide (EitherHit z qs))≤lo z.1+hi z.2 := by
     by_cases a:SecretRead.Hits z.1 qs <;> by_cases b:Hits z.2 qs <;> simp [EitherHit,indicator,lo,hi,a,b]
   have l := fixed_count (K:=Key) (by simp) _ _ (SecretRead.probe_count qs)
   have h := fixed_count (K:=Key) (by simp) _ _ (count qs)
   have le : mean lo+mean hi ≤ ((SecretRead.probes qs).length+(probes qs).length:Nat)/(2:ℚ)^128 := by
     simp only [Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] at l h
     rw [Nat.cast_add,add_div];exact add_le_add l h
   calc
    _ ≤ mean (fun z:Key×Key=>lo z.1+hi z.2) := mean_le _ _ each
    _ = _ := by rw [mean_add,mean_fst,mean_snd]
    _ ≤ _ := le

/-- Two independent 128-bit halves can be charged together. A single physical
request cannot be both a tag-45/46 private packet and a tag-2 salt PRF query.
The index of the paid probe is taken along the actually executed ideal trace. -/
theorem replacement {A : Type} (h : Hash) (patched : SecretKey→Hash)
    (prog : OracleComp HashSpec A) (success : A→Bool)
    (outside : ∀ sk q, (∀x:Point,F5Caps2833.OracleSites.query (halves sk).1 x ≠q) →
        (∀m:Message,seedFrame (halves sk).2 m≠q) →h q=patched sk q) :
    mean (fun sk:SecretKey=>indicator (success (evalWithAnswerFn (patched sk) prog))) ≤
    indicator (success (evalWithAnswerFn h prog))+
       ((SecretRead.probes (SecretRead.reads h prog)).length+(probes (SecretRead.reads h prog)).length:Nat)/(2:ℚ)^128 := by
    let qs:=SecretRead.reads h prog
    let b:=success (evalWithAnswerFn h prog)
    have each (sk:SecretKey) : indicator (success (evalWithAnswerFn (patched sk) prog))≤
        indicator b+indicator (decide (EitherHit (halves sk) qs)) := by
      by_cases hit:EitherHit (halves sk) qs
      · cases b <;> cases success (evalWithAnswerFn (patched sk) prog) <;> simp [hit,indicator]
      · have eq:=SecretRead.congr_on_reads prog h (patched sk) (fun q mem=>outside sk q
             (fun x ex=>hit (Or.inl ⟨q,mem,x,ex⟩)) (fun m ex=>hit (Or.inr ⟨q,mem,m,ex⟩)))
        change indicator (success (evalWithAnswerFn (patched sk) prog)) ≤ indicator b+_
        rw [←eq];simp [b,indicator,hit]
    apply (mean_le _ _ each).trans
    rw [mean_add,mean_const,mean_equiv halves (fun k=>indicator (decide (EitherHit k qs)))]
    exact add_le_add_right (one_trace qs) _

#print axioms replacement
end
end ShrincsGolfCandidate.Caps2833.Security.Salt
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.JointCells
open ShrincsGolf OracleComp F5Caps2833.OracleSites F5Caps2833.PublicOracle
open F5Caps2833.UniformPackets F5Caps2833.PacketGame F5Caps2833.PacketLaw F5Caps2837.PrivateGroup PacketHybrid
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 8192
noncomputable section

abbrev Cells := Point ⊕ Message
abbrev Keys := Key×Key
abbrev Seeds := Message→Digest

theorem message {s t : Key} {m n : Message} (eq : Salt.seedFrame s m=Salt.seedFrame t n) : m=n := by
   obtain ⟨_,_,_,_,a,b,c,d⟩:=ForestFrame.words eq
   have word (v:Message) (i:Nat) : Forest.word64 v i<2^64:=BitVec.isLt _
   simp only [Nat.mod_eq_of_lt (word _ _)] at a b c d
   apply BitVec.eq_of_toNat_eq
   simp only [Forest.word64,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow] at a b c d
   have x:=m.isLt;have y:=n.isLt;omega

def loc (k : Keys) : Cells ↪ Query where
  toFun := Sum.elim (F5Caps2833.OracleSites.query k.1) (Salt.seedFrame k.2)
  inj' := by
    rintro (a|a) (b|b) h
    · exact congrArg Sum.inl (query_inj h).2
    · exact False.elim (Salt.disjoint _ _ _ _ h)
    · exact False.elim (Salt.disjoint _ _ _ _ h.symm)
    · exact congrArg Sum.inr (message h)

private def domainOf {I J : Type} [Fintype I] [DecidableEq J] (extra : Finset J) (f:I→J) :
    {d : Finset J // extra ⊆ d ∧ ∀a,f a∈d} :=
  ⟨_,Finset.subset_union_left (s₂:=Finset.univ.image f),fun u=>
      Finset.mem_union_right _ (Finset.mem_image_of_mem f (Finset.mem_univ u))⟩

def allQueries (extra : Finset Query) : {d : Finset Query // extra ⊆ d ∧ ∀ k x,loc k x ∈ d} :=
  let f : Keys×Cells→Query:=fun u=>loc u.1 u.2
  let e:=domainOf extra f
  ⟨e.val,e.property.1,fun k x=>e.property.2 (k,x)⟩

def spread : (Cells→Digest) ≃ Pieces × Seeds where
  toFun f:=(pieces (fun p=>f (.inl p)),fun m=>f (.inr m))
  invFun v:=Sum.elim (pieces.symm v.1) v.2
  left_inv f:=by funext u;cases u <;> simp [Equiv.symm_apply_apply]
  right_inv v:=by ext1 <;> simp [Equiv.apply_symm_apply]

variable (D : Finset Query) (inc : ∀k x,loc k x∈D)

def atCell (k:Keys) : Cells ↪ D :=
  ⟨fun x=>⟨loc k x,inc k x⟩,fun _ _ h=>(loc k).injective (congrArg Subtype.val h)⟩
abbrev Off (k : Keys) := {q : D // q ∉ Set.range (atCell D inc k)}
def splitAt (k : Keys) : (D→Digest) ≃ (Pieces×Seeds) × (Off D inc k →Digest) :=
  (splitOracle (atCell D inc k)).trans (Equiv.prodCongr spread (Equiv.refl _))

def paint (k : Keys) (raw:D→Digest) (pad:Pads) (w:Worlds) (salt:Seeds) : Hash :=
  extend D ((splitAt D inc k).symm (((fun p=>(pad p,(w p).1)),salt),(splitAt D inc k raw).2))

theorem outside (k : Keys) (raw:D→Digest) (pad:Pads) (w:Worlds) (salt:Seeds) (q:Query)
    (lo : ∀p:Point,F5Caps2833.OracleSites.query k.1 p≠q)
    (hi : ∀m:Message,Salt.seedFrame k.2 m≠q) : extend D raw q=paint D inc k raw pad w salt q := by
   by_cases valid:q∈D
   · have free : (⟨q,valid⟩:D)∉Set.range (atCell D inc k) := by
       rintro ⟨p,eq⟩
       have e:=congrArg Subtype.val eq
       cases p with
       | inl a=>exact lo _ e
       | inr m=>exact hi _ e
     let t : (Pieces×Seeds)×(Off D inc k→Digest):=(((fun p=>(pad p,(w p).1)),salt),(splitAt D inc k raw).2)
     have e:=(splitAt D inc k).apply_symm_apply t
     have coord := congrFun (congrArg Prod.snd e) ⟨⟨q,valid⟩,free⟩
     change ((splitAt D inc k).symm t) ⟨q,valid⟩=raw ⟨q,valid⟩ at coord
     simp only [paint,PacketHybrid.extend,valid,dif_pos]
     exact congrArg BitVec.ofFin coord.symm
   · simp [paint,PacketHybrid.extend,valid]

#print axioms outside
end
end ShrincsGolfCandidate.Caps2833.Security.JointCells
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.JointCells
open ShrincsGolf OracleComp F5Caps2833.OracleSites F5Caps2833.PublicOracle
open F5Caps2833.UniformPackets F5Caps2833.PacketGame F5Caps2833.PacketLaw F5Caps2837.PrivateGroup PacketHybrid
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
noncomputable section

variable (D : Finset Query) (inc : ∀k x,loc k x∈D)

def readFamily (k : Keys) (t : D→Digest) : Family :=
  fun p=>draw (zero p) ((((splitAt D inc k t).1.1) p).2)
def readSeeds (k : Keys) (t : D→Digest) : Seeds := (splitAt D inc k t).1.2

private theorem pieces_seed (f : Pieces×Seeds→ℚ) :
   mean f=mean (fun z:Seeds=>mean (fun pad:Pads=>mean (fun w:Worlds=>f ((fun p=>(pad p,(w p).1)),z)))) := by
   calc
    _ = mean (fun v:Pieces=>mean (fun z:Seeds=>f (v,z))) := mean_prod _
    _ = mean (fun z:Seeds=>mean (fun v:Pieces=>f (v,z))) := commute _
    _ = _ := congrArg (fun g : Seeds→ℚ=>mean g) (funext fun z=>average_parts (fun v=>f (v,z)))

theorem redraw_joint {A : Type} (k : Keys) (prog : Seeds→Family→OracleComp HashSpec A) (success : A→Bool) :
    mean (fun t:D→Digest=>indicator (success (evalWithAnswerFn (extend D t) (prog (readSeeds D inc k t) (readFamily D inc k t))))) =
    mean (fun t:D→Digest=>mean (fun z:Seeds=>mean (fun pad:Pads=>mean (fun w:Worlds=>indicator
      (success (evalWithAnswerFn (paint D inc k t pad w z) (prog z (fun p=>draw (zero p) (w p).1)))))))) := by
   let f (t:D→Digest) := indicator (success (evalWithAnswerFn (extend D t) (prog (readSeeds D inc k t) (readFamily D inc k t))))
   letI : Nonempty Pieces:=⟨fun p=>(⟨0,Nat.two_pow_pos _⟩,(oneWorld (shape p)).1)⟩
   change mean f=_
   rw [replace_piece (splitAt D inc k) f]
   apply congrArg (fun a:(D→Digest)→ℚ=>mean a)
   funext t
   rw [pieces_seed]
   apply congrArg (fun a:Seeds→ℚ=>mean a);funext z
   apply congrArg (fun a:Pads→ℚ=>mean a);funext pad
   apply congrArg (fun a:Worlds→ℚ=>mean a);funext w
   let coords : (Pieces×Seeds)×(Off D inc k→Digest) := (((fun p=>(pad p,(w p).1)),z),(splitAt D inc k t).2)
   have hs : readSeeds D inc k ((splitAt D inc k).symm coords)=z :=
      congrArg (fun c=>c.1.2) ((splitAt D inc k).apply_symm_apply coords)
   have hw : readFamily D inc k ((splitAt D inc k).symm coords)=(fun p=>draw (zero p) (w p).1) := by
      funext p
      exact congrArg (fun c=>draw (zero p) ((c.1.1 p).2)) ((splitAt D inc k).apply_symm_apply coords)
   exact congrArg (fun p=>indicator (success (evalWithAnswerFn (extend D ((splitAt D inc k).symm coords)) p))) (congrArg₂ prog hs hw)

def charged {A : Type} (h : Hash) (a : OracleComp HashSpec A) : ℚ :=
   let qs:=SecretRead.reads h a
   ((SecretRead.probes qs).length+(Salt.probes qs).length:Nat)/(2:ℚ)^128

theorem fixed {A : Type} (t:D→Digest) (pad:Pads) (z:Seeds) (prog : Family→OracleComp HashSpec A) (success:A→Bool) :
    mean (fun k:Keys=>avg (fun w:Worlds=>success (evalWithAnswerFn (paint D inc k t pad w z)
      (prog (fun p=>draw (zero p) (w p).1))))) ≤
    avg (fun labels:Family=>success (evalWithAnswerFn (extend D t) (prog labels)))+
      mean (fun labels:Family=>charged (extend D t) (prog labels))+invoice := by
   let corr (k:Keys) (w:Worlds) := indicator (success (evalWithAnswerFn (paint D inc k t pad w z) (prog (fun p=>assigned (w p)))))
   have point (k:Keys) :
       avg (fun w:Worlds=>success (evalWithAnswerFn (paint D inc k t pad w z) (prog (fun p=>draw (zero p) (w p).1)))) ≤
       mean (corr k)+invoice := by
      let test (w:Worlds) (ids:Family) := success (evalWithAnswerFn (paint D inc k t pad w z) (prog ids))
      exact (comparison shape zero test).trans (add_le_add_right sum_fee _)
   apply (mean_le _ _ point).trans
   rw [mean_add,mean_const,commute corr]
   apply add_le_add_left
   let accept (labels:Family):=indicator (success (evalWithAnswerFn (extend D t) (prog labels)))
   let cost (labels:Family):=charged (extend D t) (prog labels)
   have upper (w:Worlds) : mean (fun k:Keys=>corr k w) ≤
       accept (fun p=>assigned (w p))+cost (fun p=>assigned (w p)) := by
      let pp:=prog (fun p=>assigned (w p))
      have v:=Salt.replacement (extend D t) (fun sk=>paint D inc (Salt.halves sk) t pad w z) pp success
        (fun sk q lo hi=>outside D inc (Salt.halves sk) t pad w z q lo hi)
      rw [mean_equiv Salt.halves (fun k=>corr k w)] at v
      exact v
   exact (mean_le _ _ upper).trans_eq ((mean_add _ _).trans (congrArg₂ (·+·) (assigned_mean accept) (assigned_mean cost)))

/-- The benchmark's uniform 256-bit secret and its true uniform finite hash
can be replaced with a fresh public table, independent packet coordinates and
independent per-message salt seeds. Every eligible physical read is charged
once for its tag; packet rounding contributes a single global invoice. -/
theorem finite_joint {A : Type} (prog : Seeds→Family→OracleComp HashSpec A) (success:A→Bool) :
    mean (fun sk:SecretKey=>mean (fun t:D→Digest=>indicator (success (evalWithAnswerFn (extend D t)
      (prog (readSeeds D inc (Salt.halves sk) t) (readFamily D inc (Salt.halves sk) t)))))) ≤
    mean (fun t:D→Digest=>mean (fun z:Seeds=>
      avg (fun labels:Family=>success (evalWithAnswerFn (extend D t) (prog z labels)))+
      mean (fun labels:Family=>charged (extend D t) (prog z labels))))+invoice := by
   let observed (k : Keys) := mean (fun t:D→Digest=>indicator (success (evalWithAnswerFn (extend D t)
      (prog (readSeeds D inc k t) (readFamily D inc k t)))))
   change mean (fun sk=>observed (Salt.halves sk)) ≤ _
   rw [mean_equiv Salt.halves observed]
   unfold observed
   simp_rw [redraw_joint D inc _ prog success]
   rw [commute]
   calc
    _ = mean (fun t:D→Digest=>mean (fun z:Seeds=>mean (fun pad:Pads=>mean (fun k:Keys=>avg (fun w:Worlds=>
      success (evalWithAnswerFn (paint D inc k t pad w z) (prog z (fun p=>draw (zero p) (w p).1)))))))) := by
      apply congrArg (fun a:(D→Digest)→ℚ=>mean a);funext t
      rw [commute]
      apply congrArg (fun a:Seeds→ℚ=>mean a);funext z
      exact commute _
    _ ≤ mean (fun t:D→Digest=>mean (fun z:Seeds=>mean (fun _:Pads=>
      avg (fun labels:Family=>success (evalWithAnswerFn (extend D t) (prog z labels)))+
      mean (fun labels:Family=>charged (extend D t) (prog z labels))+invoice))) :=
        mean_le _ _ fun t=>mean_le _ _ fun z=>mean_le _ _ fun pad=>fixed D inc t pad z (prog z) success
    _ = _ := by simp only [mean_const,mean_add]

#print axioms finite_joint
end
end ShrincsGolfCandidate.Caps2833.Security.JointCells
end

section

namespace ShrincsGolfCandidate.Caps2833.Security.CoinFamily
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist F5Caps2833.OracleSites F5Caps2833.PublicOracle
open PacketHybrid JointCells
open scoped ENNReal BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

abbrev Prepared (A:Type) := Seeds×Family→OracleComp HashSpec A

def draw {A:Type} [Inhabited A] (p:Seeds→Family→OracleComp World A) : ProbComp (Prepared A) :=
   CoinTable.all (fun z:Seeds×Family=>WorldTape.prepare (p z.1 z.2))

theorem law {A B:Type} [Inhabited A] (p:Seeds→Family→OracleComp World A) (z:Seeds) (l:Family) (h:Hash)
    (k:A×List Query→ProbComp B) :
    𝒮[draw p >>= fun g=>k (evalWithAnswerFn h (g (z,l)),SecretRead.reads h (g (z,l)))] =
    𝒮[WorldTape.trace h (p z l) >>= k] :=
     (CoinTable.project (fun t:Seeds×Family=>WorldTape.prepare (p t.1 t.2)) (z,l)
          (fun t=>k (evalWithAnswerFn h t,SecretRead.reads h t))).trans (WorldTape.prepare_trace h _ k)

def liftRate (a:ℚ) : ENNReal := ENNReal.ofReal (a:ℝ)

theorem lift_mono {a b:ℚ} (h:a≤b) : liftRate a≤liftRate b :=
   ENNReal.ofReal_le_ofReal (by exact_mod_cast h)

variable (D:Finset Query) (inc:∀k x,JointCells.loc k x∈D)

def real {A:Type} (g:Prepared A) (s:A→Bool) : ℚ :=
  mean (fun sk:SecretKey=>mean (fun t:D→Digest=>indicator (s (evalWithAnswerFn (extend D t)
    (g (readSeeds D inc (Salt.halves sk) t,readFamily D inc (Salt.halves sk) t))))))

def ideal {A:Type} (g:Prepared A) (s:A→Bool) : ℚ :=
  mean (fun t:D→Digest=>mean (fun z:Seeds=>
    F5Caps2833.UniformPackets.avg (fun l:Family=>s (evalWithAnswerFn (extend D t) (g (z,l))))+
    mean (fun l:Family=>charged (extend D t) (g (z,l)))))

/-- The private-coin law is independent of every true private key and public
table. Its conditional program still uses the selected labels and can branch
arbitrarily on all earlier coin, hash and signing answers. -/
theorem adaptive {A:Type} [Inhabited A] (p:Seeds→Family→OracleComp World A) (success:A→Bool) :
    expectedValue (draw p) (fun g=>liftRate (real D inc g success)) ≤
      expectedValue (draw p) (fun g=>liftRate (ideal D g success+invoice)) := by
   apply expectedValue_mono
   intro g
   exact lift_mono (finite_joint D inc (fun z l=>g (z,l)) success)

theorem uniform {A:Type} [Fintype A] [Nonempty A] [SampleableType A] (f:A→ℚ)
    (pos:∀a,0≤f a) : expectedValue ($ᵗ A : ProbComp A) (fun a=>liftRate (f a))=liftRate (mean f) := by
   have h:0<(Fintype.card A:ℝ):=by exact_mod_cast Fintype.card_pos
   rw [expectedValue_def,tsum_fintype]
   simp only [liftRate,probOutput_uniformSample,←Finset.mul_sum,mean,Rat.cast_div,Rat.cast_sum,
      Rat.cast_natCast,ENNReal.ofReal_div_of_pos h,ENNReal.ofReal_natCast]
   rw [ENNReal.ofReal_sum_of_nonneg (fun a _=>by exact_mod_cast pos a),div_eq_mul_inv,mul_comm]

#print axioms law
#print axioms adaptive
end
end ShrincsGolfCandidate.Caps2833.Security.CoinFamily
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.CoinFamily
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist F5_2871.SecTransfer
open F5Caps2833.OracleSites F5Caps2833.PublicOracle PacketHybrid JointCells
open scoped ENNReal BigOperators Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

/-- Drop the transcript to recover the benchmark's actual evaluator at a fixed hash. -/
theorem forget {A:Type} (h:Hash) (p:OracleComp World A) :
   Prod.fst <$> WorldTape.trace h p=simulateQ (fixed h) p := by
   induction p using OracleComp.inductionOn with
   | pure x=>rfl
   | query_bind q tail ih=>
     cases q with
     | inl c=>
        simp only [WorldTape.trace,construct_query_bind,map_bind,simulateQ_bind,simulateQ_spec_query,F5_2871.SecTransfer.fixed]
        apply bind_congr;intro x;exact ih x
     | inr req=>
        simp only [WorldTape.trace,construct_query_bind,Functor.map_map,simulateQ_bind,simulateQ_spec_query,F5_2871.SecTransfer.fixed,pure_bind]
        exact ih (h req)

theorem at_fixed {A:Type} [Inhabited A] (p:Seeds→Family→OracleComp World A) (z:Seeds) (l:Family) (h:Hash)
    (win:A→Bool) :
    Pr[fun x=>win x=true | simulateQ (fixed h) (p z l)]=
      Pr[fun g=>win (evalWithAnswerFn h (g (z,l)))=true | draw p] := by
   have e:=law p z l h (fun u=>pure u.1)
   simp only [←map_eq_pure_bind,forget] at e
   have probs:=congrArg (fun μ=>Pr[fun a=>win a=true | μ]) e
   simpa only [probEvent_evalSPMF,probEvent_map,Function.comp_def] using probs.symm

private theorem mean_nonneg {A:Type} [Fintype A] (f:A→ℚ) (pos:∀a,0≤f a) : 0≤mean f :=
   div_nonneg (Finset.sum_nonneg (fun a _=>pos a)) (Nat.cast_nonneg _)

theorem flip {A B:Type} (a:ProbComp A) (b:ProbComp B) (f:A→B→ENNReal) :
    expectedValue a (fun x=>expectedValue b (f x))=expectedValue b (fun y=>expectedValue a (fun x=>f x y)) := by
   simp only [expectedValue,←ENNReal.tsum_mul_left]
   rw [ENNReal.tsum_comm]
   apply tsum_congr;intro y
   apply tsum_congr;intro x
   exact mul_left_comm ..

variable (D:Finset Query) (inc:∀k x,JointCells.loc k x∈D)

def tableEvent {A:Type} (p:Seeds→Family→OracleComp World A) (win:A→Bool) : ENNReal :=
   expectedValue ($ᵗ SecretKey) (fun sk=>expectedValue ($ᵗ (D→Digest)) (fun t=>
      Pr[fun y=>win y=true | simulateQ (fixed (PacketHybrid.extend D t))
         (p (readSeeds D inc (Salt.halves sk) t) (readFamily D inc (Salt.halves sk) t))]))

private theorem trials {A:Type} (p:ProbComp A) (hit:A→Bool) :
   Pr[fun a=>hit a=true | p]=expectedValue p (fun a=>liftRate (indicator (hit a))) := by
   simp only [probEvent_eq_tsum_ite,expectedValue]
   apply tsum_congr;intro a
   cases he:hit a <;> simp [he,indicator,liftRate]

theorem real_average {A:Type} [Inhabited A] (p:Seeds→Family→OracleComp World A) (win:A→Bool) :
    tableEvent D inc p win=expectedValue (draw p) (fun g=>liftRate (real D inc g win)) := by
   let f (sk:SecretKey) (t:D→Digest) (g:Prepared A) :=
      indicator (win (evalWithAnswerFn (PacketHybrid.extend D t)
         (g (readSeeds D inc (Salt.halves sk) t,readFamily D inc (Salt.halves sk) t))))
   have pos sk t g : 0≤f sk t g:=by unfold f indicator;split <;> decide
   unfold tableEvent
   simp_rw [at_fixed p,trials]
   change expectedValue _ (fun sk=>expectedValue _ (fun t=>expectedValue (draw p) (fun g=>liftRate (f sk t g))))=_
   have step (sk:SecretKey):expectedValue ($ᵗ (D→Digest)) (fun t=>expectedValue (draw p) (fun g=>liftRate (f sk t g)))=
      expectedValue (draw p) (fun g=>liftRate (mean (fun t=>f sk t g))) := by
     rw [flip];congr 1;funext g;exact uniform _ (fun t=>pos sk t g)
   simp only [step]
   rw [flip]
   congr 1;funext g
   exact uniform _ (fun sk=>mean_nonneg _ (fun t=>pos sk t g))

theorem adaptive_event {A:Type} [Inhabited A] (p:Seeds→Family→OracleComp World A) (win:A→Bool) :
    tableEvent D inc p win ≤ expectedValue (draw p) (fun g=>liftRate (ideal D g win+invoice)) :=
   (real_average D inc p win).le.trans (adaptive D inc p win)

#print axioms forget
#print axioms adaptive_event
end
end ShrincsGolfCandidate.Caps2833.Security.CoinFamily
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.KeySwitch
open ShrincsGolf OracleComp F5Caps2833.OracleSites F5Caps2833.PublicOracle
open F5Caps2833.UniformPackets F5Caps2833.PacketGame F5Caps2833.PacketLaw F5Caps2837.PrivateGroup PacketHybrid JointCells
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

def flag {A:Type} (k:Keys) (h:Hash) (p:OracleComp HashSpec A) (success:A→Bool):Bool:=
 success (evalWithAnswerFn h p) || decide (Salt.EitherHit k (SecretRead.reads h p))

/-- The oracle replacement is compared by one Boolean event. This preserves
the unit payoff when more than one monitored bad event occurs. -/
theorem one {A:Type} (h g:Hash) (k:Keys) (p:OracleComp HashSpec A) (success:A→Bool)
 (outside:∀q,(∀x:Point,F5Caps2833.OracleSites.query k.1 x≠q)→(∀m:Message,Salt.seedFrame k.2 m≠q)→h q=g q):
 indicator (success (evalWithAnswerFn g p)) ≤ indicator (flag k h p success):=by
 by_cases yes:Salt.EitherHit k (SecretRead.reads h p)
 · simp only [flag,yes,decide_true,Bool.or_true];cases success (evalWithAnswerFn g p) <;>decide
 · have same:=SecretRead.congr_on_reads p h g (fun q mem=>outside q
        (fun x eq=>yes (Or.inl ⟨q,mem,x,eq⟩)) (fun m eq=>yes (Or.inr ⟨q,mem,m,eq⟩)))
   simp only [flag,yes,decide_false,Bool.or_false,same,le_refl]

variable (D:Finset Query) (inc:∀k x,loc k x∈D)

theorem switch {A:Type} (t:D→Digest) (pad:Pads) (z:Seeds) (prog:Family→OracleComp HashSpec A) (success:A→Bool):
 mean (fun k:Keys=>avg (fun w:Worlds=>success (evalWithAnswerFn (paint D inc k t pad w z)
      (prog (fun p=>draw (zero p) (w p).1))))) ≤
 mean (fun labels:Family=>mean (fun k:Keys=>indicator (flag k (extend D t) (prog labels) success)))+invoice:=by
   let corr (k:Keys) (w:Worlds):=indicator (success (evalWithAnswerFn (paint D inc k t pad w z) (prog (fun p=>assigned (w p)))))
   have point (k:Keys):
       avg (fun w:Worlds=>success (evalWithAnswerFn (paint D inc k t pad w z) (prog (fun p=>draw (zero p) (w p).1)))) ≤
       mean (corr k)+invoice:=by
        let test (w:Worlds) (ids:Family):=success (evalWithAnswerFn (paint D inc k t pad w z) (prog ids))
        exact (comparison shape zero test).trans (add_le_add_right sum_fee _)
   apply (mean_le _ _ point).trans
   rw [mean_add,mean_const,commute corr]
   apply add_le_add_left
   let score:=fun l:Family=>mean (fun k:Keys=>indicator (flag k (extend D t) (prog l) success))
   rw [←assigned_mean score]
   apply mean_le
   intro w;apply mean_le;intro k
   exact one _ _ _ _ _ (fun q lo hi=>outside D inc k t pad w z q lo hi)

theorem finite {A:Type} (prog:Seeds→Family→OracleComp HashSpec A) (success:A→Bool):
 mean (fun sk:SecretKey=>mean (fun t:D→Digest=>indicator (success (evalWithAnswerFn (extend D t)
      (prog (readSeeds D inc (Salt.halves sk) t) (readFamily D inc (Salt.halves sk) t)))))) ≤
 mean (fun t:D→Digest=>mean (fun z:Seeds=>mean (fun labels:Family=>mean (fun k:Keys=>
      indicator (flag k (extend D t) (prog z labels) success)))))+invoice:=by
   let observed (k:Keys):=mean (fun t:D→Digest=>indicator (success (evalWithAnswerFn (extend D t)
      (prog (readSeeds D inc k t) (readFamily D inc k t)))))
   change mean (fun sk=>observed (Salt.halves sk))≤_
   rw [mean_equiv Salt.halves observed]
   unfold observed
   simp_rw [redraw_joint D inc _ prog success]
   rw [commute]
   calc
    _ = mean (fun t:D→Digest=>mean (fun z:Seeds=>mean (fun pad:Pads=>mean (fun k:Keys=>avg (fun w:Worlds=>
      success (evalWithAnswerFn (paint D inc k t pad w z) (prog z (fun p=>draw (zero p) (w p).1)))))))) := by
      apply congrArg (fun a:(D→Digest)→ℚ=>mean a);funext t
      rw [commute]
      apply congrArg (fun a:Seeds→ℚ=>mean a);funext z;exact commute _
    _ ≤ mean (fun t:D→Digest=>mean (fun z:Seeds=>mean (fun _:Pads=>
      mean (fun labels:Family=>mean (fun k:Keys=>indicator (flag k (extend D t) (prog z labels) success)))+invoice))) :=
        mean_le _ _ fun t=>mean_le _ _ fun z=>mean_le _ _ fun pad=>switch D inc t pad z (prog z) success
    _ = _ := by simp only [mean_const,mean_add]

#print axioms finite
end
end ShrincsGolfCandidate.Caps2833.Security.KeySwitch
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PacketWords
open ShrincsGolf F5Caps2833.OracleSites F5Caps2833.PublicOracle F5Caps2833.PacketLaw F5Caps2837.PrivateGroup
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
set_option exponentiation.threshold 80000
noncomputable section

def words {s:Shape} (t:Tape s) (i:Nat) : BitVec 256 :=
  if h:i<blocks s then BitVec.ofFin (t ⟨i,h⟩) else 0

theorem plane_sum (f:Nat→BitVec 256) (first n:Nat) :
    PacketModel.plane f first n=∑i:Fin n,(f (first+i.val)).toNat*(2^256)^i.val := by
   induction n with
   | zero=>simp [PacketModel.plane]
   | succ n ih=>
     rw [PacketModel.plane,ih,Fin.sum_univ_castSucc]
     simp only [Fin.val_last,Fin.val_castSucc]
     rw [←pow_mul]

theorem tape_value (s:Shape) (t:Tape s) :
    (tape s t).val=PacketModel.plane (words t) 0 (blocks s) := by
   rw [plane_sum]
   change (∑i:Fin (blocks s),(t i).val*(2^256)^i.val)=_
   apply Finset.sum_congr rfl
   intro i _
   simp [words,i.isLt]

theorem append (f:Nat→BitVec 256) (a b:Nat) :
    PacketModel.plane f 0 (a+b)=PacketModel.plane f 0 a+2^(256*a)*PacketModel.plane f a b := by
   induction b with
   | zero=>simp [PacketModel.plane]
   | succ n ih=>
     rw [Nat.add_succ,PacketModel.plane,ih,PacketModel.plane]
     simp only [Nat.zero_add,Nat.mul_add,pow_add]
     ring

theorem plane_lt (f:Nat→BitVec 256) (a n:Nat) :
    PacketModel.plane f a n<2^(256*n) := by
   induction n with
   | zero=>simp [PacketModel.plane]
   | succ n ih=>
      have hv: (f (a+n)).toNat+1≤2^256:=(f (a+n)).isLt
      rw [PacketModel.plane,Nat.mul_succ,pow_add]
      calc
       _ < 2^(256*n)+(f (a+n)).toNat*2^(256*n) := Nat.add_lt_add_right ih _
       _ = ((f (a+n)).toNat+1)*2^(256*n) := by ring
       _ ≤ 2^256*2^(256*n) := Nat.mul_le_mul_right _ hv
       _ = _ := Nat.mul_comm ..

theorem shape_sizes (s:Shape) :
    blocks s = PacketModel.lowWords (group s)+PacketModel.highWords (group s) ∧
    2^padding s*L^group s=2^(256*PacketModel.lowWords (group s)) ∧
    K s=PacketModel.limit (group s) := by
   cases s <;> decide +kernel

theorem physical_planes (s:Shape) (t:Tape s) :
    let a:=PacketModel.lowWords (group s)
    let b:=PacketModel.highWords (group s)
    let f:=words t
    let x:=(unpack (tape s t)).2
    x.1.val=(PacketModel.plane f 0 a)%L^group s ∧ x.2.val=PacketModel.plane f a b := by
   dsimp only
   obtain ⟨hb,sz,_⟩:=shape_sizes s
   obtain ⟨lo,_,hi⟩:=raw_bits (tape s t)
   rw [tape_value,hb,append,sz,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (plane_lt ..)] at lo
   rw [tape_value,hb,append,sz,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (plane_lt ..),Nat.zero_add] at hi
   exact ⟨lo,hi⟩

#print axioms physical_planes
end
end ShrincsGolfCandidate.Caps2833.Security.PacketWords
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PacketWords
open ShrincsGolf F5Caps2833.OracleSites F5Caps2833.PublicOracle F5Caps2833.PacketLaw F5Caps2837.PrivateGroup
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
set_option exponentiation.threshold 80000
noncomputable section

theorem digit_mod (R g j x:Nat) (lt:j<g) :
    (x%R^g)/R^j%R=x/R^j%R := by
   have e:g=j+(g-(j+1))+1:=by omega
   have sz:R^g=R^j*(R*R^(g-(j+1))) := by
      conv_lhs=>rw [e,pow_succ,pow_add]
      ring
   rw [sz,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (dvd_mul_right ..)]

private theorem lower_result {L R g K:Nat} (x:Raw L R g K) (j:Fin g) :
    (F5Caps2837.PrivateGroup.decode x j).val=x.1.val/L^j.val%L+L*(x.2.val/R^j.val%R) := by
   change x.1.val/L^j.val%L+L*((x.2.val%R^g)/R^j.val%R)=_
   rw [digit_mod R g j.val x.2.val j.isLt]

theorem draw_value {L R g K E:Nat} (rpos:0<R) (last:E<R^g)
    (x:Full L R g K E) (default:Targets L R g) (j:Fin g) :
    (draw default x j).val=
       if x.2.val/R^g=K then (default j).val
       else x.1.val/L^j.val%L+L*(x.2.val/R^j.val%R) := by
   have powpos:0<R^g:=pow_pos rpos _
   by_cases good:x.2.val<K*R^g
   · have smaller:x.2.val/R^g<K:=(Nat.div_lt_iff_lt_mul powpos).mpr good
     let y:Raw L R g K:=(x.1,⟨x.2.val,good⟩)
     have ey:x=(y.1,Fin.castAdd E y.2):=Prod.ext rfl (Fin.ext rfl)
     rw [if_neg (Nat.ne_of_lt smaller)]
     rw [ey,lower_band,lower_result]
     rfl
   · have lo:K*R^g≤x.2.val:=by omega
     have hi:x.2.val<K*R^g+E:=x.2.isLt
     have max:x.2.val<(K+1)*R^g:=by rw [Nat.add_mul,one_mul];omega
     have le:K≤x.2.val/R^g:=(Nat.le_div_iff_mul_le powpos).mpr lo
     have lt':x.2.val/R^g<K+1:=(Nat.div_lt_iff_lt_mul powpos).mpr max
     let y:Bad L g E:=(x.1,⟨x.2.val-K*R^g,by omega⟩)
     have ey:x=(y.1,Fin.natAdd (K*R^g) y.2):=Prod.ext rfl (Fin.ext (Nat.add_sub_of_le lo).symm)
     rw [if_pos (by omega),ey,upper_band]

theorem actual_node (s:Shape) (t:Tape s) (j:Fin (group s)) :
   PacketModel.node (group s) (words t) j.val =
     (draw (fun _=>⟨0,by unfold L r;positivity⟩) (unpack (tape s t)).2 j).val := by
   obtain ⟨lo,hi⟩:=physical_planes s t
   have h:=draw_value (L:=L) (R:=r) (g:=group s) (K:=K s) (E:=E s) (by decide)
      (Nat.mod_lt _ (pow_pos (by decide) _)) ((unpack (tape s t)).2)
      (fun _=>⟨0,by unfold L r;positivity⟩) j
   rw [lo,hi,digit_mod L (group s) j.val _ j.isLt] at h
   unfold PacketModel.node PacketModel.nodeOfPlanes
   conv_lhs=>rw [←(shape_sizes s).2.2]
   exact h.symm

#print axioms actual_node
end
end ShrincsGolfCandidate.Caps2833.Security.PacketWords
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PacketWords
open ShrincsGolf F5Caps2833.OracleSites F5Caps2833.PublicOracle F5Caps2833.PacketLaw F5Caps2833.PacketGame F5Caps2837.PrivateGroup
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
set_option exponentiation.threshold 80000
noncomputable section

def copyNumber (s:Shape) : Fin (K s) :=
   ⟨0,by cases s <;> decide +kernel⟩

def representative (s:Shape) (target:Label s) : Tape s :=
  let raw:=encode (copyNumber s) target
  (tape s).symm (unpack.symm ((⟨0,Nat.two_pow_pos _⟩:Fin (2^padding s)),
     (raw.1,Fin.castAdd (E s) raw.2)))

theorem chosen (s:Shape) (target:Label s) (fallback:Label s) :
  draw fallback (unpack (tape s (representative s target))).2=target := by
   simp only [representative,Equiv.apply_symm_apply,lower_band,decode_encode]

def familyOf (raw:Point→Digest) : Family :=
   fun p=>draw (zero p) (unpack (tape (shape p) (regroup raw p))).2

def synthesize (f:Family) : Point→Digest :=
  regroup.symm (fun p=>representative (shape p) (f p))

theorem sectionOf (f:Family) : familyOf (synthesize f)=f := by
   funext p
   unfold familyOf synthesize
   rw [regroup.apply_symm_apply,chosen]

theorem node_family (raw:Point→Digest) (p:Packet) (j:Fin (group (shape p))) :
    PacketModel.node (group (shape p)) (words (regroup raw p)) j.val=(familyOf raw p j).val :=
    actual_node (shape p) (regroup raw p) j

theorem node_replay (raw:Point→Digest) (p:Packet) (j:Fin (group (shape p))) :
    PacketModel.node (group (shape p)) (words (regroup (synthesize (familyOf raw)) p)) j.val=
    PacketModel.node (group (shape p)) (words (regroup raw p)) j.val := by
   rw [node_family,node_family,sectionOf]

#print axioms sectionOf
#print axioms node_replay
end
end ShrincsGolfCandidate.Caps2833.Security.PacketWords
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.QueryLimit
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist F5_2871.SecTransfer
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section

/-- The first unaffordable SHA request has no answer. This prevents a losing
continuation from generating free private-key probes in the expectation. -/
def stop {A:Type} (p:OracleComp HashSpec A) : Nat→OracleComp HashSpec (Option A) :=
  OracleComp.construct (fun a _=>pure (some a)) (fun q _ next fuel=>match fuel with
    | 0=>pure none
    | k+1=>HashSpec.query q >>= fun y=>next y k) p

theorem stop_eval {A:Type} (h:Hash) (p:OracleComp HashSpec A) (Q:Nat) :
  evalWithAnswerFn h (stop p Q)=if calls h p≤Q then some (evalWithAnswerFn h p) else none := by
  induction p using OracleComp.inductionOn generalizing Q with
  | pure a=>simp [stop,calls,evalWithAnswerFn_pure]
  | query_bind q tail ih=>
    cases Q with
    | zero=>change none=if 1+calls h (tail (h q))≤0 then some _ else none
            rw [if_neg (by omega)]
    | succ k=>change evalWithAnswerFn h (stop (tail (h q)) k)=if 1+calls h (tail (h q))≤k+1 then some (evalWithAnswerFn h (tail (h q))) else none
              rw [ih]
              by_cases b:calls h (tail (h q))≤k
              · rw [if_pos b,if_pos (by omega)]
              · rw [if_neg b,if_neg (by omega)]

theorem stop_reads {A:Type} (h:Hash) (p:OracleComp HashSpec A) (Q:Nat) :
   SecretRead.reads h (stop p Q)=(SecretRead.reads h p).take Q := by
  induction p using OracleComp.inductionOn generalizing Q with
  | pure a=>simp [stop,SecretRead.reads]
  | query_bind q tail ih=>
    cases Q with
    | zero=>rfl
    | succ k=>exact congrArg (List.cons q) (ih (h q) k)

theorem bounded {A:Type} (h:Hash) (p:OracleComp HashSpec A) (Q:Nat) :
   (SecretRead.reads h (stop p Q)).length≤Q := by
  rw [stop_reads,List.length_take];exact min_le_left ..

theorem trace_count {A:Type} (h:Hash) (p:OracleComp World A) (u:Nat) :
  (fun t:A×List Query=>(t.1,u+t.2.length)) <$> WorldTape.trace h p=(fixedRun h p).run u := by
  induction p using OracleComp.inductionOn generalizing u with
  | pure a=>simp only [WorldTape.trace,construct_pure,map_pure,fixedRun_pure,StateT.run_pure,List.length_nil,Nat.add_zero]
  | query_bind q k ih=>
    rw [fixedRun_query]
    cases q with
    | inl c=>
      simp only [WorldTape.trace,construct_query_bind,map_bind,fixed,hashCost,Nat.add_zero]
      apply bind_congr;intro x;exact ih x u
    | inr req=>
      simp only [WorldTape.trace,construct_query_bind,fixed,pure_bind,Functor.map_map]
      change (fun t:A×List Query=>(t.1,u+(t.2.length+1))) <$> WorldTape.trace h (k (h req))=_
      change _=(fixedRun h (k (h req))).run (u+1)
      rw [←ih (h req) (u+1)]
      apply congrArg (fun fn=>fn <$> _)
      funext t;exact congrArg (Prod.mk t.1) (show u+(t.2.length+1)=u+1+t.2.length by omega)

#print axioms stop_eval
#print axioms bounded
#print axioms trace_count
end
end ShrincsGolfCandidate.Caps2833.Security.QueryLimit
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.JointCells
open ShrincsGolf F5Caps2833.OracleSites F5Caps2833.PublicOracle F5Caps2833.PacketLaw F5Caps2837.PrivateGroup PacketHybrid
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

def raw (h:Hash) (sk:SecretKey) : Point→Digest :=
    fun p=>(h (F5Caps2833.OracleSites.query (Salt.halves sk).1 p)).toFin

variable (D:Finset Query) (inc:∀k x,loc k x∈D)

theorem true_seed (sk:SecretKey) (h:Hash) (m:Message) :
    readSeeds D inc (Salt.halves sk) (restrict D h) m=(h (Forest.seedQuery sk m)).toFin := by
   rw [Salt.true_seed];rfl

theorem true_packets (sk:SecretKey) (h:Hash) :
    readFamily D inc (Salt.halves sk) (restrict D h)=PacketWords.familyOf (raw h sk) := rfl

theorem physical_replay (sk:SecretKey) (t:D→Digest) (m:Message) :
    (readSeeds D inc (Salt.halves sk) t m=(extend D t (Forest.seedQuery sk m)).toFin) ∧
    (readFamily D inc (Salt.halves sk) t=PacketWords.familyOf (raw (extend D t) sk)) := by
   have e:=restrict_extend D t
   exact ⟨by simpa only [e] using true_seed D inc sk (extend D t) m,
      by simpa only [e] using true_packets D inc sk (extend D t)⟩

/-- All hidden packet words and all salt-seed addresses for every key sit in
the same eager domain as all possible public, verification and signing reads
on every branch, including branches selected by private coins. -/
def gameDomain (a:Adversary GameLog.sizes) :=
  allQueries (F5_2871.SecTransfer.footprint (F5_2871.SecTransfer.count (submission.game a) 0))

theorem domain_contains (a:Adversary GameLog.sizes) :
  F5_2871.SecTransfer.footprint (F5_2871.SecTransfer.count (submission.game a) 0)⊆(gameDomain a).val ∧
  ∀ (k:Keys) (x:Cells),loc k x∈(gameDomain a).val := (gameDomain a).property

#print axioms physical_replay
#print axioms domain_contains
end
end ShrincsGolfCandidate.Caps2833.Security.JointCells
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PacketWords
open ShrincsGolf F5Caps2833.OracleSites F5Caps2833.PublicOracle F5Caps2833.PacketLaw F5Caps2837.PrivateGroup Logical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

def pointAt : (p:Packet)→Fin (blocks (shape p))→Point
 | .inl a,j=>.inl (a,j)
 | .inr (.inl (.inl g)),j=>.inr (.inl (.inl (g,j)))
 | .inr (.inl (.inr ())),j=>.inr (.inl (.inr j))
 | .inr (.inr (.inl g)),j=>.inr (.inr (.inl (g,j)))
 | .inr (.inr (.inr ())),j=>.inr (.inr (.inr j))

theorem at_point (raw:Point→Digest) (p:Packet) (j:Fin (blocks (shape p))) :
    regroup raw p j=raw (pointAt p j) := by
   rcases p with _|((_|⟨⟩)|(_|⟨⟩)) <;>rfl

/-- All the plane words must be taken from this single packet. -/
def Reaches (p:Packet) (loc:Location) (qs:SecretKey→Nat→Query) : Prop :=
  group (shape p)=loc.size ∧ loc.slot < group (shape p) ∧
  ∀ (sk:SecretKey) (j:Fin (blocks (shape p))),
     F5Caps2833.OracleSites.query (Salt.halves sk).1 (pointAt p j)=qs sk j.val

def fetch (f:Family) (loc:Location) (qs:SecretKey→Nat→Query) : Nat := by
  classical
  exact if e:∃p,Reaches p loc qs then (f e.choose ⟨loc.slot,e.choose_spec.2.1⟩).val else 0

private theorem monochrome (x y:Nat→Dig) (first n:Nat)
     (eq:∀i,i < n→x (first+i)=y (first+i)) :
     PacketModel.plane x first n=PacketModel.plane y first n := by
   induction n with
   | zero=>rfl
   | succ n ih=>
      simp only [PacketModel.plane,ih (fun i hi=>eq i (by omega)),eq n (by omega)]

theorem node_at (x y:Nat→Dig) (g i:Nat) (eq:∀j,j < PacketModel.lowWords g+PacketModel.highWords g→x j=y j) :
     PacketModel.node g x i=PacketModel.node g y i := by
   unfold PacketModel.node
   rw [monochrome x y 0 _ (by intro j hj;simp only [Nat.zero_add];exact eq j (by omega)),
       monochrome x y (PacketModel.lowWords g) _ (by intro j hj;exact eq _ (by omega))]

theorem fetch_real (h:Hash) (sk:SecretKey) (loc:Location) (qs:SecretKey→Nat→Query)
    (exists_:∃p,Reaches p loc qs) :
    fetch (familyOf (JointCells.raw h sk)) loc qs =
     PacketModel.node loc.size (fun j=>h (qs sk j)) loc.slot := by
   classical
   unfold fetch
   rw [dif_pos exists_]
   let p:=exists_.choose
   obtain ⟨size,slot,addresses⟩:=exists_.choose_spec
   rw [←node_family (JointCells.raw h sk) p ⟨loc.slot,slot⟩,←size]
   apply node_at
   intro i hi
   have lt:i < blocks (shape p):=by rwa [(shape_sizes (shape p)).1]
   simp only [words,dif_pos lt,at_point,JointCells.raw]
   exact congrArg (fun q:Query=>(h q:Dig)) (addresses sk ⟨i,lt⟩)

def labelStart (f:Family) : StartFn := fun r l tree lf c=>
  let loc:=startLocation r l lf c
  fetch f loc (fun k j=>privateQuery k 45 l tree (loc.first+j))

theorem start_at (h:Hash) (sk:SecretKey) (r:Bool) (l tree lf c:Nat)
    (reachable:∃p,Reaches p (startLocation r l lf c) (fun k j=>privateQuery k 45 l tree ((startLocation r l lf c).first+j))) :
    labelStart (familyOf (JointCells.raw h sk)) r l tree lf c=start h sk r l tree lf c :=
  fetch_real h sk _ _ reachable

#print axioms fetch_real
#print axioms start_at
end
end ShrincsGolfCandidate.Caps2833.Security.PacketWords
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PacketWords
open ShrincsGolf Forest F5Caps2833.Address F5Caps2833.OracleSites F5Caps2833.PublicOracle F5Caps2833.PacketLaw
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

def guardQ (d:Decoded) (r:Fin 12) (g:Nat) (k:SecretKey) (j:Nat) :=
    Forest.privateQuery k (flat d.position) r.val (258*g+j)

def guardNode (f:Family) (d:Decoded) (r:Fin 12) (g j:Nat) :=
   fetch f ⟨0,512,j⟩ (guardQ d r g)

def guards (f:Family) (d:Decoded) (r:Fin 12) : Array Nat :=
   if !guarded r.val then #[] else
   (List.range (if r.val=5 then 8 else 4)).foldl (fun tape g=>
        (List.range 512).foldl (fun acc j=>acc.push (guardNode f d r g j)) tape) #[]

def rawRow {A:Type} (v:Nat→A) (n:Nat) :=
   (List.range n).foldl (fun (vs:Array A) i=>vs.push (v i)) #[]

theorem raw_succ {A:Type} (v:Nat→A) (n:Nat) : rawRow v (n+1)=(rawRow v n).push (v n) := by
   simp only [rawRow,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
theorem raw_size {A:Type} (v:Nat→A) (n:Nat) : (rawRow v n).size=n := by
   induction n with
   | zero=>rfl
   | succ n ih=>rw [raw_succ,Array.size_push,ih]
theorem raw_read {A:Type} (v:Nat→A) (n i:Nat) (lt:i < n) : (rawRow v n)[i]?=some (v i) := by
   induction n with
   | zero=>omega
   | succ n ih=>
      rw [raw_succ,Array.getElem?_push,raw_size]
      by_cases eq:i=n
      · simp [eq]
      · simp only [if_neg eq];exact ih (by omega)

private theorem fold_range {A B:Type} (vs:List A) (f g:B→A→B) (v:B)
    (e:∀i∈vs,∀b,f b i=g b i) : vs.foldl f v=vs.foldl g v := by
   induction vs generalizing v with
   | nil=>rfl
   | cons a xs ih=>rw [List.foldl_cons,List.foldl_cons,e a (by simp)];exact ih _ (fun j hj=>e j (by simp [hj]))

private theorem id_bind {A B:Type} (x:Id A) (f:A→Id B) : (x >>= f)=f x:=rfl
private theorem id_pure {A:Type} (x:A) : (pure x:Id A)=x:=rfl

theorem guard_eq (h:Hash) (sk:SecretKey) (d:Decoded) (r:Fin 12)
    (reachable:guarded r=true→∀g,g < (if r.val=5 then 8 else 4)→∀j,j < 512→
       ∃p,Reaches p ⟨0,512,j⟩ (guardQ d r g)) :
    guards (familyOf (JointCells.raw h sk)) d r=guardTape (m:=Id) h sk d r := by
   unfold guards guardTape
   split
   · rfl
   · simp only [Forest.Evaluation.id_fold,id_bind,id_pure]
     rename_i active
     have live:guarded r=true:=by cases e:guarded r <;> simp [e] at active ⊢
     apply fold_range
     intro g hg acc
     apply fold_range
     intro j hj vs
     apply congrArg (Array.push vs)
     rw [guardNode,fetch_real h sk _ _ (reachable live g (List.mem_range.mp hg) j (List.mem_range.mp hj))]
     let v:=fun t=>h (guardQ d r g sk t)
     change PacketModel.node 512 v j=PacketModel.node 512 (fun i=>(rawRow v 258)[i]?.getD 0) j
     apply node_at
     intro i bound
     change i < 258 at bound
     rw [raw_read v 258 i bound];rfl

#print axioms guard_eq
end
end ShrincsGolfCandidate.Caps2833.Security.PacketWords
end
