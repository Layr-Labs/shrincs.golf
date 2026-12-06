import ShrincsGolfCandidate.Caps2833.Semantics.Fiber
import ShrincsGolfCandidate.Caps2833.Semantics.ShaTape
import ShrincsGolfCandidate.Caps2833.Semantics.UniformGame

set_option Elab.async false

section
namespace F5Caps2833.OracleSites
open Address Frames FrameSites PacketLaw
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
abbrev Point := (Active × Fin 258) ⊕ TopSegment
abbrev Packet := Active ⊕ ((Fin 5 ⊕ Unit) ⊕ (Fin 7 ⊕ Unit))
def shape : Packet → Shape
 | .inl _=>.full
 | .inr (.inl (.inl _))=>.full
 | .inr (.inl (.inr _))=>.last44
 | .inr (.inr (.inl _))=>.full
 | .inr (.inr (.inr _))=>.last296

def cell : Point → CellID
 | .inl (a,j)=>.nonTop a.val.1 a.val.2.1 a.val.2.2 j
 | .inr t=>.top t

theorem cell_injective : Function.Injective cell := by
   rintro (⟨a,j⟩|t) (⟨b,k⟩|u) h
   · have h' := CellID.nonTop.inj h
     have eq : a=b := Subtype.ext (Prod.ext h'.1 (Prod.ext h'.2.1 h'.2.2.1))
     rw [eq,h'.2.2.2]
   · contradiction
   · contradiction
   · exact congrArg Sum.inr (CellID.top.inj h)

theorem location_bound (p : Position) (l : Fin 4) : (physical p l).1<2^64 := by
  have a:=p.1.isLt;have b:=p.2.isLt
  fin_cases l <;> by_cases hp : p.1.val<124 <;> simp [physical,flag,loc,deep,afterSize,stride,heightSize,hp] <;> omega
theorem lower_bounds (a : Active) : a.val.2.1<2^64 ∧ a.val.2.2<123 := by
  obtain ⟨⟨p,j⟩,h⟩:=a.property
  rw [←h]
  change (cover p j).2.1<2^64 ∧ (cover p j).2.2<123
  unfold cover
  dsimp only
  have b:=flat_bound p;have t0:=location_bound p 0;have t1:=location_bound p 1;have t2:=location_bound p 2
  have hj:=j.isLt
  by_cases hp : deep p <;> simp only [hp,if_true,if_false] <;> split_ifs <;> simp only <;> omega

theorem word_bounds (x : Point) : (words (cell x)).1<2^64 ∧ (words (cell x)).2<2^64 := by
  rcases x with ⟨a,j⟩|t
  · have hb:=lower_bounds a;have hc:=(code_bound a.val.1).1;have hi:=j.isLt
    change code a.val.1+4096*(258*a.val.2.2+j.val)<2^64 ∧ a.val.2.1<2^64
    omega
  · have ht:=(topBlocks t).isLt
    change 813+4096*(topBlocks t).val<2^64 ∧ 0<2^64
    omega

abbrev Key := Fin (2^128)
abbrev Digest := Fin (2^256)
def payload (s : Key) (x : Point) : Nat := (words (cell x)).1+2^64*(words (cell x)).2+2^128*s.val
def query (s : Key) (x : Point) : ShrincsGolf.Query := ⟨0,BitVec.ofNat 512 (payload s x)⟩

theorem frame_value (s : Key) (x : Point) :
   (query s x).1 = 0 ∧ (query s x).2.toNat = payload s x := by
  have h:=word_bounds x;have k:=s.isLt
  have sz : payload s x<2^512 := by unfold payload;omega
  exact ⟨rfl,by change payload s x % 2^512=payload s x;exact Nat.mod_eq_of_lt sz⟩
theorem query_inj {s t : Key} {x y : Point} (h : query s x=query t y) : s=t ∧ x=y := by
  have e:=congrArg (fun q : ShrincsGolf.Query=>q.2.toNat) h
  rw [(frame_value s x).2,(frame_value t y).2] at e
  have a:=word_bounds x;have b:=word_bounds y;unfold payload at e
  exact ⟨Fin.ext (by omega),cell_injective (frame_injective (Prod.ext (by omega) (by omega)))⟩
def emb (s : Key) : Point ↪ ShrincsGolf.Query := ⟨query s,fun _ _ h=>(query_inj h).2⟩

def regroup : (Point → Digest) ≃ ((p : Packet) → Tape (shape p)) where
 toFun v p := match p with
   | .inl a=>fun j=>v (.inl (a,j))
   | .inr (.inl (.inl g))=>fun j=>v (.inr (.inl (.inl (g,j))))
   | .inr (.inl (.inr ()))=>fun j=>v (.inr (.inl (.inr j)))
   | .inr (.inr (.inl g))=>fun j=>v (.inr (.inr (.inl (g,j))))
   | .inr (.inr (.inr ()))=>fun j=>v (.inr (.inr (.inr j)))
 invFun v p := match p with
   | .inl (a,j)=>v (.inl a) j
   | .inr (.inl (.inl (g,j)))=>v (.inr (.inl (.inl g))) j
   | .inr (.inl (.inr j))=>v (.inr (.inl (.inr ()))) j
   | .inr (.inr (.inl (g,j)))=>v (.inr (.inr (.inl g))) j
   | .inr (.inr (.inr j))=>v (.inr (.inr (.inr ()))) j
 left_inv v := by funext p;rcases p with ⟨_,_⟩|((⟨_,_⟩|_)|(⟨_,_⟩|_)) <;> rfl
 right_inv v := by funext p;rcases p with _|((_|⟨⟩)|(_|⟨⟩)) <;> rfl

abbrev Outside (s : Key) := {q : ShrincsGolf.Query // q ∉ Set.range (emb s)} → Digest
noncomputable def split (s : Key) :
    (ShrincsGolf.Query → Digest) ≃ ((p : Packet) → Fin (2^padding (shape p)) ×
        F5Caps2833.PacketGame.Data (shape p)) × Outside s :=
  (F5Caps2837.PrivateGroup.splitOracle (emb s)).trans
    (Equiv.prodCongr (regroup.trans (Equiv.piCongrRight (fun p=>(tape (shape p)).trans unpack))) (Equiv.refl _))

theorem shared_oracle (s : Key) (h : ShrincsGolf.Query → Digest) :
   (split s).symm (split s h)=h := (split s).symm_apply_apply h
#print axioms frame_value
#print axioms query_inj
#print axioms shared_oracle
end F5Caps2833.OracleSites
end

section
namespace F5Caps2833.Challenge
open Address OracleSites
set_option autoImplicit false
set_option maxHeartbeats 1500000
abbrev Counter := Fin (2^40)
abbrev Child := Fin (2^256)
def firstWord (p : Position) (l : Fin 4) (c : Counter) :=
  36 + 256*l.val + 4096*(physical p l).2 + 16777216*c.val

theorem leaf_bound (p : Position) (l : Fin 4) : (physical p l).2 < 4096 := by
   have h:=p.1.isLt
   fin_cases l <;> simp [physical,heightSize] <;> omega
theorem head_bound (p : Position) (l : Fin 4) (c : Counter) : firstWord p l c < 2^64 := by
   have ll:=l.isLt;have bb:=leaf_bound p l;have cc:=c.isLt
   unfold firstWord;omega

def payload (p : Position) (l : Fin 4) (c : Counter) (child : Child) :=
   firstWord p l c + 2^64*(physical p l).1 + 2^128*child.val
def challenge (p : Position) (l : Fin 4) (c : Counter) (child : Child) : ShrincsGolf.Query :=
   ⟨0,BitVec.ofNat 512 (payload p l c child)⟩

theorem value (p : Position) (l : Fin 4) (c : Counter) (u : Child) :
   (challenge p l c u).2.toNat = payload p l c u := by
   have h:=head_bound p l c;have t:=location_bound p l;have v:=u.isLt
   change payload p l c u % 2^512=_
   apply Nat.mod_eq_of_lt;unfold payload;omega

theorem equal_addresses {p q : Position} {l m : Fin 4} {c d : Counter} {u v : Child} :
  challenge p l c u = challenge q m d v ↔ l=m ∧ c=d ∧ u=v ∧ site p l = site q m := by
  constructor
  · intro eq
    have e:=congrArg (fun z : ShrincsGolf.Query=>z.2.toNat) eq
    rw [value,value] at e
    have hp:=head_bound p l c;have hq:=head_bound q m d;have tp:=location_bound p l;have tq:=location_bound q m
    unfold payload at e
    have eu : u=v := Fin.ext (by omega)
    have et : (physical p l).1=(physical q m).1 := by omega
    have eh : firstWord p l c=firstWord q m d := by omega
    have ll:=l.isLt;have mm:=m.isLt;have bl:=leaf_bound p l;have bm:=leaf_bound q m
    unfold firstWord at eh
    have el : l=m := Fin.ext (by omega)
    have ec : c=d := Fin.ext (by omega)
    have ef : (physical p l).2=(physical q m).2 := by omega
    subst m;exact ⟨rfl,ec,eu,(physical_site p q l).mp (Prod.ext et ef)⟩
  · rintro ⟨rfl,rfl,rfl,eq⟩
    have h := (physical_site p q l).mpr eq
    simp [challenge,payload,firstWord,h]

theorem private_distinct (s : Key) (x : Point) (p : Position) (l : Fin 4) (c : Counter) (u : Child) :
   OracleSites.query s x ≠ challenge p l c u := by
   intro eq
   have e:=congrArg (fun z : ShrincsGolf.Query=>z.2.toNat) eq
   rw [(frame_value s x).2,value] at e
   have privateTag : (FrameSites.words (cell x)).1%256=45 ∨ (FrameSites.words (cell x)).1%256=46 := by
     rcases x with ⟨a,j⟩|t
     · change (FrameSites.code a.val.1+4096*(258*a.val.2.2+j.val))%256=45 ∨ (FrameSites.code a.val.1+4096*(258*a.val.2.2+j.val))%256=46
       have hc : FrameSites.code a.val.1%256=45 ∨ FrameSites.code a.val.1%256=46 := by
         generalize a.val.1=f
         fin_cases f <;> decide
       omega
     · change (813+4096*(Frames.topBlocks t).val)%256=45 ∨ (813+4096*(Frames.topBlocks t).val)%256=46;omega
   unfold OracleSites.payload payload firstWord at e
   omega

#print axioms equal_addresses
#print axioms private_distinct
end F5Caps2833.Challenge
end

section
namespace F5Caps2833.UniformPackets
open F5Caps2833.PacketLaw F5Caps2833.PacketGame F5Caps2837.PrivateGroup
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators Classical

theorem partition (s : Shape) : K s*r^group s+E s=2^highBits s := by
  rw [K,E,Nat.mul_comm (2^highBits s/_),Nat.div_add_mod]

def oneWorld (s : Shape) : Cell s :=
  ((⟨0,by unfold L;positivity⟩,⟨0,by rw [partition];positivity⟩),fun _=>⟨0,by unfold L r;positivity⟩)

def eventAt {I : Type} [DecidableEq I] (σ : I → Shape) (i : I) (P : Cell (σ i) → Prop) :
    {w : (j:I) → Cell (σ j) // P (w i)} ≃
      {x : Cell (σ i) // P x} × ((j : {j:I // j≠i}) → Cell (σ j.val)) := by
  let e := Equiv.piSplitAt i (fun j=>Cell (σ j))
  refine (e.subtypeEquiv (p:=fun w=>P (w i)) (q:=fun v=>P v.1) (fun _=>Iff.rfl)).trans ?_
  exact {toFun:=fun v=>(⟨v.val.1,v.property⟩,v.val.2)
         invFun:=fun v=>⟨(v.1.val,v.2),v.1.property⟩
         left_inv:=fun _=>rfl
         right_inv:=fun _=>rfl}

theorem marginal {I : Type} [Fintype I] [DecidableEq I] (σ : I → Shape) (i : I) :
   Fintype.card {w : (j:I)→Cell (σ j) // ¬observed (w i).1} * 2^highBits (σ i) =
     Fintype.card ((j:I)→Cell (σ j)) * E (σ i) := by
  classical
  have all := Fintype.card_congr (Equiv.piSplitAt i (fun j=>Cell (σ j)))
  have part := Fintype.card_congr (eventAt σ i (fun x=> ¬observed x.1))
  rw [Fintype.card_prod] at all part
  rw [part,all,← partition,Nat.mul_right_comm,exact_single,Nat.mul_right_comm]

noncomputable def avg {X : Type} [Fintype X] (f : X → Bool) : ℚ :=
  (∑ x, if f x then (1:ℚ) else 0)/Fintype.card X

theorem comparison {I : Type} [Fintype I] [DecidableEq I] (σ : I → Shape)
    (zero : (i:I)→Label (σ i)) (test : ((i:I)→Cell (σ i)) → ((i:I)→Label (σ i)) → Bool) :
    avg (fun w=>test w (fun i=>draw (zero i) (w i).1)) ≤
    avg (fun w=>test w (fun i=>assigned (w i))) + ∑ i,(E (σ i):ℚ)/2^highBits (σ i) := by
  classical
  let T : ℚ := Fintype.card ((j:I)→Cell (σ j))
  have tpos : 0<T := by
    change 0<(Fintype.card ((j:I)→Cell (σ j)):ℚ)
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨fun i=>oneWorld (σ i)⟩
  let fee (i:I) : ℚ := (E (σ i):ℚ)/2^highBits (σ i)
  have one (i:I) : (∑ w : (j:I)→Cell (σ j),if observed (w i).1 then (0:ℚ) else 1) ≤ T*fee i := by
    have hc : (Fintype.card {w : (j:I)→Cell (σ j) // ¬observed (w i).1}:ℚ)*2^highBits (σ i) =
       T*E (σ i) := by dsimp only [T];exact_mod_cast marginal σ i
    unfold fee
    rw [←mul_div_assoc]
    apply (le_div_iff₀ (by positivity)).mpr
    convert hc.le using 2
    rw [Fintype.card_subtype,←Finset.sum_boole]
    apply Finset.sum_congr rfl;intro w _
    by_cases h : observed (w i).1 <;> simp [h]
  have h := arbitrary_observer σ (fun _ : (j:I)→Cell (σ j)=>(1:ℚ)) (fun _=>by norm_num)
    id zero (fun o _=>test o) (fun i=>T*fee i) one
  rw [←Finset.mul_sum] at h
  change _ / T ≤ _ / T + ∑ i,fee i
  apply (div_le_iff₀ tpos).mpr
  rw [add_mul,div_mul_cancel₀ _ tpos.ne',mul_comm (∑ _,_)]
  exact h

#print axioms marginal
#print axioms comparison
end F5Caps2833.UniformPackets
end

section
namespace F5Caps2833.PublicOracle
open F5Caps2833.PacketGame F5Caps2833.PacketLaw F5Caps2833.OracleSites F5Caps2833.UniformPackets
open F5Caps2837.PrivateGroup ShrincsGolf OracleComp
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
abbrev Pads := (p : Packet)→Fin (2^padding (shape p))
abbrev FullTable := (p : Packet)→Data (shape p)
abbrev Family := (p : Packet)→Label (shape p)
abbrev Worlds := (p : Packet)→Cell (shape p)

def zero (p : Packet) : Label (shape p) := fun _=>⟨0,by unfold L r;positivity⟩
noncomputable def restore (s : Key) (pad : Pads) (out : Outside s) (tab : FullTable) : ShrincsGolf.Hash :=
    fun q=>⟨(split s).symm (fun p=>(pad p,tab p),out) q⟩

theorem hash_replay (s : Key) (h : ShrincsGolf.Hash) :
  let z := split s (fun q=>(h q).toFin)
  restore s (fun p=>(z.1 p).1) z.2 (fun p=>(z.1 p).2)=h := by
   funext q; change BitVec.ofFin ((split s).symm (split s (fun q=>(h q).toFin)) q)=h q
   rw [Equiv.symm_apply_apply];rfl

def delta (s : Shape) : ℚ := (E s:ℚ)/2^highBits s
noncomputable def invoice : ℚ := (170724950016*123+12:Nat)*delta .full+delta .last44+delta .last296

private theorem cost_sum (f : Shape → ℚ) : (∑ p : Packet,f (shape p)) =
     ((Fintype.card FrameSites.Active:ℚ)+12)*f .full+f .last44+f .last296 := by
   simp [Packet,shape,Fintype.sum_sum_type,nsmul_eq_mul] <;> ring

theorem sum_fee : (∑ p : Packet, delta (shape p)) ≤ invoice := by
  have b : (Fintype.card FrameSites.Active:ℚ)≤(170724950016:ℚ)*123 := by
     exact_mod_cast FrameSites.distinct_lower_bound
  have hn : 0≤delta .full := div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)
  rw [cost_sum]
  unfold invoice
  push_cast
  have b12 : (Fintype.card FrameSites.Active:ℚ)+12 ≤ 20999168851980 := by linarith
  exact add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_right b12 hn) _) _

/-- Every public adaptive program sees the same complete benchmark hash, including queries
at exact private SHA addresses. Label replacement in all actual physical streams costs the
single invoice, with arbitrary fixed key, padding, outside oracle and public/private coins. -/
theorem adaptive_oracle {A : Type} (s : Key) (pad : Pads) (out : Outside s)
  (prog : Family → OracleComp HashSpec A) (success : A → Bool) :
   avg (fun w : Worlds=>success (evalWithAnswerFn (restore s pad out (fun p=>(w p).1))
      (prog (fun p=>draw (zero p) (w p).1)))) ≤
   avg (fun w : Worlds=>success (evalWithAnswerFn (restore s pad out (fun p=>(w p).1))
      (prog (fun p=>assigned (w p))))) + invoice := by
  let test (w:Worlds) (ids:Family) := success (evalWithAnswerFn (restore s pad out (fun p=>(w p).1)) (prog ids))
  exact (comparison shape zero test).trans (add_le_add_right sum_fee _)

#print axioms hash_replay
#print axioms sum_fee
#print axioms adaptive_oracle
end F5Caps2833.PublicOracle
end
