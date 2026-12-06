import ShrincsGolfCandidate.Caps2833.Logical.MaterialOK
import ShrincsGolfCandidate.Caps2833.WireLaws
import ShrincsGolfCandidate.Caps2833.Forest.Root
import ShrincsGolfCandidate.Caps2833.Forest.Opening
import ShrincsGolfCandidate.Caps2833.Forest.PublicOuterFrame
import ShrincsGolfCandidate.Caps2833.Logical.Digits
import ShrincsGolfCandidate.Caps2833.Logical.Count
import ShrincsGolfCandidate.Caps2833.Forest.Properties

set_option Elab.async false

section

namespace ShrincsGolfCandidate.Caps2833.Logical
open ShrincsGolf F5Caps2833
set_option autoImplicit false
set_option maxHeartbeats 1500000

structure ForestFacts (h : Hash) (msg : Message) (f : Forest.Signed) : Prop where
 decoded : Forest.decode (h (Forest.hmsgQuery f.salt msg)) = some f.decode
 root : Forest.verify h f.decode f.openings=f.claim
 route : f.decode.route=Logical.route f.decode.position
 salt : f.salt < ChainSize
 nodes : ∀j, f.openings j < (if j.val<50 then ChainSize else MerkleSize)

private theorem ht_replay (h : Hash) (sk : SecretKey) (f : Forest.Signed) (t : HT)
    (ok : htSign h sk f.decode.position f.claim=some t) (agree : f.decode.route=route f.decode.position) :
  htNodes f.decode.route (material f.decode.route f.salt f.openings t) = t := by
  have passed (l : Fin 4) := all_openingsOK h sk f.decode.position f.claim t ok l
  have same (l : Fin 4) := layer_replay f.decode.route f.salt f.openings t l
          (by rw [agree];exact (passed l).chains) (by rw [agree];exact (passed l).outer)
  unfold htNodes
  rw [same 0,same 1,same 2,same 3]
  rfl

private theorem acceptance (h : Hash) (pk : PublicKey) (msg : Message) (raw : Bytes 2833)
    (salt : Nat) (d : Forest.Decoded) (m : Wire.Material) (root : Dig)
    (hs : Wire.saltOf raw=some salt) (hd : Forest.decode (h (Forest.hmsgQuery salt msg))=some d)
    (hm : Wire.decode d.route raw=some m)
    (ht : htVerify h d.position (Forest.verify h d (forestNodes d.route m)) (htNodes d.route m)=some root)
    (hp : BitVec.ofNat 128 (project 112 root)=pk) : verify h pk msg raw=true := by
   simp only [verify,check,hs,hd,hm,ht,Bind.bind,Option.bind,Pure.pure,hp,BEq.rfl,Option.getD_some]

theorem signed_material_verifies (h : Hash) (sk : SecretKey) (msg : Message) (f : Forest.Signed)
    (facts : ForestFacts h msg f) (t : HT) (ok : htSign h sk f.decode.position f.claim=some t) :
  verify h (keygen h sk) msg (Wire.encode f.decode.route (material f.decode.route f.salt f.openings t))=true := by
  let r:=f.decode.route
  let m:=material r f.salt f.openings t
  have valid : Wire.Valid r m := material_valid h sk f.decode.position r facts.route f.salt facts.salt
      f.openings facts.nodes f.claim t ok
  have salt : Wire.saltOf (Wire.encode r m)=some f.salt := Wire.saltOf_encode valid
  have dec : Wire.decode r (Wire.encode r m)=some m := Wire.decode_encode valid
  have nodes : forestNodes r m=f.openings := forest_replay ..
  have hypertree : htNodes r m=t := ht_replay h sk f t ok facts.route
  apply acceptance h (keygen h sk) msg (Wire.encode r m) f.salt f.decode m (treeRoot h sk false 3 0) salt facts.decoded dec
  · change htVerify h f.decode.position (Forest.verify h f.decode (forestNodes r m)) (htNodes r m)=_
    rw [nodes,facts.root,hypertree]
    exact ht_honest _ _ _ _ _ ok
  · rfl

theorem honest_if_forest (h : Hash) (sk : SecretKey) (msg : Message) (raw : Bytes 2833)
   (ok : sign h sk msg=some raw)
   (forest : ∀f, Forest.sign h sk msg=some f → ForestFacts h msg f) :
  verify h (keygen h sk) msg raw=true := by
  cases hit : Forest.sign h sk msg with
  | none=>simp [sign,hit] at ok
  | some f=>
    cases ht : htSign h sk f.decode.position f.claim with
    | none=>simp [sign,hit,ht] at ok
    | some t=>
      simp [sign,hit,ht] at ok;subst raw
      exact signed_material_verifies h sk msg f (forest f hit) t ht

#print axioms signed_material_verifies
#print axioms honest_if_forest
end ShrincsGolfCandidate.Caps2833.Logical
end

section

namespace ShrincsGolfCandidate.Caps2833.Logical
open ShrincsGolf
set_option autoImplicit false
set_option maxHeartbeats 450000

theorem forest_facts (h : Hash) (sk : SecretKey) (msg : Message) (f : Forest.Signed)
   (signed : Forest.sign h sk msg=some f)
   (opened : Forest.verify h f.decode f.openings=Forest.rootAt h sk f.decode.position) :
 ForestFacts h msg f := by
   refine ⟨Forest.sign_hmsg _ _ _ _ signed, opened.trans (Forest.sign_root _ _ _ _ signed).symm,
     Forest.sign_route _ _ _ _ signed, Forest.sign_salt _ _ _ _ signed,?_⟩
   intro i
   have b:=Forest.sign_opening _ _ _ _ signed i
   by_cases e : i.val<50
   · rw [if_pos e] at b ⊢
     exact lt_of_lt_of_eq b (by decide +kernel : 2*36079*2^112=ChainSize)
   · rw [if_neg e] at b ⊢
     exact lt_of_lt_of_eq b (by decide +kernel : 1*36079*2^112=MerkleSize)

theorem honest_of_paths (h : Hash) (sk : SecretKey) (msg : Message) (raw : Bytes 2833)
   (ok : sign h sk msg=some raw)
   (paths : ∀f, Forest.sign h sk msg=some f → Forest.verify h f.decode f.openings=Forest.rootAt h sk f.decode.position) :
 verify h (keygen h sk) msg raw=true :=
 honest_if_forest h sk msg raw ok (fun f found=>forest_facts h sk msg f found (paths f found))

#print axioms honest_of_paths
end ShrincsGolfCandidate.Caps2833.Logical
end

section

namespace ShrincsGolfCandidate.Caps2833.Logical
open ShrincsGolf
set_option autoImplicit false

theorem sign_verifies (h : Hash) (sk : SecretKey) (msg : Message) (raw : Bytes 2833)
    (ok : sign h sk msg=some raw) : verify h (keygen h sk) msg raw=true :=
  honest_of_paths h sk msg raw ok fun f found=>
    (Forest.sign_verify h sk msg f found).trans (Forest.sign_root h sk msg f found)

#print axioms sign_verifies
end ShrincsGolfCandidate.Caps2833.Logical
end

section

namespace ShrincsGolfCandidate.Caps2833.Logical
open ShrincsGolf F5Caps2833
set_option autoImplicit false

theorem material_valid_of_openings (p : Position) (r : Bool) (hr : r = route p)
    (salt : Nat) (saltB : salt < ChainSize)
    (f : Fin (52 + r.toNat) → Nat) (hf : ∀ i, f i < if i.val < 50 then ChainSize else MerkleSize)
    (t : HT) (hs : ∀ l : Fin 4, OpeningOK (route p) l (t.atLayer l.val))
    (budget : coarse p 0 t.o0 + coarse p 1 t.o1 + coarse p 2 t.o2 + coarse p 3 t.o3 ≤ 182) :
    Wire.Valid r (material r salt f t) := by
  refine ⟨nodes_valid p r hr salt f hf t hs, ?_, saltB, budget_sum r salt f t p hr budget⟩
  intro i
  have bound := (hs (reverseFour i)).quotBound
  rw [← hr] at bound
  exact bound.trans_eq (q_cap r i)

#print axioms material_valid_of_openings
end ShrincsGolfCandidate.Caps2833.Logical
end

section

namespace ShrincsGolfCandidate.Caps2833.Logical
open ShrincsGolf F5Caps2833
set_option autoImplicit false
set_option maxHeartbeats 2500000

/-- WOTS addresses used by distinct messages can coincide. The encoded target is
then stored in the same leaf's first sibling, and all signed lower roots also agree. -/
theorem site_route {p q : Position} {l : Fin 4} (eq : Address.site p l=Address.site q l) : route p=route q := by
  have t : p.1.val=q.1.val:=congrArg Prod.fst eq
  simp [route,t]

theorem site_auth (h : Hash) (s : StartFn) {p q : Position} {l : Fin 4}
    (eq : Address.site p l=Address.site q l) : authWith h s p l=authWith h s q l := by
  have t : p.1.val=q.1.val:=congrArg Prod.fst eq
  have phys:=(Address.physical_site _ _ _).mpr eq
  have tree : treeId p l=treeId q l := congrArg Prod.fst phys
  have leaf : leafId p l=leafId q l := congrArg Prod.snd phys
  simp only [authWith,pathIndex,firstLevel,site_route eq,tree,leaf,t]

def previous : Fin 4 → Fin 4 := fun l=>⟨l.val-1,by omega⟩

theorem site_lower_tree {p q : Position} {l : Fin 4} (ne : l.val≠0)
    (eq : Address.site p l=Address.site q l) : treeId p (previous l)=treeId q (previous l) := by
  have top : p.1.val=q.1.val:=congrArg Prod.fst eq
  have loc : p.2.val/Address.stride l=q.2.val/Address.stride l:=congrArg Prod.snd eq
  have b:=p.2.isLt;have c:=q.2.isLt
  fin_cases l <;> simp [previous,treeId,Address.physical,Address.flag,Address.loc,Address.deep,Address.afterSize,
      Address.heightSize,Address.stride,top] at * <;> split_ifs <;> omega

theorem site_bottom {p q : Position} (eq : Address.site p 0=Address.site q 0) : p=q := by
  apply Prod.ext
  · exact Fin.ext (congrArg Prod.fst eq)
  · apply Fin.ext;simpa [Address.site,Address.stride] using congrArg Prod.snd eq

def canonicalChild (h : Hash) (s : StartFn) (forest : Position → Dig) (p : Position) (l : Fin 4) : Dig :=
 if l.val=0 then forest p else rootAt h s p (previous l)

theorem site_child (h : Hash) (s : StartFn) (forest : Position→Dig) {p q : Position} {l : Fin 4}
    (eq : Address.site p l=Address.site q l) : canonicalChild h s forest p l=canonicalChild h s forest q l := by
  by_cases zero : l.val=0
  · have el : l=0:=Fin.ext zero
    subst l;rw [site_bottom eq]
  · simp only [canonicalChild,zero,if_false,rootAt,site_route eq,site_lower_tree zero eq]

#print axioms site_auth
#print axioms site_child
end ShrincsGolfCandidate.Caps2833.Logical
end

section

namespace ShrincsGolfCandidate.Caps2833.Logical
open ShrincsGolf F5Caps2833
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- The non-grinding part of a global oracle: every tag except H_MSG and WOTS challenges. -/
def tag (q : Query) := q.2.toNat%256
def offAgree (a b : Hash) : Prop := ∀q,tag q≠3→tag q≠36→a q=b q

private theorem tag_words (n : Nat) (head : Nat) (rest : List Nat) :
  tag ⟨n, BitVec.ofNat (8*(64*(n+1))) (packWords (head::rest))⟩=head%256 := by
  change ((head%2^64+2^64*packWords rest)%2^(8*(64*(n+1))))%256=head%256
  have p : 256 ∣ 2^(8*(64*(n+1))) := by
    change 2^8 ∣ 2^(8*(64*(n+1)));exact pow_dvd_pow _ (by omega)
  rw [Nat.mod_mod_of_dvd _ p];omega

theorem ordinary_tags (l lf tree c j x y : Nat) (ends : List Nat) :
  tag (chainQuery l lf tree c j x)=24 ∧ tag (leafQuery l lf tree ends)=28 ∧ tag (mergeQuery l j c tree x y)=32 := by
  refine ⟨?_,?_,?_⟩
  · unfold chainQuery oneBlock;rw [tag_words];omega
  · unfold leafQuery;rw [tag_words];omega
  · unfold mergeQuery oneBlock;rw [tag_words];omega

theorem private_tag (sk : SecretKey) (l tree block : Nat) : tag (privateQuery sk 45 l tree block)=45 := by
  change (((45+256*l+4096*block)%2^64+2^64*(tree%2^64)+2^128*(sk.toNat%2^128))%2^512)%256=45
  omega

theorem start_agrees (a b : Hash) (ok : offAgree a b) (sk : SecretKey) : start a sk=start b sk := by
  funext r l tree lf c
  have eq (j : Nat) : a (privateQuery sk 45 l tree j)=b (privateQuery sk 45 l tree j) := by
    apply ok <;> rw [private_tag] <;> decide
  simp only [start,eq]

theorem step_agrees (a b : Hash) (ok : offAgree a b) : step a=step b := by
  funext l tree lf c j x
  unfold step chainValue;apply congrArg (project 113);apply ok
  all_goals rw [(ordinary_tags l lf tree c j x 0 []).1] <;> decide

theorem leaf_agrees (a b : Hash) (ok : offAgree a b) (s : StartFn) : leafFull a s=leafFull b s := by
  funext r l tree lf
  unfold leafFull endpoints
  rw [step_agrees a b ok]
  apply ok
  all_goals rw [(ordinary_tags l lf tree 0 0 0 0 _).2.1] <;> decide

theorem merge_agrees (a b : Hash) (ok : offAgree a b) : merge a=merge b := by
  funext l tree level i left right
  apply ok
  all_goals rw [(ordinary_tags l 0 tree i level left right []).2.2] <;> decide

theorem trees_agree (a b : Hash) (ok : offAgree a b) (s : StartFn) : treeRow a s=treeRow b s := by
  funext r l tree;unfold treeRow;rw [leaf_agrees a b ok s,merge_agrees a b ok]

theorem auth_agrees (a b : Hash) (ok : offAgree a b) (sk : SecretKey) (p : Position) (l : Fin 4) :
  authWith a (start a sk) p l=authWith b (start b sk) p l := by
  unfold authWith;rw [start_agrees a b ok sk,trees_agree a b ok (start b sk)]

theorem root_agrees (a b : Hash) (ok : offAgree a b) (sk : SecretKey) (p : Position) (l : Fin 4) :
  rootAt a (start a sk) p l=rootAt b (start b sk) p l := by
  unfold rootAt treeRootWith;rw [start_agrees a b ok sk,trees_agree a b ok (start b sk)]

#print axioms auth_agrees
#print axioms root_agrees
end ShrincsGolfCandidate.Caps2833.Logical
end

section

namespace ShrincsGolfCandidate.Caps2833.Logical
open ShrincsGolf F5Caps2833
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- The signer may choose to stop earlier when it exhausts the shared coarse budget.
This bound pessimistically charges the full independent search at each later layer. -/
def wotsReads (h : Hash) (sk : SecretKey) (p : Position) (l : Fin 4) (child : Dig) : Nat :=
  match signOpening h (start h sk) p l child with
  | none => (params (route p) l.val).block*183
  | some o => o.counter+1

/-- An empty salt-search result still pays the salt derivation and the full 2^25 unsuccessful reads. -/
def signUpper (h : Hash) (sk : SecretKey) (msg : Message) : Nat :=
  match Forest.sign h sk msg with
  | none=>1+2^25
  | some f=>
    let p:=f.decode.position
    let seeds:=start h sk
    Count.fixed (route p)+f.trials+wotsReads h sk p 0 f.claim+
     wotsReads h sk p 1 (rootAt h seeds p 0)+wotsReads h sk p 2 (rootAt h seeds p 1)+
     wotsReads h sk p 3 (rootAt h seeds p 2)

def selected (h : Hash) (p : Position) (l : Fin 4) (child : Dig) (target c : Nat) : Option Nat :=
  match answerAt h p l child c with
  | some (carry,_)=>if carry=target then some c else none
  | none=>none

theorem first_map {A B : Type} (f : A→B) (g : Nat→Option A) (n i : Nat) :
  (firstSome g n i).map f=firstSome (fun j=>(g j).map f) n i := by
  induction n generalizing i with
  | zero=>rfl
  | succ n ih=>cases val : g i <;> simp [firstSome,val,ih]

theorem actual_attempt (h : Hash) (s : StartFn) (p : Position) (l : Fin 4) (child : Dig) (a : Nat) (xs : List Nat)
  (au : authWith h s p l=a::xs) :
    (signOpening h s p l child).map Opening.counter =
       firstSome (selected h p l child (a%(params (route p) l.val).divisor)) ((params (route p) l.val).block*183) 0 := by
  simp only [signOpening,au,first_map]
  congr 1;funext c
  cases val : answerAt h p l child c with
  | none=>simp [atCounter,selected,val]
  | some v=>rcases v with ⟨carry,rank⟩;by_cases eq : carry=a%(params (route p) l.val).divisor <;> simp [atCounter,selected,val,eq]

theorem counter_upper (h : Hash) (s : StartFn) (p : Position) (l : Fin 4) (child : Dig) (o : Opening)
   (ok : signOpening h s p l child=some o) : o.counter<(params (route p) l.val).block*183 := by
  cases au : authWith h s p l with
  | nil=>simp [signOpening,au] at ok
  | cons a xs=>
    have e:=actual_attempt h s p l child a xs au;rw [ok] at e
    obtain ⟨c,_,b,step,_⟩:=firstSome_hit _ _ _ e.symm
    cases hit : answerAt h p l child c with
    | none=>simp [selected,hit] at step
    | some v=>rcases v with ⟨t,r⟩;by_cases eq : t=a%(params (route p) l.val).divisor <;> simp [selected,hit,eq] at step
              subst c;simpa using b

#print axioms actual_attempt
#print axioms counter_upper
end ShrincsGolfCandidate.Caps2833.Logical
end

section

namespace ShrincsGolfCandidate.Caps2833.Logical.CoarseLaw
open ShrincsGolf
set_option autoImplicit false
set_option maxHeartbeats 1500000

def misses (p : Position) (l : Fin 4) (x : Option Opening) : Nat :=
 (x.map (coarse p l)).getD 183

def row (h : Hash) (s : StartFn) (p : Position) (forest : Dig) : Fin 4 → Option Opening :=
 ![signOpening h s p 0 forest,signOpening h s p 1 (rootAt h s p 0),
    signOpening h s p 2 (rootAt h s p 1),signOpening h s p 3 (rootAt h s p 2)]

def late (h : Hash) (s : StartFn) (p : Position) (forest : Dig) : Prop :=
 182 < ∑l : Fin 4, misses p l (row h s p forest l)

theorem exact (h : Hash) (s : StartFn) (p : Position) (child : Dig) :
 htSignWith h s p child=none ↔ late h s p child := by
   constructor
   · intro no
     by_contra ng
     let v:=row h s p child
     have b : misses p 0 (v 0)+misses p 1 (v 1)+misses p 2 (v 2)+misses p 3 (v 3)≤182 := by
       simpa only [late,Fin.sum_univ_four,not_lt] using ng
     have present (l : Fin 4) : ∃o,v l=some o := by
       have single : misses p l (v l)≤∑i:Fin 4,misses p i (v i) :=
          Finset.single_le_sum (fun i (_ : i∈(Finset.univ:Finset (Fin 4)))=>Nat.zero_le (misses p i (v i))) (Finset.mem_univ l)
       rw [Fin.sum_univ_four] at single
       have within := single.trans b
       cases h:v l with
       | some x=>exact ⟨x,rfl⟩
       | none=>rw [h] at within;change 183≤182 at within;omega
     obtain ⟨a,ha⟩:=present 0
     obtain ⟨e,he⟩:=present 1
     obtain ⟨c,hc⟩:=present 2
     obtain ⟨d,hd⟩:=present 3
     simp only [ha,he,hc,hd,misses,Option.map_some,Option.getD_some] at b
     change signOpening h s p 0 child=some a at ha
     change signOpening h s p 1 (rootAt h s p 0)=some e at he
     change signOpening h s p 2 (rootAt h s p 1)=some c at hc
     change signOpening h s p 3 (rootAt h s p 2)=some d at hd
     have p0:¬182<0+coarse p 0 a:=by omega
     have p1:¬182<coarse p 0 a+coarse p 1 e:=by omega
     have p2:¬182<coarse p 0 a+coarse p 1 e+coarse p 2 c:=by omega
     have p3:¬182<coarse p 0 a+coarse p 1 e+coarse p 2 c+coarse p 3 d:=by omega
     simp [htSignWith,capOpening,ha,he,hc,hd,p0,p1,p2,p3,show ¬182<coarse p 0 a by omega] at no
   · intro b
     cases hit:htSignWith h s p child with
     | none=>rfl
     | some t=>
       have hits:=htSign_hits h s p child t hit
       have b':=hits.budget
       simp only [late,Fin.sum_univ_four,row,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
         Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,misses,hits.hit0,hits.hit1,hits.hit2,hits.hit3,
         Option.map_some,Option.getD_some] at b
       omega

theorem bad_message (h : Hash) (sk : SecretKey) (root : Position→Dig)
   (claim : ∀m f,Forest.sign h sk m=some f→f.claim=root f.decode.position) :
  (∃m : Message,sign h sk m=none) →
   (∃m : Message,Forest.sign h sk m=none) ∨ ∃p : Position,late h (start h sk) p (root p) := by
   rintro ⟨m,err⟩
   cases seen:Forest.sign h sk m with
   | none=>exact Or.inl ⟨m,seen⟩
   | some f=>
     right;refine ⟨f.decode.position,?_⟩
     rw [←claim m f seen,←exact]
     cases got:htSign h sk f.decode.position f.claim with
     | none=>exact got
     | some t=>simp [sign,seen,got] at err

#print axioms exact
#print axioms bad_message
end ShrincsGolfCandidate.Caps2833.Logical.CoarseLaw
end
