import ShrincsGolfCandidate.Caps2833.Logical.GateMass
import ShrincsGolfCandidate.Caps2833.WotsRank.Unrank
import ShrincsGolfCandidate.Caps2833.Logical.Path
import ShrincsGolfCandidate.Caps2833.Wire
import ShrincsGolfCandidate.Caps2833.Forest.Decode

set_option Elab.async false

section

namespace ShrincsGolfCandidate.Caps2833.Logical
open WotsRank
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem search_le (p : Nat→Nat) (r fuel lo hi : Nat) (ord : lo≤hi) : search p r fuel lo hi ≤ hi := by
  induction fuel generalizing lo hi with
  | zero=> simpa [search] using ord
  | succ k ih=>
    unfold search
    split
    · rename_i h
      dsimp only
      split
      · exact ih _ _ (by omega)
      · exact (ih _ _ (by omega)).trans (by omega)
    · exact ord

theorem unrank_bound (fuel : Nat) (caps : List Nat) (weight rank i : Nat) :
  ((unrank fuel caps weight rank)[i]?).getD 0 ≤ (caps[i]?).getD 0 := by
  induction caps generalizing i weight rank with
  | nil=>simp [unrank]
  | cons c cs ih=>
    cases i with
    | zero=>simp only [unrank,List.getElem?_cons_zero,Option.getD_some]
            exact (search_le _ _ _ _ _ (Nat.zero_le _)).trans (Nat.min_le_left _ _)
    | succ i=>simp only [unrank,List.getElem?_cons_succ];exact ih _ _ _

def digits (s : Layer) (rank i : Nat) := ((unrank 7 s.caps s.weight rank)[i]?).getD 0

theorem caps_array (s : Layer) (i : Nat) (small : s.large≤s.len) (hi : i<s.len) :
   (s.caps[i]?).getD 0=s.cap i := by
  by_cases hb:i<s.large
  · simp [Layer.caps,Layer.cap,hb,List.getElem?_append,List.length_replicate]
  · simp [Layer.caps,Layer.cap,hb,List.getElem?_append,List.length_replicate,show i-s.large<s.len-s.large by omega]

theorem digits_le (r : Bool) (l : Fin 4) (rank : Nat) (i : Fin (params r l.val).len) :
  digits (params r l.val) rank i.val ≤ (params r l.val).cap i.val := by
  have sm := (layerFacts r l).2.2.2.2.1
  exact (unrank_bound 7 _ _ _ _).trans_eq (caps_array _ _ sm i.isLt)

#print axioms digits_le
end ShrincsGolfCandidate.Caps2833.Logical
end

section

namespace ShrincsGolfCandidate.Caps2833.Logical
open ShrincsGolf F5Caps2833
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- Carry/rank split, including rejection of zero and the excess high interval. -/
def readRank (s : Layer) (v : Nat) : Option (Nat × Nat) :=
  if v=0 ∨ s.words*s.divisor<v then none else some ((v-1)/s.words,(v-1)%s.words)

def answerAt (h : Hash) (p : Position) (l : Fin 4) (child : Dig) (c : Nat) :=
  readRank (params (route p) l.val) (project 112 (h (digestQuery l.val (leafId p l) (treeId p l) c child)))

def continueEnds (h : Hash) (r : Bool) (l tree lf rank : Nat) (opened : List Nat) : List Nat :=
  let s:=params r l
  List.ofFn (fun c : Fin s.len=>
    let d:=digits s rank c.val
    HonestLayer.chain (step h l tree lf c.val) d (s.cap c.val-d) ((opened[c.val]?).getD 0))

theorem continue_honest (h : Hash) (seeds : StartFn) (r : Bool) (l : Fin 4) (tree lf rank : Nat) :
  let s:=params r l.val
  continueEnds h r l.val tree lf rank (endpoints h seeds r l.val tree lf (digits s rank)) =
  endpoints h seeds r l.val tree lf s.cap := by
  dsimp only
  unfold continueEnds endpoints
  apply congrArg List.ofFn
  funext c
  have ar:=HonestLayer.chain_append (step h l.val tree lf c.val)
      (digits (params r l.val) rank c.val)
      ((params r l.val).cap c.val-digits (params r l.val) rank c.val) 0 (seeds r l.val tree lf c.val)
  simpa [List.getElem?_ofFn,c.isLt,Nat.add_sub_of_le (digits_le r l rank c)] using ar

def verifyOpening (h : Hash) (p : Position) (l : Fin 4) (child : Dig) (o : Opening) : Option Dig := do
  let (carry,rank) ← answerAt h p l child o.counter
  let r:=route p
  let z:=params r l.val
  let sib:=o.quotient*z.divisor+carry
  if sib≥MerkleSize then return ← none
  let lf:=leafId p l
  let tree:=treeId p l
  let leaf:=h (leafQuery l.val lf tree (continueEnds h r l.val tree lf rank o.chains))
  return climbWire (merge h l.val tree) (sib::o.outer) (firstLevel p l) (pathIndex p l) leaf

def atCounter (h : Hash) (seeds : StartFn) (p : Position) (l : Fin 4) (child : Dig)
  (a : Nat) (outer : List Nat) (c : Nat) : Option Opening := do
  let (carry,rank) ← answerAt h p l child c
  let r:=route p
  let s:=params r l.val
  if carry ≠ a%s.divisor then return ← none
  return ⟨c,a/s.divisor,endpoints h seeds r l.val (treeId p l) (leafId p l) (digits s rank),outer⟩

/-- Searches ascending counter values. On every returned value it preserves the
actual cell and the fact that all preceding cells rejected. -/
def firstSome {α : Type} (tryAt : Nat → Option α) : Nat → Nat → Option α
 | 0,_=>none
 | fuel+1,start=> match tryAt start with | some a=>some a | none=>firstSome tryAt fuel (start+1)

theorem firstSome_hit {α : Type} (test : Nat→Option α) (fuel start : Nat) {a : α}
    (ok : firstSome test fuel start=some a) : ∃ c,start≤c ∧ c<start+fuel ∧ test c=some a ∧
       ∀ k,start≤k→k<c→test k=none := by
  induction fuel generalizing start with
  | zero=>simp [firstSome] at ok
  | succ n ih=>
    cases first : test start with
    | some x=>simp [firstSome,first] at ok;subst x;exact ⟨start,by omega,by omega,first,by omega⟩
    | none=>
      simp only [firstSome,first] at ok
      obtain ⟨c,hc,hn,atc,earlier⟩:=ih (start+1) ok
      exact ⟨c,by omega,by omega,atc,fun k hk hj=>by by_cases eq:k=start;simpa [eq] using first;exact earlier k (by omega) hj⟩

def signOpening (h : Hash) (seeds : StartFn) (p : Position) (l : Fin 4) (child : Dig) : Option Opening :=
  match authWith h seeds p l with
  | []=>none
  | a::xs=>firstSome (atCounter h seeds p l child a xs) ((params (route p) l.val).block*183) 0

theorem first_sibling_bound (h : Hash) (s : StartFn) (p : Position) (l : Fin 4) (a : Nat) (xs : List Nat)
  (eq : authWith h s p l = a::xs) : a<MerkleSize := by
  unfold authWith at eq
  generalize (params (route p) l.val).height=k at eq
  cases k with
  | zero=>simp [siblings] at eq
  | succ k=>simp only [siblings,List.cons.injEq] at eq;rw [←eq.1];exact project_lt _ _

theorem atCounter_honest (h : Hash) (seeds : StartFn) (p : Position) (l : Fin 4) (child : Dig)
    (a : Nat) (outer : List Nat) (c : Nat) (o : Opening)
    (ha : authWith h seeds p l=a::outer) (eq : atCounter h seeds p l child a outer c=some o) :
    verifyOpening h p l child o=some (treeRootWith h seeds (route p) l.val (treeId p l)) := by
  cases hit : answerAt h p l child c with
  | none=>simp [atCounter,hit] at eq
  | some v=>
    obtain ⟨carry,rank⟩:=v
    by_cases same : carry=a%(params (route p) l.val).divisor
    · simp [atCounter,hit,same] at eq;subst o
      have hm : a/(params (route p) l.val).divisor*(params (route p) l.val).divisor+carry=a := by
        rw [same,Nat.mul_comm (a/_),Nat.div_add_mod]
      have hb:=first_sibling_bound h seeds p l a outer ha
      simp [verifyOpening,hit,hm,not_le.mpr hb,←ha]
      rw [continue_honest h seeds (route p) l (treeId p l) (leafId p l) rank,leafCanonical h seeds p l,authenticated h seeds p l]
    · simp [atCounter,hit,same] at eq

theorem opening_honest (h : Hash) (seeds : StartFn) (p : Position) (l : Fin 4) (child : Dig) (o : Opening)
    (ok : signOpening h seeds p l child=some o) :
    verifyOpening h p l child o=some (treeRootWith h seeds (route p) l.val (treeId p l)) := by
  cases au : authWith h seeds p l with
  | nil=>simp [signOpening,au] at ok
  | cons a xs=>
    simp only [signOpening,au] at ok
    obtain ⟨c,_,_,found,_⟩:=firstSome_hit _ _ _ ok
    exact atCounter_honest h seeds p l child a xs c o au found

#print axioms opening_honest
end ShrincsGolfCandidate.Caps2833.Logical
end

section

namespace ShrincsGolfCandidate.Caps2833.Logical
open ShrincsGolf
set_option autoImplicit false
set_option maxHeartbeats 1500000

structure HT where
  o0 : Opening
  o1 : Opening
  o2 : Opening
  o3 : Opening
 deriving Repr,DecidableEq

def HT.atLayer (s : HT) (l : Nat) := match l with
 | 0=>s.o0 | 1=>s.o1 | 2=>s.o2 | _=>s.o3

def coarse (p : Position) (l : Fin 4) (x : Opening) := x.counter/(params (route p) l.val).block

def capOpening (p : Position) (l : Fin 4) (used : Nat) (o : Option Opening) : Option Opening := do
 let x ← o
 if 182 < used+coarse p l x then none else some x

def rootAt (h : Hash) (s : StartFn) (p : Position) (l : Fin 4) := treeRootWith h s (route p) l.val (treeId p l)

def htSignWith (h : Hash) (s : StartFn) (p : Position) (forest : Dig) : Option HT := do
 let a ← capOpening p 0 0 (signOpening h s p 0 forest)
 let x:=coarse p 0 a
 let b ← capOpening p 1 x (signOpening h s p 1 (rootAt h s p 0))
 let y:=x+coarse p 1 b
 let c ← capOpening p 2 y (signOpening h s p 2 (rootAt h s p 1))
 let z:=y+coarse p 2 c
 let d ← capOpening p 3 z (signOpening h s p 3 (rootAt h s p 2))
 return ⟨a,b,c,d⟩

def htSign (h : Hash) (sk : SecretKey) (p : Position) (forest : Dig) :=
  htSignWith h (start h sk) p forest

def htVerify (h : Hash) (p : Position) (child : Dig) (s : HT) : Option Dig := do
 let a ← verifyOpening h p 0 child s.o0
 let b ← verifyOpening h p 1 a s.o1
 let c ← verifyOpening h p 2 b s.o2
 verifyOpening h p 3 c s.o3

theorem cap_hit (p : Position) (l : Fin 4) (used : Nat) (o : Option Opening) {a : Opening}
  (ok : capOpening p l used o=some a) : o=some a ∧ used+coarse p l a≤182 := by
  cases o with
  | none=>simp [capOpening] at ok
  | some x=>
    by_cases too : 182<used+coarse p l x
    · simp [capOpening,too] at ok
    · simp [capOpening,too] at ok;subst x;exact ⟨rfl,by omega⟩

structure HonestHT (h : Hash) (s : StartFn) (p : Position) (child : Dig) (t : HT) : Prop where
 hit0 : signOpening h s p 0 child=some t.o0
 hit1 : signOpening h s p 1 (rootAt h s p 0)=some t.o1
 hit2 : signOpening h s p 2 (rootAt h s p 1)=some t.o2
 hit3 : signOpening h s p 3 (rootAt h s p 2)=some t.o3
 budget : coarse p 0 t.o0+coarse p 1 t.o1+coarse p 2 t.o2+coarse p 3 t.o3≤182

theorem htSign_hits (h : Hash) (s : StartFn) (p : Position) (child : Dig) (t : HT)
   (ok : htSignWith h s p child=some t) : HonestHT h s p child t := by
  cases ha : capOpening p 0 0 (signOpening h s p 0 child) with
  | none => simp [htSignWith,ha] at ok
  | some a =>
   cases hb : capOpening p 1 (coarse p 0 a) (signOpening h s p 1 (rootAt h s p 0)) with
   | none => simp [htSignWith,ha,hb] at ok
   | some b =>
    cases hc : capOpening p 2 (coarse p 0 a+coarse p 1 b) (signOpening h s p 2 (rootAt h s p 1)) with
    | none => simp [htSignWith,ha,hb,hc] at ok
    | some c =>
     cases hd : capOpening p 3 (coarse p 0 a+coarse p 1 b+coarse p 2 c) (signOpening h s p 3 (rootAt h s p 2)) with
     | none => simp [htSignWith,ha,hb,hc,hd] at ok
     | some d =>
      simp [htSignWith,ha,hb,hc,hd] at ok
      subst t
      exact ⟨(cap_hit _ _ _ _ ha).1,(cap_hit _ _ _ _ hb).1,(cap_hit _ _ _ _ hc).1,
         (cap_hit _ _ _ _ hd).1,(cap_hit _ _ _ _ hd).2⟩

theorem ht_honest (h : Hash) (sk : SecretKey) (p : Position) (child : Dig) (t : HT)
    (ok : htSign h sk p child=some t) :
    htVerify h p child t=some (treeRoot h sk false 3 0) := by
  obtain ⟨a,b,c,d,_⟩:=htSign_hits h (start h sk) p child t ok
  have a':=opening_honest _ _ _ _ _ _ a
  have b':=opening_honest _ _ _ _ _ _ b
  have c':=opening_honest _ _ _ _ _ _ c
  have d':=opening_honest _ _ _ _ _ _ d
  change _=some (rootAt h (start h sk) p 0) at a'
  change _=some (rootAt h (start h sk) p 1) at b'
  change _=some (rootAt h (start h sk) p 2) at c'
  have exactTop : (treeRootWith h (start h sk) (route p) 3 (treeId p 3)) = treeRoot h sk false 3 0 :=
     top_shared h (start h sk) (route p)
  simp [htVerify,a',b',c',d',exactTop]

#print axioms htSign_hits
#print axioms ht_honest
end ShrincsGolfCandidate.Caps2833.Logical
end

section

namespace ShrincsGolfCandidate.Caps2833.Logical
open ShrincsGolf F5Caps2833
set_option autoImplicit false
set_option maxHeartbeats 1300000

inductive Segment | forest (i : Nat) | chain (l i : Nat) | outer (l i : Nat) deriving DecidableEq,Repr

def chainBase (r : Bool) : Nat → Nat
 | 0=>0 | 1=>if r then 23 else 22 | 2=>if r then 45 else 44 | _=>if r then 66 else 65

def outerBase : Nat → Nat | 0=>0 | 1=>9 | 2=>18 | _=>26

def locate (r : Bool) (i : Nat) : Segment :=
 if i<50 then .forest i
 else if i<136 then
   let k:=i-50
   let l:=if k<chainBase r 1 then 0 else if k<chainBase r 2 then 1 else if k<chainBase r 3 then 2 else 3
   .chain l (k-chainBase r l)
 else if i<138+r.toNat then .forest (50+(i-136))
 else
   let k:=i-(138+r.toNat)
   let l:=if k<9 then 0 else if k<18 then 1 else if k<26 then 2 else 3
   .outer l (k-outerBase l)

def fi (j : Nat) := if j<50 then j else 136+(j-50)
def ci (r : Bool) (l i : Nat) := 50+chainBase r l+i
def mi (r : Bool) (l i : Nat) := 138+r.toNat+outerBase l+i

theorem locateForest (r : Bool) (j : Nat) (hj : j<52+r.toNat) :
  fi j<172 ∧ locate r (fi j)=.forest j := by
  have all : ∀u : Bool, ∀ k : Fin 53, k.val<52+u.toNat → fi k.val<172 ∧ locate u (fi k.val)=.forest k.val := by decide +kernel
  exact all r ⟨j,by cases r <;> simp_all <;> omega⟩ hj

theorem locateChain (r : Bool) (l : Fin 4) (j : Nat) (hj : j<(params r l.val).len) :
  ci r l j<172 ∧ locate r (ci r l j)=.chain l j := by
  cases r <;> fin_cases l <;> simp [ci,locate,chainBase,params] at * <;> split_ifs <;> simp_all <;> omega

theorem locateOuter (r : Bool) (l : Fin 4) (j : Nat) (hj : j<(params r l.val).height-1) :
  mi r l j<172 ∧ locate r (mi r l j)=.outer l j := by
  cases r <;> fin_cases l <;> simp [mi,locate,outerBase,params] at * <;> split_ifs <;> simp_all <;> omega

def reverseFour (i : Fin 4) : Fin 4 := ⟨3-i.val,by omega⟩
@[simp] theorem reverseFour_twice (i : Fin 4) : reverseFour (reverseFour i)=i := by
  ext; have h:=i.isLt;simp [reverseFour];omega

def material (r : Bool) (salt : Nat) (forest : Fin (52+r.toNat)→Nat) (ht : HT) : Wire.Material :=
  {nodes := fun i=>match locate r i with
        | .forest j=>Wire.atN forest j
        | .chain l j=> (((ht.atLayer l).chains)[j]?).getD 0
        | .outer l j=> (((ht.atLayer l).outer)[j]?).getD 0
   quotients := fun i=>(ht.atLayer (reverseFour i).val).quotient
   counters := fun i=>(ht.atLayer (reverseFour i).val).counter
   salt := salt}

def forestNodes (r : Bool) (m : Wire.Material) (j : Fin (52+r.toNat)) := Wire.atN m.nodes (fi j.val)

def layerNodes (r : Bool) (m : Wire.Material) (l : Fin 4) : Opening :=
 {counter:=m.counters (reverseFour l),quotient:=m.quotients (reverseFour l),
  chains:=List.ofFn (fun j : Fin (params r l.val).len=>Wire.atN m.nodes (ci r l j.val)),
  outer:=List.ofFn (fun j : Fin ((params r l.val).height-1)=>Wire.atN m.nodes (mi r l j.val))}

def htNodes (r : Bool) (m : Wire.Material) : HT :=
  ⟨layerNodes r m 0,layerNodes r m 1,layerNodes r m 2,layerNodes r m 3⟩

theorem forest_replay (r : Bool) (salt : Nat) (forest : Fin (52+r.toNat)→Nat) (ht : HT) :
  forestNodes r (material r salt forest ht) = forest := by
  funext j
  obtain ⟨bound,slot⟩:=locateForest r j.val j.isLt
  simp [forestNodes,Wire.atN,bound,material,slot,j.isLt]

private theorem list_replay (x : List Nat) (n : Nat) (hn : x.length=n) :
   List.ofFn (fun i : Fin n=>(x[i.val]?).getD 0)=x := by
  subst n
  apply List.ext_getElem <;> simp

theorem layer_replay (r : Bool) (salt : Nat) (forest : Fin (52+r.toNat)→Nat) (ht : HT) (l : Fin 4)
    (hc : (ht.atLayer l).chains.length=(params r l.val).len)
    (ho : (ht.atLayer l).outer.length=(params r l.val).height-1) :
  layerNodes r (material r salt forest ht) l=ht.atLayer l := by
  have cells (j : Fin (params r l.val).len) : Wire.atN (material r salt forest ht).nodes (ci r l j.val)=
       ((ht.atLayer l).chains[j.val]?).getD 0 := by
    obtain ⟨b,slot⟩:=locateChain r l j.val j.isLt;simp [Wire.atN,b,material,slot]
  have auth (j : Fin ((params r l.val).height-1)) : Wire.atN (material r salt forest ht).nodes (mi r l j.val)=
       ((ht.atLayer l).outer[j.val]?).getD 0 := by
    obtain ⟨b,slot⟩:=locateOuter r l j.val j.isLt;simp [Wire.atN,b,material,slot]
  have c := (congrArg List.ofFn (funext cells)).trans (list_replay _ _ hc)
  have o := (congrArg List.ofFn (funext auth)).trans (list_replay _ _ ho)
  simp only [layerNodes,c,o]
  simp [material]


#print axioms forest_replay
#print axioms layer_replay
end ShrincsGolfCandidate.Caps2833.Logical
end

section

namespace ShrincsGolfCandidate.Caps2833.Logical
open ShrincsGolf F5Caps2833
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem sibling_lt (row : Nat→Nat→Dig) (k d i n : Nat) (hm : n∈siblings row k d i) : n<MerkleSize := by
  induction k generalizing d i with
  | zero=>simp [siblings] at hm
  | succ k ih=>
    simp only [siblings,List.mem_cons] at hm
    rcases hm with he|hm
    · rw [he];exact project_lt _ _
    · exact ih _ _ hm

theorem chain_lt (h : Hash) (l tree lf c a len x : Nat) (hx : x<ChainSize) :
  HonestLayer.chain (step h l tree lf c) a len x < ChainSize := by
  induction len generalizing a x with
  | zero=>exact hx
  | succ n ih=>exact ih (a+1) _ (project_lt _ _)

structure OpeningOK (r : Bool) (l : Fin 4) (o : Opening) : Prop where
 chains : o.chains.length=(params r l.val).len
 outer : o.outer.length=(params r l.val).height-1
 chainBound : ∀v∈o.chains,v<ChainSize
 outerBound : ∀v∈o.outer,v<MerkleSize
 quotBound : o.quotient < (MerkleSize+(params r l.val).divisor-1)/(params r l.val).divisor

theorem quotient_lt (n a d : Nat) (hn : a<n) (hd : 0<d) : a/d < (n+d-1)/d := by
  apply (Nat.lt_div_iff_mul_lt (by omega : 0<d)).mpr
  have low := Nat.div_mul_le_self a d
  omega

theorem openingOK (h : Hash) (sk : SecretKey) (p : Position) (l : Fin 4) (child : Dig) (o : Opening)
    (ok : signOpening h (start h sk) p l child=some o) : OpeningOK (route p) l o := by
  cases au : authWith h (start h sk) p l with
  | nil=>simp [signOpening,au] at ok
  | cons a xs=>
    simp only [signOpening,au] at ok
    obtain ⟨c,_,_,found,_⟩:=firstSome_hit _ _ _ ok
    cases hit : answerAt h p l child c with
    | none=>simp [atCounter,hit] at found
    | some v=>
     obtain ⟨carry,rank⟩:=v
     by_cases same : carry=a%(params (route p) l.val).divisor
     · simp [atCounter,hit,same] at found;subst o
       constructor
       · simp [endpoints]
       · change xs.length = _
         have len:=authWith_size h (start h sk) p l;rw [au] at len;simp only [List.length_cons] at len;omega
       · intro v hv
         simp only [endpoints,List.mem_ofFn] at hv
         obtain ⟨i,rfl⟩:=hv;apply chain_lt;exact start_lt ..
       · intro v hv
         have mem : v∈authWith h (start h sk) p l := by rw [au];exact List.mem_cons_of_mem _ hv
         exact sibling_lt _ _ _ _ _ mem
       · exact quotient_lt _ _ _ (first_sibling_bound _ _ _ _ _ _ au) (layerFacts _ _).1
     · simp [atCounter,hit,same] at found

theorem all_openingsOK (h : Hash) (sk : SecretKey) (p : Position) (forest : Dig) (t : HT)
    (ok : htSign h sk p forest=some t) (l : Fin 4) : OpeningOK (route p) l (t.atLayer l.val) := by
  obtain ⟨a,b,c,d,_⟩:=htSign_hits h (start h sk) p forest t ok
  fin_cases l
  · exact openingOK _ _ _ _ _ _ a
  · exact openingOK _ _ _ _ _ _ b
  · exact openingOK _ _ _ _ _ _ c
  · exact openingOK _ _ _ _ _ _ d

#print axioms openingOK
#print axioms all_openingsOK
end ShrincsGolfCandidate.Caps2833.Logical
end

section

namespace ShrincsGolfCandidate.Caps2833.Logical
open ShrincsGolf F5Caps2833
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- The selected H_MSG salt, its fixed public forest opening, and the four addressed
hypertree proofs determine these exact output bytes. -/
def sign (h : Hash) (sk : SecretKey) (msg : Message) : Option (Bytes 2833) := do
  let f ← Forest.sign h sk msg
  let p:=f.decode.position
  let t ← htSign h sk p f.claim
  return Wire.encode f.decode.route (material f.decode.route f.salt f.openings t)

def check (h : Hash) (pk : PublicKey) (msg : Message) (sig : Bytes 2833) : Option Bool := do
  let salt ← Wire.saltOf sig
  let d ← Forest.decode (h (Forest.hmsgQuery salt msg))
  let m ← Wire.decode d.route sig
  let child := Forest.verify h d (forestNodes d.route m)
  let root ← htVerify h d.position child (htNodes d.route m)
  return BitVec.ofNat 128 (project 112 root) == pk

def verify (h : Hash) (pk : PublicKey) (msg : Message) (sig : Bytes 2833) : Bool :=
  (check h pk msg sig).getD false

end ShrincsGolfCandidate.Caps2833.Logical
end
