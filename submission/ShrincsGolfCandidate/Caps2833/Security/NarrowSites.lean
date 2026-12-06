import ShrincsGolfCandidate.Caps2833.Security.ReadStep
import ShrincsGolfCandidate.Caps2833.Security.ForestShape
import ShrincsGolfCandidate.Caps2833.Forest.PublicFenceDecode
import ShrincsGolfCandidate.Caps2833.Security.PhysicalLabels
import ShrincsGolfCandidate.Caps2833.Security.SaltPrice

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Security.Hydrate
open ShrincsGolf Logical Blind PublicPlant
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
open scoped Classical
open PacketWords

def publicSite (a:PublicPlant.Address):Prop :=
  let h:=a.1.toNat
  let t:=h%256
  let l:=h/256%16
  let lf:=h/4096%4096
  t=28 ∨ t=32 ∨ (t=24 ∧ h/2^32%256+1=(params (region l a.2.toNat lf) l).cap (h/2^24%256))

def site : Vertex→Prop
| .inl _=>False
| .inr a=>publicSite a

def Ready (seen:Record Vertex):Prop:=∀x,site x→seen x≠none

def opened (t:Table Vertex):Record Vertex:=fun x=>open Classical in if site x then some (t x) else none

theorem initial (t:Table Vertex):Ready (opened t):=by
  intro a ha;simp [opened,ha]

theorem sound (t:Table Vertex):Sound t (opened t):=by
  intro x y h
  by_cases p:site x <;>simp [opened,p] at h
  exact h.symm

theorem monotone {s u:Record Vertex} (hs:Ready s) (more:∀d,s d≠none→u d≠none):Ready u:=
  fun d a=>more d (hs d a)

theorem Ready.record [DecidableEq Vertex] {s:Record Vertex} (hs:Ready s) (g:Table Vertex) (a:Action Vertex):Ready (a.record g s):=by
  classical
  cases a with
  | free|mismatch _|check _ _=>exact hs
  | take z=>
    intro d hd
    by_cases h:d=z
    · subst d;simp [Action.record]
    · simpa only [Action.record,Function.update_of_ne h] using hs d hd

theorem zero_seed (t:Table Vertex) (i:SeedCoord):opened t (.inl i)=none:=by simp [opened,site]

theorem chain_site_iff (l lf tree c j:Nat) (hl:l<16) (hf:lf<4096) (ht:tree<2^64) (hc:c<256) (hj:j<256):
    site (.inr (chainSite l lf tree c j)) ↔ j+1=(params (region l tree lf) l).cap c:=by
  let h:=24+256*l+4096*lf+2^24*c+2^32*j
  have fit:h<2^64:=by dsimp [h];omega
  change (let n:=(BitVec.ofNat 64 h).toNat
          n%256=28 ∨ n%256=32 ∨ (n%256=24 ∧ n/2^32%256+1=
            (params (region (n/256%16) (BitVec.ofNat 64 tree).toNat (n/4096%4096)) (n/256%16)).cap (n/2^24%256))) ↔ _
  dsimp only
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit,Nat.mod_eq_of_lt ht]
  rw [show h%256=24 by dsimp [h];omega, show h/256%16=l by dsimp [h];omega,
      show h/4096%4096=lf by dsimp [h];omega,show h/2^24%256=c by dsimp [h];omega,
      show h/2^32%256=j by dsimp [h];omega]
  simp

theorem cap_bounds (r:Bool) (l c:Nat):(params r l).cap c>0 ∧ (params r l).cap c≤65:=by
  cases r <;>unfold params Layer.cap <;>simp only [Bool.false_eq_true,if_false,if_true] <;>split <;>split <;>decide

theorem unseen_before_cap (t:Table Vertex) (p:Position) (l:Fin 4) (c j:Nat)
    (lf:leafId p l<4096) (tree:treeId p l<2^64) (ci:c<256)
    (earlier:j+1<(params (route p) l.val).cap c):
    opened t (.inr (chainSite l.val (leafId p l) (treeId p l) c j))=none:=by
  have same:region l.val (treeId p l) (leafId p l)=route p:=(region_real p l _).trans (leafClass p l)
  have room: j<256:=by have:= (cap_bounds (route p) l.val c).2;omega
  have off:=chain_site_iff l.val _ _ c j (by have:=l.isLt;omega) lf tree ci room
  rw [same] at off
  have notSite:=mt off.mp (Nat.ne_of_lt earlier)
  simp [opened,notSite]

theorem treeSite (a:PublicPlant.Address) (tag:a.1.toNat%256=28 ∨ a.1.toNat%256=32):site (.inr a):=by
  rcases tag with h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

theorem row (l tree d j:Nat):site (.inr (rowSite l tree d j)):=by
  apply treeSite
  unfold rowSite
  split
  · left;unfold leafSite PublicPlant.site;simp only [BitVec.toNat_ofNat];omega
  · split
    · left;unfold leafSite PublicPlant.site;simp only [BitVec.toNat_ofNat];omega
    · right;unfold mergeSite PublicPlant.site;simp only [BitVec.toNat_ofNat];omega

#print axioms chain_site_iff
#print axioms unseen_before_cap
#print axioms Ready.record
end
end ShrincsGolfCandidate.Caps2833.Security.Hydrate
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Hydrate
open ShrincsGolf Logical Blind PublicPlant PacketWords
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
open scoped Classical

abbrev Item:=Vertex×Label
def Supports (P:Item→Prop) (a:Arg):Prop:=∀n xs,a.claim n=some xs→∀p∈xs,P p

theorem zero_support (P:Item→Prop):Supports P .zero:=by
 intro n xs out
 by_cases h:n=0 <;>simp [Arg.claim,h] at out
 subst xs;simp

theorem tree_support (a:PublicPlant.Address) (h:site (.inr a)):Supports (fun p=>site p.1) (.tree a):=by
 intro n xs out
 have eq:xs=[(.inr a,.merkle n)]:=(Option.some.inj out).symm
 subst xs;simpa

theorem step_support (a:PublicPlant.Address) (h:site (.inr a)):Supports (fun p=>site p.1) (.step a):=by
 intro n xs out
 have eq:xs=[(.inr a,.chain n)]:=(Option.some.inj out).symm
 subst xs;simpa

theorem claims_support {P:Item→Prop} (args:List Arg) (ns:List Nat) (xs:Items)
    (all:∀a∈args,Supports P a) (ok:claims args ns=some xs):∀p∈xs,P p:=by
 induction args generalizing ns xs with
 | nil=>cases ns <;>simp [claims] at ok;subst xs;simp
 | cons a args ih=>
   cases ns with
   | nil=>simp [claims] at ok
   | cons n ns=>
     cases h:a.claim n with
     | none=>simp [claims,h] at ok
     | some ys=>
       cases ht:claims args ns with
       | none=>simp [claims,h,ht] at ok
       | some tail=>
         simp [claims,h,ht] at ok;subst xs
         intro p hp
         rcases List.mem_append.mp hp with left|right
         · exact all a (List.mem_cons_self ..) n ys h p left
         · exact ih ns tail (fun b hb=>all b (List.mem_cons_of_mem _ hb)) ht p right

theorem read_support {A:Type} {P:Item→Prop} (d:Vertex) (f:A→Query) (words:A→List Nat)
    (args:List Arg) (q:Query) (out:Frame Vertex) (all:∀a∈args,Supports P a)
    (ok:PublicPlant.read d f words args q=some out):∀p∈out.inputs,P p:=by
 cases h:unpack f q with
 | none=>simp [PublicPlant.read,h] at ok
 | some a=>
   cases c:claims args (words a) with
   | none=>simp [PublicPlant.read,h,c] at ok
   | some xs=>simp [PublicPlant.read,h,c] at ok;subst out;exact claims_support _ _ _ all c

theorem merge_seen (a:PublicPlant.Address) (l k j t:Nat) (q:Query) (f:Frame Vertex)
    (h:mergeRead a l k j t q=some f):∀p∈f.inputs,site p.1:=by
 refine read_support (P:=fun p=>site p.1) _ _ _ _ _ _ ?_ h
 intro term mem
 simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
 rcases mem with rfl|rfl <;>unfold childArg <;>split
 all_goals first | exact tree_support _ (row ..) | exact zero_support _

theorem params_len (r:Bool) (l:Nat):(params r l).len≤23:=by
 cases r <;>unfold params <;>simp only [Bool.false_eq_true,if_false,if_true] <;>split <;>decide

theorem endpoint_support (a:PublicPlant.Address) (l tree lf c:Nat) (hl:l<16) (ht:tree<2^64) (hf:lf<4096) (hc:c<256):
    Supports (fun p=>site p.1) (stepArg a l tree lf c ((params (region l tree lf) l).cap c)):=by
  generalize he:(params (region l tree lf) l).cap c = n
  have limits:=cap_bounds (region l tree lf) l c
  cases n with
  | zero=>omega
  | succ j=>
    simp only [stepArg]
    split
    · exact step_support _ ((chain_site_iff l lf tree c j hl hf ht hc (by omega)).2 he.symm)
    · exact zero_support _

theorem leaf_seen (a:PublicPlant.Address) (l lf tree:Nat) (q:Query) (f:Frame Vertex)
    (hl:l<16) (hf:lf<4096) (ht:tree<2^64) (h:leafRead a l lf tree q=some f):
    ∀p∈f.inputs,site p.1:=by
  refine read_support (P:=fun p=>site p.1) _ _ _ _ _ _ ?_ h
  intro arg ha
  obtain ⟨i,rfl⟩:=List.mem_ofFn.mp ha
  exact endpoint_support _ _ _ _ _ hl ht hf (by have:=i.isLt;have:=params_len (region l tree lf) l;omega)

def cheap (p:Item):Prop:=p.2.weight+chainWeight≤merkleWeight

theorem seed_cheap (i:SeedCoord):Supports cheap (.seed i):=by
  intro n xs eq
  by_cases hn:n<ChainSize
  · simp only [Arg.claim,dif_pos hn,Option.some.injEq] at eq
    subst xs
    rintro p hp
    obtain rfl:=List.mem_singleton.mp hp
    exact seed_step
  · simp [Arg.claim,hn] at eq

theorem start_cheap (l t lf c:Nat):Supports cheap (startArg l t lf c):=by
 unfold startArg;dsimp only
 split
 · exact seed_cheap _
 · exact zero_support _

theorem chain_cheap (a:PublicPlant.Address) (l lf t c j:Nat) (q:Query) (f:Frame Vertex)
    (h:chainRead a l lf t c j q=some f):∀p∈f.inputs,cheap p:=by
  refine read_support (P:=cheap) _ _ _ _ _ _ ?_ h
  intro arg ha
  obtain rfl:=List.mem_singleton.mp ha
  cases j with
  | zero=>exact start_cheap l t lf c 
  | succ j=>
    simp only [stepArg]
    split
    · intro n xs eq
      cases Option.some.inj eq
      intro p hp
      obtain rfl:=List.mem_singleton.mp hp
      exact two_steps.le
    · exact zero_support _

#print axioms merge_seen
#print axioms leaf_seen
#print axioms chain_cheap
end
end ShrincsGolfCandidate.Caps2833.Security.Hydrate
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Hydrate
open ShrincsGolf Logical Blind PublicPlant PacketWords OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
open scoped Classical

def addresses:List Vertex:=
  ((Finset.univ.filter publicSite : Finset PublicPlant.Address).toList).map Sum.inr

theorem mem_addresses (v:Vertex):v∈addresses ↔ site v:=by
 cases v <;>simp [addresses,site]

def install [DecidableEq Vertex] (t:Table Vertex) (xs:List Vertex) (s:Record Vertex):Record Vertex:=
  fun a=>if a∈xs then some (t a) else s a

def observeAll [DecidableEq Vertex] : List Vertex→Record Vertex→OracleComp (Blind Vertex) (Record Vertex)
 | [],s=>pure s
 | a::xs,s=>do let v←reveal a;observeAll xs (Function.update s a (some v))

theorem install_nil [DecidableEq Vertex] (t:Table Vertex) (s:Record Vertex):install t [] s=s:=by
  funext a;simp [install]

theorem install_cons [DecidableEq Vertex] (t:Table Vertex) (a:Vertex) (xs:List Vertex) (s:Record Vertex):
    install t (a::xs) s=install t xs (Function.update s a (some (t a))):=by
  funext b
  by_cases eq:b=a
  · subst b;by_cases mem:a∈xs <;>simp [install,mem]
  · simp [install,eq,Function.update_of_ne eq]

theorem install_all [DecidableEq Vertex] (t:Table Vertex):install t addresses (fun _=>none)=opened t:=by
 funext a
 by_cases active:site a <;>simp [install,opened,mem_addresses,active]

theorem billed_observe [DecidableEq Vertex] (t:Table Vertex) (xs:List Vertex) (s:Record Vertex):
    billed t (observeAll xs s)=pure (install t xs s,0):=by
  induction xs generalizing s with
  | nil=>simp [observeAll,billed_pure,install_nil]
  | cons a xs ih=>
    have cost:billed t (reveal a)=pure (t a,0):=rfl
    simp only [observeAll,billed_bind,cost,pure_bind,ih,map_pure,Nat.zero_add,install_cons]

theorem fixed_observe [DecidableEq Vertex] (t:Table Vertex) (res:Residual) (xs:List Vertex) (s:Record Vertex) (bad:Bool):
    (simulateQ (fixedMonitor t res) (observeAll xs s)).run (s,bad)=pure (install t xs s,install t xs s,bad):=by
  induction xs generalizing s with
  | nil=>simp [observeAll,simulateQ_pure,StateT.run_pure,install_nil]
  | cons a xs ih=>
    rw [observeAll,simulateQ_bind,StateT.run_bind]
    have head:(simulateQ (fixedMonitor t res) (reveal a)).run (s,bad)=pure (t a,Function.update s a (some (t a)),bad):=rfl
    rw [head,pure_bind,ih,install_cons]

theorem funded [DecidableEq Vertex] (t:Table Vertex):
    billed t (observeAll addresses (fun _=>none))=pure (opened t,0):=by rw [billed_observe,install_all]

theorem hydrated [DecidableEq Vertex] (t:Table Vertex) (res:Residual):
    (simulateQ (fixedMonitor t res) (observeAll addresses (fun _=>none))).run ((fun _=>none),false)=
      pure (opened t,opened t,false):=by rw [fixed_observe,install_all]

theorem no_forest (t:Table Vertex) (a:PublicPlant.Address) (h:forestKind (a.1.toNat%256)=true):opened t (.inr a)=none:=by
  have none:¬site (.inr a):=by
    simp [forestKind] at h
    change ¬publicSite a
    unfold publicSite
    dsimp only
    omega
  simp [opened,none]

#print axioms hydrated
#print axioms funded
#print axioms no_forest
end
end ShrincsGolfCandidate.Caps2833.Security.Hydrate
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Hydrate
open ShrincsGolf Logical Blind PublicPlant PacketWords
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
open scoped Classical

def htKind (q:Query):Form:=
 let tag:=(address q).1.toNat%256
 if tag=24 then .chain else if tag=28 ∨ tag=32 then .merkle else .raw

theorem decoded_chain (q:Query) (f:Frame Vertex) (nonforest:forestKind ((address q).1.toNat%256)=false)
   (ch:(address q).1.toNat%256=24) (ok:decodePublic q=some f):∀p∈f.inputs,cheap p:=by
  simp only [decodePublic,nonforest,Bool.false_eq_true,if_false,htDecode,ch,if_true] at ok
  exact chain_cheap _ _ _ _ _ _ q f ok

theorem decoded_trees (q:Query) (f:Frame Vertex) (nonforest:forestKind ((address q).1.toNat%256)=false)
    (tag:(address q).1.toNat%256=28 ∨ (address q).1.toNat%256=32)
    (ok:decodePublic q=some f):∀p∈f.inputs,site p.1:=by
  simp only [decodePublic,nonforest,Bool.false_eq_true,if_false,htDecode] at ok
  have n:(address q).1.toNat%256≠24:=by omega
  rcases tag with h|h
  · simp only [h,reduceCtorEq,if_false,if_true] at ok
    apply leaf_seen _ _ _ _ q f _ _ _ ok
    all_goals first | exact Nat.mod_lt _ (by decide) | have:= (address q).1.isLt;omega
  · simp only [h,reduceCtorEq,if_false,if_true] at ok
    exact merge_seen _ _ _ _ _ q f ok

theorem priced (seen:Record Vertex) (ready:Ready seen) (q:Query)
    (nonforest:forestKind ((address q).1.toNat%256)=false) (paired:Query→Bool) (kind:Query→Form)
    (single:paired q=false) (shape:kind q=htKind q):PairsPriced paired decodePublic kind q seen:=by
  intro d v act
  cases hd:decodePublic q with
  | none=>simp [action,hd] at act
  | some f=>
    cases hi:inspect seen f.inputs with
    | known=>simp [action,hd,hi] at act
    | different=>simp [action,hd,hi] at act
    | guess x val=>
      simp only [action,hd,hi,Action.check.injEq,attempt,single,Bool.false_eq_true,if_false] at act
      obtain ⟨_,rfl⟩:=act
      have g:=inspect_guess hi
      rw [shape]
      by_cases ch:(address q).1.toNat%256=24
      · have cost:=decoded_chain q f nonforest ch hd (x,val) g.2
        change val.weight+chainWeight≤merkleWeight at cost
        simp only [htKind,ch,if_true,Test.weight,Form.weight]
        exact cost.trans (Nat.le_add_right ..)
      · by_cases tag:(address q).1.toNat%256=28 ∨ (address q).1.toNat%256=32
        · exact False.elim (ready x (decoded_trees q f nonforest tag hd (x,val) g.2) g.1)
        · simp only [htKind,ch,tag,if_false,Test.weight,Form.weight]
          exact full_output val

#print axioms decoded_trees
#print axioms priced
end
end ShrincsGolfCandidate.Caps2833.Security.Hydrate
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Hydrate
open ShrincsGolf Logical Blind PublicPlant PacketWords ForestRecipe
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

private def smallIn : Input→Bool
 | .oracle m _=>!m
 | _=>true

private theorem nodes_small (a:PublicPlant.Address) (n:Node) (outside:a.1.toNat%256≠20)
 (sel:candidate a=some n):smallIn n.x=true ∧ smallIn n.y=true :=by
 cases hp:positionOf a.2.toNat with
 | none=>simp [candidate,hp] at sel
 | some p=>
   simp only [candidate,hp,Bind.bind,Option.bind,if_neg outside] at sel
   split at sel
   next hr=>
     by_cases good:a.1.toNat/4096%256<Forest.nOwners (Forest.canonical p) ⟨_,hr⟩
     · simp only [guard,good,if_true,pure,Bind.bind,Option.bind] at sel
       split at sel
       all_goals first
          | contradiction
          | (split at sel <;>simp_all [ForestRecipe.guardNode,leafNode,chainNode,mergeNode] <;>subst n <;>
             simp only [ForestRecipe.guardNode,leafNode,chainNode,mergeNode,outputFrom] <;> (try split_ifs) <;>exact ⟨rfl,rfl⟩)
     · simp [guard,good] at sel
   next=>contradiction

private theorem arg_step (a:PublicPlant.Address):Supports cheap (.step a):=by
 intro n xs out
 cases Option.some.inj out;intro i hi;obtain rfl:=List.mem_singleton.mp hi;exact two_steps.le

private theorem guardCheap (d:Forest.Decoded) (r:Fin 12) (i:Nat):
 Supports cheap (((guardArgs d r)[i]?).getD .zero):=by
 let P:=fun a:Array Arg=>∀z∈a,Supports cheap z
 have push (a:Array Arg) (z:Arg) (pa:P a) (ok:Supports cheap z):P (a.push z):=by
   intro y hy;rcases Array.mem_push.mp hy with was|rfl;exact pa _ was;exact ok
 have fold {J:Type} (f:Array Arg→J→Array Arg) (xs:List J) (a:Array Arg) (initial:P a)
     (each:∀a j,P a→P (f a j)):P (xs.foldl f a):=by
   induction xs generalizing a with
   | nil=>exact initial
   | cons j ys ih=>exact ih (f a j) (each a j initial)
 have empty:P #[]:=by simp [P]
 have all:P (guardArgs d r):=by
   unfold guardArgs;split
   · exact empty
   · apply fold _ _ #[] empty;intro a g good
     apply fold _ _ a good;intro acc j before
     apply push _ _ before;unfold guardWord;dsimp only;split
     · exact seed_cheap _
     · exact zero_support _
 by_cases yes:i<(guardArgs d r).size
 · rw [Array.getElem?_eq_getElem yes];exact all _ (Array.getElem_mem _)
 · rw [Array.getElem?_eq_none (by omega)];exact zero_support _

private theorem argCheap (a:PublicPlant.Address) (v:Input) (ok:smallIn v=true):Supports cheap (forestArg a v):=by
 cases v with
 | zero=>exact zero_support _
 | guard p r i=>exact guardCheap _ _ _
 | oracle m loc=>
   cases m with
   | true=>contradiction
   | false=>by_cases before:rank loc<rank a
            · simpa only [forestArg,before,if_true,Bool.false_eq_true,if_false] using arg_step loc
            · simpa only [forestArg,before,if_false] using zero_support cheap

theorem decoded_ordinary (q:Query) (f:Frame Vertex) (forest:forestKind ((address q).1.toNat%256)=true)
 (outside:(address q).1.toNat%256≠20) (parsed:decodePublic q=some f):∀a∈f.inputs,cheap a:=by
 simp only [decodePublic,forest,if_true,forestDecode] at parsed
 cases row:checkedNode rank (address q) with
 | none=>simp [row] at parsed
 | some n=>
   simp only [row,Option.bind_some] at parsed
   have ca:candidate (address q)=some n:=by
      cases c:candidate (address q) with
      | none=>simp [checkedNode,c,filterNode] at row
      | some v=>simp only [checkedNode,c,filterNode] at row;split at row;exact row;contradiction
   obtain ⟨sx,sy⟩:=nodes_small (address q) n outside ca
   apply read_support (P:=cheap) _ _ _ _ _ _ _ parsed
   intro v mem;simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
   rcases mem with rfl|rfl
   · exact argCheap _ _ sx
   · exact argCheap _ _ sy

#print axioms decoded_ordinary
end
end ShrincsGolfCandidate.Caps2833.Security.Hydrate
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Fence
open ShrincsGolf Logical Blind PublicPlant PacketWords ForestRecipe OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section
open scoped Classical

def chosen (v:Vertex):Prop:=Hydrate.site v ∨ topVertex v=true
def Ready (seen:Record Vertex):Prop:=∀x,chosen x→seen x≠none

def addresses:List Vertex:=((Finset.univ.filter (fun a:PublicPlant.Address=>chosen (.inr a))).toList).map Sum.inr

theorem mem_addresses (v:Vertex):v∈addresses↔chosen v:=by
 cases v with
 | inl i=>simp [addresses,chosen,topVertex,Hydrate.site]
 | inr a=>simp [addresses]

def installed [DecidableEq Vertex] (t:Table Vertex):Record Vertex:=Hydrate.install t addresses fun _=>none
def initialReads [DecidableEq Vertex] : OracleComp (Blind Vertex) (Record Vertex):=
 Hydrate.observeAll addresses (fun _=>none)

theorem funded [DecidableEq Vertex] (t:Table Vertex):billed t initialReads=pure (installed t,0):=Hydrate.billed_observe ..
theorem fixed [DecidableEq Vertex] (t:Table Vertex) (res:Residual):
 (simulateQ (fixedMonitor t res) initialReads).run (fun _=>none,false)=pure (installed t,installed t,false):=
 Hydrate.fixed_observe ..

theorem fresh [DecidableEq Vertex] (t:Table Vertex):Ready (installed t):=by
 intro v ok;simp [installed,Hydrate.install,(mem_addresses v).mpr ok]

theorem sound [DecidableEq Vertex] (t:Table Vertex):Sound t (installed t):=by
 intro v x eq;by_cases yes:v∈addresses <;>simp [installed,Hydrate.install,yes] at eq
 exact eq.symm

theorem grow [DecidableEq Vertex] (s:Record Vertex) (ok:Ready s) (v:Vertex) (x:Sample):
 Ready (Function.update s v (some x)):=by
 intro w uses;by_cases eq:w=v <;>simp [Function.update,eq,ok w uses]

def kind (q:Query):Form:=
 if forestKind ((address q).1.toNat%256) then if (address q).1.toNat%256=20 then .merkle else .chain
 else Hydrate.htKind q

theorem priced (s:Record Vertex) (yes:Ready s) (q:Query):PairsPriced (fun _=>false) decodePublic kind q s:=by
 cases forest:forestKind ((address q).1.toNat%256) with
 | false=>apply Hydrate.priced s (fun a used=>yes a (Or.inl used)) q forest _ _ rfl; simp [kind,forest]
 | true=>
   intro d v act
   cases hd:decodePublic q with
   | none=>simp [action,hd] at act
   | some f=>
     cases hi:inspect s f.inputs with
     | known|different=>simp [action,hd,hi] at act
     | guess x val=>
       simp only [action,hd,hi,Action.check.injEq,attempt,Bool.false_eq_true,if_false] at act
       obtain ⟨_,rfl⟩:=act
       have g:=inspect_guess hi
       by_cases outer:(address q).1.toNat%256=20
       · exact False.elim (yes x (Or.inr (decoded_outer_inputs q f outer hd (x,val) g.2)) g.1)
       · have cost:=Hydrate.decoded_ordinary q f forest outer hd (x,val) g.2
         simp only [kind,forest,if_true,outer,if_false,Test.weight,Form.weight]
         exact cost.trans (Nat.le_add_right ..)

theorem one (s:Record Vertex) (ok:Ready s) (q:Query):
 (action (fun _=>false) decodePublic q s).weight (kind q)≤merkleWeight+pairWeight:=charged_single _ _ _ _ _ (priced s ok q)

#print axioms fixed
#print axioms one
end
end ShrincsGolfCandidate.Caps2833.Security.Fence
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Hydrate
open ShrincsGolf Logical Blind PublicPlant PacketWords F5Caps2833 Signer
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section
open scoped Classical

structure Chain where
 l:Fin 4
 tree:Nat
 leaf:Nat
 col:Nat
 seed:SeedCoord
 tree_bound:tree<2^64
 leaf_bound:leaf<4096
 col_bound:col<256
 start:startArg l.val tree leaf col=.seed seed

def Chain.cap (x:Chain):Nat:=(params (region x.l.val x.tree x.leaf) x.l.val).cap x.col
def Chain.vertex (x:Chain):Nat→Vertex
 | 0=>.inl x.seed
 | j+1=>.inr (chainSite x.l.val x.leaf x.tree x.col j)

theorem Chain.absent (x:Chain) (t:Table Vertex) (j:Nat) (lt:j<x.cap):opened t (x.vertex j)=none:=by
 cases j with
 | zero=>exact zero_seed t _
 | succ j=>
   have hc:x.cap≤65:=(cap_bounds ..).2
   have h:=chain_site_iff x.l.val x.leaf x.tree x.col j (by have:=x.l.isLt;omega)
     x.leaf_bound x.tree_bound x.col_bound (by omega)
   have no:¬site (x.vertex (j+1)):=fun yes=>(Nat.ne_of_lt lt) (h.mp yes)
   simp [opened,no]

theorem real_bounds (p:Position) (l:Fin 4):leafId p l<leafCount (route p) l.val ∧ leafId p l<4096 ∧ treeId p l<2^64:=by
 have:=p.1.isLt;have:=p.2.isLt
 fin_cases l <;>by_cases ht:p.1.val<124 <;>
   simp [leafId,treeId,leafCount,Signer.height,route,params,Address.physical,Address.flag,Address.deep,
     Address.loc,Address.stride,Address.heightSize,Address.afterSize,ht,show (124≤p.1.val)↔¬p.1.val<124 by omega] <;>omega

theorem actual_seed (p:Position) (l:Fin 4) (c:Fin (params (route p) l.val).len):
 ∃i:SeedCoord,startArg l.val (treeId p l) (leafId p l) c.val=.seed i:=by
 obtain ⟨P,size,slot,addresses⟩:=PrivateSites.grouping p l (leafId p l) c.val (real_bounds p l).1
   (by rw [leafClass];exact c.isLt)
 have cls:=region_real p l (leafId p l)
 let loc:=startLocation (region l.val (treeId p l) (leafId p l)) l.val (leafId p l) c.val
 let qs:=fun k j=>privateQuery k 45 l.val (treeId p l) (loc.first+j)
 have reach:∃P,Reaches P loc qs:=by
   refine ⟨P,?_,?_,?_⟩
   · simpa only [loc,cls] using size
   · simpa only [loc,cls] using slot
   · intro k j
     have ep:pointAt P j=PrivateSites.pointAt P j:=by rcases P with _|((_|⟨⟩)|(_|⟨⟩)) <;>rfl
     rw [ep]
     rw [show (Salt.halves k).1=PrivateSites.seed k from rfl]; simpa only [qs,loc,cls] using addresses k j
 exact ⟨coordinate loc qs reach,by change (dite _ _ _)=_;exact dif_pos reach⟩

def actual (p:Position) (l:Fin 4) (c:Fin (params (route p) l.val).len):Chain:=
 ⟨l,treeId p l,leafId p l,c.val,(actual_seed p l c).choose,(real_bounds p l).2.2,(real_bounds p l).2.1,
   by have:=params_len (route p) l.val;have:=c.isLt;omega,(actual_seed p l c).choose_spec⟩

theorem actual_cap (p:Position) (l:Fin 4) (c:Fin (params (route p) l.val).len):
    (actual p l c).cap=(params (route p) l.val).cap c.val:=by
 change (params (region l.val (treeId p l) (leafId p l)) l.val).cap c.val=_
 rw [region_real,leafClass]

theorem stepArg_present (x:Chain) (j:Nat) (h:j<256):
 let a:=chainSite x.l.val x.leaf x.tree x.col j
 let term:=stepArg a x.l.val x.tree x.leaf x.col j
 (∃i,term=.seed i ∧ x.vertex j=.inl i) ∨ (∃a,term=.step a ∧ x.vertex j=.inr a):=by
 cases j with
 | zero=>exact Or.inl ⟨_,x.start,rfl⟩
 | succ j=>
   right
   refine ⟨_,?_,rfl⟩
   simp only [stepArg]
   have hl:x.l.val<16:=by have:=x.l.isLt;omega
   rw [chain_rank _ _ _ _ _ hl x.leaf_bound x.col_bound (by omega),chain_rank _ _ _ _ _ hl x.leaf_bound x.col_bound h]
   simp

#print axioms actual_seed
#print axioms actual_cap
#print axioms stepArg_present
end
end ShrincsGolfCandidate.Caps2833.Security.Hydrate
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Hydrate
open ShrincsGolf Logical Blind PublicPlant PacketWords F5Caps2833
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section
open scoped Classical

def Chain.loc (x:Chain):Location:=startLocation (region x.l.val x.tree x.leaf) x.l.val x.leaf x.col
def Chain.seeds (x:Chain):Requests:=fun k j=>privateQuery k 45 x.l.val x.tree (x.loc.first+j)
def Chain.Real (x:Chain):Prop:=x.col<(params (region x.l.val x.tree x.leaf) x.l.val).len ∧ (x.l.val=3→x.leaf<318)

theorem real_actual (p:Position) (l:Fin 4) (c:Fin (params (route p) l.val).len):(actual p l c).Real:=by
 constructor
 · change c.val<(params (region l.val (treeId p l) (leafId p l)) l.val).len
   rw [region_real,leafClass];exact c.isLt
 · intro h;change l.val=3 at h;change leafId p l<318
   simpa only [leafId,Address.physical,if_pos h] using p.1.isLt

theorem Chain.site_seed (x:Chain):∃h:∃p,Reaches p x.loc x.seeds,coordinate x.loc x.seeds h=x.seed:=by
  by_cases h:∃p,Reaches p x.loc x.seeds
  · have eq:Arg.seed (coordinate x.loc x.seeds h)=Arg.seed x.seed:=by
      calc _=startArg x.l.val x.tree x.leaf x.col:= (dif_pos h).symm
           _=_:=x.start
    exact ⟨h,Arg.seed.inj eq⟩
  · have eq:startArg x.l.val x.tree x.leaf x.col=.zero:=dif_neg h
    rw [x.start] at eq
    contradiction

private theorem scale_bound (n d c:Nat) (hn:n<4096) (hd:d≤23) (hc:c<256):n*d+c<100000:=by
 have := Nat.mul_le_mul_left n hd
 omega

theorem Chain.first_bound (x:Chain):x.loc.first<2^40:=by
  have:=x.leaf_bound;have:=x.col_bound
  have v:=scale_bound _ _ _ x.leaf_bound (params_len (region x.l.val x.tree x.leaf) x.l.val) x.col_bound
  unfold Chain.loc startLocation
  split
  · split <;> dsimp only <;>split <;>dsimp only <;>omega
  · dsimp only;omega

private theorem seed_header (l t idx:Nat) (hl:l<16) (ht:t<2^64) (hi:idx<2^40):
    (privateQuery (0:SecretKey) 45 l t idx).2.toNat=45+256*l+4096*idx+2^64*t:=by
  change (BitVec.ofNat 512 ((45+256*l+4096*idx)%2^64+2^64*(t%2^64)+2^128*((0:SecretKey).toNat%2^128))).toNat=_
  rw [show (0:SecretKey).toNat=0 by rfl,Nat.zero_mod,Nat.mul_zero,Nat.add_zero,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega:45+256*l+4096*idx<2^64),Nat.mod_eq_of_lt ht,Nat.mod_eq_of_lt (by omega)]

theorem seed_fields (x y:Chain) (e:x.seed=y.seed):x.l=y.l ∧ x.tree=y.tree ∧ x.loc.first=y.loc.first ∧ x.loc.slot=y.loc.slot:=by
  obtain ⟨hx,vx⟩:=x.site_seed;obtain ⟨hy,vy⟩:=y.site_seed
  obtain ⟨_,slot,first⟩:= coordinate_same hx hy (vx.trans (e.trans vy.symm))
  have raw:=congrArg (fun q:Query=>q.2.toNat) (first (0:SecretKey))
  change (privateQuery (0:SecretKey) 45 x.l.val x.tree (x.loc.first+0)).2.toNat=
    (privateQuery (0:SecretKey) 45 y.l.val y.tree (y.loc.first+0)).2.toNat at raw
  have lx:=x.l.isLt;have ly:=y.l.isLt;have fx:=x.first_bound;have fy:=y.first_bound
  simp only [Nat.add_zero,seed_header _ _ _ (by omega:x.l.val<16) x.tree_bound fx,
    seed_header _ _ _ (by omega:y.l.val<16) y.tree_bound fy] at raw
  exact ⟨Fin.ext (by omega),by omega,by omega,slot⟩

private theorem mixed_layout (i j c d:Nat) (ii:i<318) (jj:j<318)
    (ci:c<(if i<124 then 21 else 20)) (dj:d<(if j<124 then 21 else 20))
    (fi:(startLocation false 3 i c).first=(startLocation false 3 j d).first)
    (sl:(startLocation false 3 i c).slot=(startLocation false 3 j d).slot):i=j ∧ c=d:=by
  unfold startLocation at fi sl
  dsimp only [if_pos rfl] at fi sl
  split_ifs at * <;>dsimp only at fi sl <;>omega

theorem seed_index (x y:Chain) (hx:x.Real) (hy:y.Real) (eq:x.seed=y.seed):
    x.l=y.l ∧ x.tree=y.tree ∧ x.leaf=y.leaf ∧ x.col=y.col:=by
  obtain ⟨layer,tree,first,slots⟩:=seed_fields x y eq
  refine ⟨layer,tree,?_⟩
  by_cases top:x.l.val=3
  · have top':y.l.val=3:=layer ▸ top
    have length (z:Chain) (ok:z.Real) (l:z.l.val=3):z.col<(if z.leaf<124 then 21 else 20):=by
      have c:=ok.1
      by_cases shallow:z.leaf<124 <;>simp [l,region,params,shallow,show (124≤z.leaf)↔¬z.leaf<124 by omega] at c ⊢ <;>exact c
    apply mixed_layout _ _ _ _ (hx.2 top) (hy.2 top') (length x hx top) (length y hy top')
    · simpa only [Chain.loc,top,top',startLocation,if_pos rfl,if_true] using first
    · simpa only [Chain.loc,top,top',startLocation,if_pos rfl,if_true] using slots
  · have top':y.l.val≠3:=by rwa [←layer]
    have same:region x.l.val x.tree x.leaf=region y.l.val y.tree y.leaf:=by simp [region,top,top',layer,tree]
    let n:=(params (region y.l.val y.tree y.leaf) y.l.val).len
    have ci:x.col<n:=by simpa only [n,←layer,←tree] using (show x.col<(params (region y.l.val y.tree y.leaf) y.l.val).len by rw [←same,←layer];exact hx.1)
    have cj:y.col<n:=hy.1
    simp only [Chain.loc,startLocation,if_neg top,if_neg top'] at first slots
    rw [same,layer] at first slots
    change 258*((x.leaf*n+x.col)/512)=258*((y.leaf*n+y.col)/512) at first
    change (x.leaf*n+x.col)%512=(y.leaf*n+y.col)%512 at slots
    have ev:x.leaf*n+x.col=y.leaf*n+y.col:=by omega
    have pos:n>0:=by omega
    have divEq:=congrArg (fun v:Nat=>v/n) ev
    change (x.leaf*n+x.col)/n=(y.leaf*n+y.col)/n at divEq
    rw [Nat.mul_comm x.leaf n,Nat.mul_comm y.leaf n] at divEq
    simp only [Nat.mul_add_div pos,Nat.div_eq_of_lt ci,Nat.div_eq_of_lt cj,Nat.add_zero] at divEq
    exact ⟨divEq,by rw [divEq] at ev;omega⟩

#print axioms seed_index
end
end ShrincsGolfCandidate.Caps2833.Security.Hydrate
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Hydrate
open ShrincsGolf Logical Blind PublicPlant PacketWords
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
open scoped Classical

private theorem one_parent (x:Chain) (j:Nat) (lt:j<256) (q:Query) (f:Frame Vertex)
    (dec:chainRead (chainSite x.l.val x.leaf x.tree x.col j) x.l.val x.leaf x.tree x.col j q=some f):
    ∃p∈f.inputs,p.1=x.vertex j:=by
  let a:=chainSite x.l.val x.leaf x.tree x.col j
  let en:=chainFrame x.l.val x.leaf x.tree x.col j
  cases h:unpack en q with
  | none=>change PublicPlant.read (.inr a) en (fun v:ChainIn=>[v.val]) [stepArg a x.l.val x.tree x.leaf x.col j] q=some f at dec;simp [PublicPlant.read,h] at dec
  | some value=>
    change PublicPlant.read (.inr a) en (fun v:ChainIn=>[v.val]) [stepArg a x.l.val x.tree x.leaf x.col j] q=some f at dec
    rcases stepArg_present x j lt with ⟨i,step,vertex⟩|⟨k,step,vertex⟩
    · rw [step] at dec
      simp only [PublicPlant.read,h,Bind.bind,Option.bind,claims,Arg.claim,value.isLt,dif_pos,pure,List.append_nil,
        Option.some.injEq] at dec
      subst f
      exact ⟨_,List.mem_singleton_self _,vertex.symm⟩
    · rw [step] at dec
      simp only [PublicPlant.read,h,Bind.bind,Option.bind,claims,Arg.claim,pure,List.append_nil,
        Option.some.injEq] at dec
      subst f
      exact ⟨_,List.mem_singleton_self _,vertex.symm⟩

theorem decoded_parent (x:Chain) (j:Nat) (hj:j<256) (q:Query) (f:Frame Vertex)
    (dec:decodePublic q=some f) (eq:f.site=x.vertex (j+1)):∃p∈f.inputs,p.1=x.vertex j:=by
  have addr:address q=chainSite x.l.val x.leaf x.tree x.col j:=by
    rw [decoded_site q f dec] at eq
    exact Sum.inr.inj eq
  let n:=24+256*x.l.val+4096*x.leaf+2^24*x.col+2^32*j
  have hl:=x.l.isLt;have hf:=x.leaf_bound;have hc:=x.col_bound
  have fit:n<2^64:=by dsimp [n];omega
  have wh:(address q).1.toNat=n:=by rw [addr];change (BitVec.ofNat 64 n).toNat=n;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
  have wt:(address q).2.toNat=x.tree:=by rw [addr];exact Nat.mod_eq_of_lt x.tree_bound
  simp only [decodePublic,htDecode,wh,wt,show n%256=24 by dsimp [n];omega,
    show forestKind 24=false from rfl,Bool.false_eq_true,if_false,if_true,
    show n/256%16=x.l.val by dsimp [n];omega, show n/4096%4096=x.leaf by dsimp [n];omega,
    show n/2^24%256=x.col by dsimp [n];omega,show n/2^32%256=j by dsimp [n];omega] at dec
  rw [addr] at dec
  exact one_parent x j hj q f dec

def Floor (x:Chain) (k:Nat) (seen:Record Vertex):Prop:=∀n,n<k→seen (x.vertex n)=none

theorem Floor.initial (t:Table Vertex) (x:Chain):Floor x x.cap (opened t):=x.absent t

theorem Floor.record [DecidableEq Vertex] {x:Chain} {k:Nat} {seen:Record Vertex} (pre:Floor x k seen)
    (bound:k≤x.cap) (t:Table Vertex) (ok:Sound t seen) (paired:Query→Bool) (q:Query):
    Floor x k ((action paired decodePublic q seen).record t seen):=by
  intro n hn
  cases found:decodePublic q with
  | none=>simpa only [action,found,Action.record] using pre n hn
  | some f=>
    cases obs:inspect seen f.inputs with
    | different=>simpa only [action,found,obs,Action.record] using pre n hn
    | guess i v=>simpa only [action,found,obs,Action.record] using pre n hn
    | known=>
      have neq:x.vertex n≠f.site:=by
        intro eq
        cases n with
        | zero=>
          rw [decoded_site _ _ found] at eq
          contradiction
        | succ j=>
          have limit:x.cap≤65:=(cap_bounds ..).2
          obtain ⟨p,hp,pos⟩:=decoded_parent x j (by omega) q f found eq.symm
          obtain ⟨v,present,_⟩:=(inspect_known ok obs p hp).1
          rw [pos,pre j (by omega)] at present
          contradiction
      simpa only [action,found,obs,Action.record,Function.update_of_ne neq] using pre n hn

#print axioms decoded_parent
#print axioms Floor.record
end
end ShrincsGolfCandidate.Caps2833.Security.Hydrate
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Hydrate
open ShrincsGolf Logical Blind PublicPlant PacketWords
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
open scoped Classical

theorem Floor.weaken {x:Chain} {k d:Nat} {s:Record Vertex} (h:Floor x k s) (cut:d≤k):Floor x d s:=
 fun _ small=>h _ (small.trans_le cut)

theorem Floor.expose [DecidableEq Vertex] {x:Chain} {k d:Nat} {s:Record Vertex} (h:Floor x k s)
    (t:Table Vertex) (xs:List Vertex) (cut:d≤k) (history:∀j,j<d→x.vertex j∉xs):
    Floor x d (install t xs s):=by
 intro j lt;simp only [install,if_neg (history j lt),h j (lt.trans_le cut)]

theorem strict_digit (r:Bool) (l:Fin 4) (rank:Nat) (valid:rank<(params r l.val).words):
    ∃i:Fin (params r l.val).len,digits (params r l.val) rank i.val<(params r l.val).cap i.val:=by
  by_contra! h
  have two:1<(params r l.val).words:=by cases r <;>fin_cases l <;>decide
  have all (v:Nat) (good:v<(params r l.val).words):v=rank:=RankBinding.dominated r l v rank good valid
    (fun i=>(digits_le r l v i).trans (h i))
  have a:=all 0 (by omega)
  have b:=all 1 two
  omega

theorem first_queried {x:Chain} {j:Nat} (bound:j<x.cap) (q:Query) (f:Frame Vertex)
    (dec:decodePublic q=some f) (eq:f.site=x.vertex (j+1)) (seen:Record Vertex)
    (origins:∀v∈f.inputs,Visible seen v):seen (x.vertex j)≠none:=by
  have h:x.cap≤65:=(cap_bounds ..).2
  obtain ⟨p,belongs,siteEq⟩:=decoded_parent x j (by omega) q f dec eq
  obtain ⟨v,present,_⟩:=origins p belongs
  rw [←siteEq,present]
  exact Option.some_ne_none _

/-- Monitored first active SHA call for a genuine WOTS opening, at its supplied digit. -/
def CutsRead (p:Position) (l:Fin 4) (rank:Nat) (seen:Record Vertex):Prop:=
 ∀i:Fin (params (route p) l.val).len,
 let d:=digits (params (route p) l.val) rank i.val
 d < (params (route p) l.val).cap i.val →
 ∃q f,decodePublic q=some f ∧ f.site=(actual p l i).vertex (d+1) ∧ ∀v∈f.inputs,Visible seen v

theorem observed (p:Position) (l:Fin 4) (rank:Nat) (seen:Record Vertex) (hw:CutsRead p l rank seen)
    (i:Fin (params (route p) l.val).len) (proper:digits (params (route p) l.val) rank i.val<(params (route p) l.val).cap i.val):
    seen ((actual p l i).vertex (digits (params (route p) l.val) rank i.val))≠none:=by
 obtain ⟨q,f,d,eq,vis⟩:=hw i proper
 exact first_queried (by rw [actual_cap];exact proper) q f d eq seen vis

theorem unsigned (p:Position) (l:Fin 4) (rank:Nat) (valid:rank<(params (route p) l.val).words)
    (seen:Record Vertex) (noneSigned:∀i:Fin (params (route p) l.val).len,Floor (actual p l i) ((params (route p) l.val).cap i.val) seen):
    ¬CutsRead p l rank seen:=by
 intro hit
 obtain ⟨i,proper⟩:=strict_digit _ _ _ valid
 exact observed p l rank seen hit i proper (noneSigned i _ proper)

theorem signed_dominates (p:Position) (l:Fin 4) (honest rank:Nat) (seen:Record Vertex) (reads:CutsRead p l rank seen)
    (oneSigned:∀i:Fin (params (route p) l.val).len,Floor (actual p l i) (digits (params (route p) l.val) honest i.val) seen):
    ∀i:Fin (params (route p) l.val).len,digits (params (route p) l.val) honest i.val ≤ digits (params (route p) l.val) rank i.val:=by
 intro i;by_contra! early
 have cap:=digits_le (route p) l honest i
 exact observed p l rank seen reads i (early.trans_le cap) (oneSigned i _ early)

theorem signed_target (p:Position) (l:Fin 4) (honest sibling v carry rank quotient:Nat)
    (good:honest<(params (route p) l.val).words) (found:readRank (params (route p) l.val) v=some (carry,rank))
    (sib:quotient*(params (route p) l.val).divisor+carry=sibling) (seen:Record Vertex) (reads:CutsRead p l rank seen)
    (oneSigned:∀i:Fin (params (route p) l.val).len,Floor (actual p l i) (digits (params (route p) l.val) honest i.val) seen):
    v=1+(sibling%(params (route p) l.val).divisor)*(params (route p) l.val).words+honest:=
 Wots.target_of_cut _ l honest sibling v carry rank quotient good found sib (signed_dominates p l honest rank seen reads oneSigned)

#print axioms unsigned
#print axioms signed_target
end
end ShrincsGolfCandidate.Caps2833.Security.Hydrate
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Hydrate
open ShrincsGolf Logical Blind PublicPlant PacketWords F5Caps2833
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section
open scoped Classical

def sameChain (x y:Chain):Prop:=x.l=y.l ∧ x.tree=y.tree ∧ x.leaf=y.leaf ∧ x.col=y.col

theorem vertex_index (x y:Chain) (hx:x.Real) (hy:y.Real) (i j:Nat) (ai:i≤x.cap) (bj:j≤y.cap) (eq:x.vertex i=y.vertex j):
    sameChain x y ∧ i=j:=by
 cases i with
 | zero=>cases j with
         | zero=>exact ⟨seed_index x y hx hy (Sum.inl.inj eq),rfl⟩
         | succ j=>contradiction
 | succ i=>
   cases j with
   | zero=>contradiction
   | succ j=>
     have xl:=x.l.isLt;have yl:=y.l.isLt;have xf:=x.leaf_bound;have yf:=y.leaf_bound
     have xc:=x.col_bound;have yc:=y.col_bound;have xt:=x.tree_bound;have yt:=y.tree_bound
     have xh:x.cap≤65:=(cap_bounds ..).2
     have yh:y.cap≤65:=(cap_bounds ..).2
     have ad:=Sum.inr.inj eq
     have h:=congrArg (fun z:PublicPlant.Address=>z.1.toNat) ad
     have t:=congrArg (fun z:PublicPlant.Address=>z.2.toNat) ad
     change (BitVec.ofNat 64 (24+256*x.l.val+4096*x.leaf+2^24*x.col+2^32*i)).toNat=
       (BitVec.ofNat 64 (24+256*y.l.val+4096*y.leaf+2^24*y.col+2^32*j)).toNat at h
     change (BitVec.ofNat 64 x.tree).toNat=(BitVec.ofNat 64 y.tree).toNat at t
     rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt xt,Nat.mod_eq_of_lt yt] at t
     rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at h
     exact ⟨⟨Fin.ext (by omega),t,by omega,by omega⟩,by omega⟩

structure Cut where
 chain:Chain
 phase:Nat
 real:chain.Real
 legal:phase≤chain.cap

def Cut.vertex (c:Cut):Vertex:=c.chain.vertex c.phase

def signed (p:Position) (l:Fin 4) (rank:Nat) (i:Fin (params (route p) l.val).len):Cut:=
 ⟨actual p l i,digits (params (route p) l.val) rank i.val,real_actual p l i,
  by rw [actual_cap];exact digits_le _ _ _ _⟩

def minimum (x:Chain) (old:Nat):List Cut→Nat
 | []=>old
 | c::cs=>minimum x (if sameChain x c.chain then min old c.phase else old) cs

theorem minimum_le (x:Chain) (base:Nat) (cs:List Cut):minimum x base cs≤base:=by
 induction cs generalizing base with
 | nil=>rfl
 | cons c cs ih=>
   unfold minimum
   apply (ih _).trans
   split <;>omega

theorem minimum_fresh (x:Chain) (base:Nat) (cs:List Cut) (fresh:∀c∈cs,¬sameChain x c.chain):minimum x base cs=base:=by
 induction cs generalizing base with
 | nil=>rfl
 | cons c cs ih=>
   rw [minimum,if_neg (fresh c (List.mem_cons_self ..)),ih]
   exact fun a h=>fresh a (List.mem_cons_of_mem _ h)

theorem minimum_floor [DecidableEq Vertex] (t:Table Vertex) (x:Chain) (hx:x.Real) (seen:Record Vertex) (k:Nat)
    (floor:Floor x k seen) (bound:k≤x.cap) (cs:List Cut):Floor x (minimum x k cs) (install t (cs.map Cut.vertex) seen):=by
  induction cs generalizing k seen with
  | nil=>simpa only [minimum,List.map_nil,install_nil] using floor
  | cons c cs ih=>
    simp only [minimum,List.map_cons,install_cons]
    let m:=if sameChain x c.chain then min k c.phase else k
    have low:m≤k:=by dsimp [m];split <;>omega
    refine ih _ _ ?_ (low.trans bound)
    intro i hi
    have ne:x.vertex i≠c.vertex:=by
      intro eq
      obtain ⟨same,pos⟩:=vertex_index x c.chain hx c.real i c.phase (by omega) c.legal eq
      have mval:m=min k c.phase:=if_pos same
      omega
    rw [Function.update_of_ne ne]
    exact floor i (hi.trans_le low)

#print axioms vertex_index
#print axioms minimum_floor
end
end ShrincsGolfCandidate.Caps2833.Security.Hydrate
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Hydrate
open ShrincsGolf Logical Blind PublicPlant PacketWords F5Caps2833
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 2048
noncomputable section
open scoped Classical

inductive Extra : Vertex→Prop
| publicWord (a:PublicPlant.Address) (tag:a.1.toNat%256≠24):Extra (.inr a)
| guard (d:Forest.Decoded) (r:Fin 12) (g j:Nat) (h:∃p,Reaches p ⟨0,512,j⟩ (guardQ d r g)):
    Extra (.inl (coordinate ⟨0,512,j⟩ (guardQ d r g) h))

private def first_tag (q:Query):Nat:=q.2.toNat%256

private theorem wots_tag (x:Chain):first_tag (x.seeds (0:SecretKey) 0)=45:=by
  simp only [first_tag,Chain.seeds,privateQuery,BitVec.toNat_ofNat]
  omega

private theorem guard_tag (d:Forest.Decoded) (r:Fin 12) (g:Nat):first_tag (guardQ d r g (0:SecretKey) 0)=46:=by
  simp only [first_tag,guardQ,Forest.privateQuery,Forest.frame,BitVec.toNat_ofNat]
  omega

theorem seed_not_extra (x:Chain):¬Extra (.inl x.seed):=by
 intro extra
 generalize he:(Sum.inl x.seed:Vertex)=v at extra
 cases extra with
 | publicWord _ _=>contradiction
 | guard d r g j h=>
   obtain ⟨q,eq⟩:=x.site_seed
   have e:coordinate x.loc x.seeds q=coordinate ⟨0,512,j⟩ (guardQ d r g) h:=eq.trans (Sum.inl.inj he)
   obtain ⟨_,_,same⟩:=coordinate_same q h e
   have c:=congrArg first_tag (same (0:SecretKey))
   rw [wots_tag,guard_tag] at c
   contradiction

theorem no_extra (x:Chain) (n:Nat):¬Extra (x.vertex n):=by
 cases n with
 | zero=>exact seed_not_extra x
 | succ n=>
   intro h
   cases h with
   | publicWord a tag=>
     apply tag
     change (BitVec.ofNat 64 (24+256*x.l.val+4096*x.leaf+2^24*x.col+2^32*n)).toNat%256=24
     rw [BitVec.toNat_ofNat];omega

theorem Floor.extra [DecidableEq Vertex] {x:Chain} {k:Nat} {s:Record Vertex} (h:Floor x k s) (t:Table Vertex)
    (xs:List Vertex) (only:∀v∈xs,Extra v):Floor x k (install t xs s):=
  h.expose t xs le_rfl (fun n _ inside=>no_extra x n (only _ inside))

theorem guard_arg (d:Forest.Decoded) (r:Fin 12) (g j:Nat) (i:SeedCoord) (e:guardWord d r g j=.seed i):
    Extra (.inl i):=by
 by_cases h:∃p,Reaches p ⟨0,512,j⟩ (guardQ d r g)
 · have coord:coordinate ⟨0,512,j⟩ (guardQ d r g) h=i:=by
     simpa only [guardWord,dif_pos h,Arg.seed.injEq] using e
   exact coord ▸ Extra.guard d r g j h
 · simp only [guardWord,dif_neg h] at e;contradiction

#print axioms no_extra
#print axioms Floor.extra
end
end ShrincsGolfCandidate.Caps2833.Security.Hydrate
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Hydrate
open ShrincsGolf Logical Blind PublicPlant PacketWords F5Caps2833 F5_2871.SecPlanting F5_2871.SecTransfer
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
open scoped Classical

def readCut : Nat→Sample→Nat
 | 0,v=>v.2.val
 | _+1,v=>project 113 v.1

theorem before_value (t:Table Vertex) (x:Chain) (n:Nat):
 readCut n (t (x.vertex n))=before (labelStart (familyAt t)) (publicAt t) x.l.val x.tree x.leaf x.col n:=by
 cases n with
 | zero=>
   obtain ⟨reach,seed⟩:=x.site_seed
   change (t (.inl x.seed)).2.val=fetch (familyAt t) x.loc x.seeds
   rw [seed_at t _ _ reach,seed]
 | succ j=>rfl

theorem cut_value (E:Finset Query) (all:structuredQueries⊆E) (t:Table Vertex) (base:Words E) (p:Position) (l:Fin 4)
    (steps:Nat→Nat) (i:Fin (params (route p) l.val).len) (bounded:steps i.val≤256):
    let h:=schemeHash E (familyAt t) (publicAt t) base
    (endpoints h (labelStart (familyAt t)) (route p) l.val (treeId p l) (leafId p l) steps)[i.val]?=
      some (readCut (steps i.val) (t ((actual p l i).vertex (steps i.val)))):=by
  dsimp only
  rw [endpoints,List.getElem?_ofFn,dif_pos i.isLt]
  apply congrArg some
  rw [before_value]
  let x:=actual p l i
  have bound:0+steps i.val≤256:=by omega
  have run:=chain_read E all (labelStart (familyAt t)) (schemeForest (familyAt t)) (publicAt t) base l.val
    (treeId p l) (leafId p l) i.val 0 (steps i.val) (by have:=l.isLt;omega)
    (real_bounds p l).2.1 (tree_domain p l) x.col_bound bound
  have head:before (labelStart (familyAt t)) (publicAt t) l.val (treeId p l) (leafId p l) i.val 0=labelStart (familyAt t) (route p) l.val (treeId p l) (leafId p l) i.val:=by rw [before,region_real,leafClass]
  rw [head,Nat.zero_add] at run
  exact run

theorem signed_values (E:Finset Query) (all:structuredQueries⊆E) (t:Table Vertex) (base:Words E)
    (p:Position) (l:Fin 4) (rank:Nat):
    let z:=params (route p) l.val
    let h:=schemeHash E (familyAt t) (publicAt t) base
    endpoints h (labelStart (familyAt t)) (route p) l.val (treeId p l) (leafId p l) (digits z rank)=
      List.ofFn (fun i:Fin z.len=>let n:=digits z rank i.val;readCut n (t ((actual p l i).vertex n))):=by
  dsimp only
  apply List.ext_getElem?
  intro i
  by_cases inside:i<(params (route p) l.val).len
  · rw [List.getElem?_ofFn,dif_pos inside]
    exact cut_value E all t base p l _ ⟨i,inside⟩ ((digits_le _ _ _ _).trans ((cap_bounds ..).2.trans (by decide)))
  · simp only [endpoints,List.getElem?_ofFn,dif_neg inside]

#print axioms cut_value
#print axioms signed_values
end
end ShrincsGolfCandidate.Caps2833.Security.Hydrate
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Hydrate
open ShrincsGolf Logical Blind PublicPlant PacketWords F5Caps2833
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
open scoped Classical

def firstQuery (t:Table Vertex) (x:Chain) (n:Nat):Query:=
 chainQuery x.l.val x.leaf x.tree x.col n (readCut n (t (x.vertex n)))

theorem first_frame (t:Table Vertex) (x:Chain) (n:Nat) (lt:n<256):
    ∃f,decodePublic (firstQuery t x n)=some f ∧ f.Matches t ∧ f.site=x.vertex (n+1):=by
  let q:=firstQuery t x n
  let a:=chainSite x.l.val x.leaf x.tree x.col n
  have addr:address q=a:=chain_address .. 
  have hl:x.l.val<16:=by have:=x.l.isLt;omega
  have rk:rank a=6100+n:=chain_rank _ _ _ _ _ hl x.leaf_bound x.col_bound lt
  have no:before (labelStart (familyAt t)) (earlier (publicAt t) a) x.l.val x.tree x.leaf x.col n=
           before (labelStart (familyAt t)) (publicAt t) x.l.val x.tree x.leaf x.col n:=
    before_smaller _ _ a _ _ _ _ _ hl x.leaf_bound x.col_bound lt.le rk.ge
  have match_:publicWire (labelStart (familyAt t)) (schemeForest (familyAt t)) (earlier (publicAt t) (address q)) (address q)=some q:=by
    rw [addr]
    unfold publicWire
    rw [chain_wire _ _ _ _ _ _ _ hl x.leaf_bound x.tree_bound x.col_bound lt,Option.orElse_some,no]
    exact congrArg some (congrArg (chainQuery x.l.val x.leaf x.tree x.col n) (before_value t x n).symm)
  obtain ⟨f,dec,good⟩:=(decoded_public t q).mpr match_
  exact ⟨f,dec,good,(decoded_site _ _ dec).trans (congrArg Sum.inr addr)⟩

theorem cuts_of_memo (t:Table Vertex) (res:Residual) (kind:Query→Form) (s:Cache Vertex)
    (origin:Origins t decodePublic kind res s) (p:Position) (l:Fin 4) (rank:Nat)
    (actual_reads:∀i:Fin (params (route p) l.val).len,
      let n:=digits (params (route p) l.val) rank i.val
      n<(params (route p) l.val).cap i.val → (s.memo (firstQuery t (actual p l i) n)).isSome):
    CutsRead p l rank s.seen:=by
 intro i;dsimp only;intro small
 let n:=digits (params (route p) l.val) rank i.val
 let x:=actual p l i
 let q:=firstQuery t x n
 have bound:n<256:=by have:= (cap_bounds (route p) l.val i.val).2;dsimp [n];omega
 obtain ⟨f,dec,good,where_⟩:=first_frame t x n bound
 obtain ⟨v,hv⟩:=Option.isSome_iff_exists.mp (actual_reads i small)
 exact ⟨q,f,dec,where_,((origin q v hv f dec).1 good).2⟩

#print axioms first_frame
#print axioms cuts_of_memo
end
end ShrincsGolfCandidate.Caps2833.Security.Hydrate
end
