import ShrincsGolfCandidate.Caps2833.Security.ReadStep
import ShrincsGolfCandidate.Caps2833.Security.ForestFixed

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant
open ShrincsGolf ForestRecipe
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

def ForestRecipe.Node.narrow (n:Node) : Prop:=n.top=true→n.x.narrow=true ∧ n.y.narrow=true

private theorem outer_small (p:F5Caps2833.Address.Position) (level i:Nat) : (outerNode p level i).narrow := by
  unfold Node.narrow outerNode
  by_cases h:level+1=3+(Forest.canonical p).route.toNat <;>simp [h,outputFrom,Input.narrow]

private theorem guard_result {A:Type} {P:Prop} [Decidable P] (m:A) {n:A} (h : (do guard P;pure m : Option A)=some n) : m=n := by
  by_cases p:P <;>simp [guard,p] at h
  exact h

theorem candidate_narrow (a:Address) (n:Node) (selected:candidate a=some n) : n.narrow := by
  cases h:positionOf a.2.toNat with
  | none=>simp [candidate,h] at selected
  | some p=>
    simp only [candidate,h,Bind.bind,Option.bind] at selected
    split at selected
    next yes=>exact guard_result _ selected ▸ outer_small _ _ _ 
    next no=>
      split at selected
      next hr=>
        by_cases good:a.1.toNat/4096%256<Forest.nOwners (Forest.canonical p) ⟨_,hr⟩
        · simp only [guard,good,if_true,pure,Bind.bind,Option.bind] at selected
          split at selected
          all_goals first
            | contradiction
            | (split at selected <;>simp_all [guardNode,leafNode,chainNode,mergeNode,Node.narrow] <;>subst n <;>simp)
        · simp [guard,good] at selected
      next=>contradiction

theorem checked_narrow (a:Address) (n:Node) (sel:checkedNode rank a=some n) : n.narrow := by
  cases c:candidate a with
  | none=>simp [checkedNode,c,filterNode] at sel
  | some v=>
     simp only [checkedNode,c,filterNode] at sel
     split at sel
     next=>exact Option.some.inj sel ▸ candidate_narrow a v c
     next=>contradiction

#print axioms checked_narrow
end
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant
end

section

namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant
open ShrincsGolf Logical PacketWords Blind
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

def claims : List Arg → List Nat → Option Items
 | [],[]=>some []
 | a::xs,v::vs=>do let h←a.claim v;let t←claims xs vs;pure (h++t)
 | _,_=>none

theorem claims_iff (t:Table Vertex) (xs:List Arg) (v:List Nat) :
 (∃ps,claims xs v=some ps ∧ Matches t ps) ↔ xs.map (Arg.read t)=v := by
  induction xs generalizing v with
  | nil=>cases v <;>simp [claims,Matches]
  | cons a xs ih=>
    cases v with
    | nil=>simp [claims]
    | cons b ys=>
      have head:=claim_iff t a b
      have tail:=ih ys
      cases h:a.claim b with
      | none=>
        have ne : a.read t≠b:=fun e=>by simpa [h] using head.mpr e
        simp [claims,h,ne]
      | some p=>
        simp only [h,Option.some.injEq,exists_eq_left'] at head
        cases h':claims xs ys with
        | none=>
          have ne : xs.map (Arg.read t)≠ys:=fun e=>by simpa [h'] using tail.mpr e
          simp [claims,h,h',ne]
        | some q=>
          simp only [h',Option.some.injEq,exists_eq_left'] at tail
          have append : Matches t (p++q) ↔ Matches t p ∧ Matches t q := by
            simp only [Matches,List.mem_append,or_imp,forall_and]
          simpa only [claims,h,h',Bind.bind,Option.bind,pure,Option.some.injEq,exists_eq_left',List.map_cons,List.cons.injEq,
            append] using and_congr head tail

/-- The inferred width/digit vector is an output of a total parser, and the
other possibility is a malformed frame.  The decoder is independent of every
private packet and every planted SHA label. -/
def read {A:Type} (d:Vertex) (f:A→Query) (words:A→List Nat) (args:List Arg) (q:Query) : Option (Frame Vertex) := do
  let x←unpack f q
  let xs←claims args (words x)
  pure ⟨d,xs⟩

theorem read_matches {A:Type} (t:Table Vertex) (d:Vertex) (f:A→Query) (w:A→List Nat)
  (args:List Arg) (q:Query) (trueInput:A) (inj:Function.Injective f) (one:Function.Injective w)
  (real:args.map (Arg.read t)=w trueInput) :
  (∃fr,read d f w args q=some fr ∧ fr.Matches t) ↔ f trueInput=q := by
  constructor
  · rintro ⟨fr,r,h⟩
    cases dec:unpack f q with
    | none=>simp [read,dec] at r
    | some x=>
      cases out:claims args (w x) with
      | none=>simp [read,dec,out] at r
      | some ps=>
        simp [read,dec,out] at r
        subst fr
        have equal:= (claims_iff t args (w x)).mp ⟨ps,out,h⟩
        have original:=one (real.symm.trans equal)
        rw [original];exact unpack_sound dec
  · rintro rfl
    obtain ⟨ps,psEq,matched⟩:=(claims_iff t args _).mpr real
    exact ⟨⟨d,ps⟩,by simp [read,unpack_ok inj,psEq],matched⟩

#print axioms claims_iff
#print axioms read_matches
end
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant
open ShrincsGolf Logical Blind PacketWords ForestRecipe
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

abbrev Payload (m:Bool):=Fin (if m then 2^128 else 2^129) × Fin (if m then 2^128 else 2^129)

def forestWords (m:Bool) (x:Payload m):List Nat:=[x.1.val,x.2.val]
def forestWire (n:Node) (x:Payload n.top):Query:=Forest.nodeQuery (F5Caps2833.Address.flat n.p) n.tag x.1.val x.2.val n.top

private theorem words_inj (m:Bool): Function.Injective (forestWords m) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ eq
  have same:a.val=c.val ∧ b.val=d.val:=by simpa only [forestWords,List.cons.injEq,and_true] using eq
  exact Prod.ext (Fin.ext same.1) (Fin.ext same.2)

private theorem wire_inj (n:Node): Function.Injective (forestWire n) := by
  rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩ ⟨⟨c,hc⟩,⟨d,hd⟩⟩ eq
  unfold forestWire at eq
  generalize top:n.top=m at *
  cases m <;>simp only [Bool.false_eq_true,if_false,if_true,Forest.nodeQuery] at eq ha hb hc hd
  all_goals
    obtain ⟨_,_,u,v,w,x,y,z⟩:=ForestFrame.words eq
    exact Prod.ext (Fin.ext (show a=c by omega)) (Fin.ext (show b=d by omega))

def forestRead (a:Address) (n:Node) (q:Query) :=
  read (.inr a) (forestWire n) (forestWords n.top) [forestArg a n.x,forestArg a n.y] q

theorem forest_read_exact (t:Table Vertex) (a:Address) (n:Node) (q:Query) (safe:n.narrow) :
 (∃f,forestRead a n q=some f ∧ f.Matches t) ↔ n.query (guards (familyAt t)) (earlier (publicAt t) a)=q := by
  let left:=forestArg a n.x
  let right:=forestArg a n.y
  let real:Payload n.top:=(⟨left.read t,forest_arg_small t a n.x n.top (fun h=>(safe h).1)⟩,
    ⟨right.read t,forest_arg_small t a n.y n.top (fun h=>(safe h).2)⟩)
  have readEq:=read_matches t (.inr a) (forestWire n) (forestWords n.top) [left,right] q real (wire_inj n) (words_inj _) rfl
  exact readEq.trans (by simp only [forestWire,Node.query,real,left,right,forest_arg_read])

def forestDecode (q:Query) := (checkedNode rank (address q)).bind (fun n=>forestRead (address q) n q)

theorem forest_decode_exact (t:Table Vertex) (q:Query) :
 (∃f,forestDecode q=some f ∧ f.Matches t) ↔ requestFor rank (guards (familyAt t)) (earlier (publicAt t) (address q)) (address q)=some q := by
  cases eq:checkedNode rank (address q) with
  | none=>simp [forestDecode,requestFor,eq]
  | some n=>simpa only [forestDecode,requestFor,eq,Bind.bind,Option.bind,Option.map_some,Option.some.injEq]
       using forest_read_exact t (address q) n q (checked_narrow _ _ eq)

#print axioms forest_read_exact
#print axioms forest_decode_exact
end
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant
end

section

namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant
open ShrincsGolf Logical PacketWords Blind
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

private theorem word_bound (t:Table Vertex) (a:Arg) : a.read t<ChainSize := by
  cases a with
  | zero=>exact (by decide : 0<ChainSize)
  | seed i=>exact (t (.inl i)).2.isLt
  | step a=>exact project_lt 113 _
  | tree a=>exact (project_lt 112 _).trans_le (by decide : MerkleSize≤ChainSize)

def chainRead (a:Address) (l lf tree c j:Nat) := read (.inr a) (chainFrame l lf tree c j)
  (fun x=>[x.val]) [stepArg a l tree lf c j]

def leafRead (a:Address) (l lf tree:Nat) :=
  let z:=params (region l tree lf) l
  read (.inr a) (leafFrame l lf tree z.len) (fun v=>List.ofFn (fun i=>(v i).val))
    (List.ofFn (fun i:Fin z.len=>stepArg a l tree lf i.val (z.cap i.val)))

def mergeRead (a:Address) (l level j tree:Nat) :=read (.inr a) (mergeFrame l level j tree)
  (fun v=>[v.1.val,v.2.val]) [childArg a (rowSite l tree (level-1) (2*j)),childArg a (rowSite l tree (level-1) (2*j+1))]

theorem chain_read_exact (t:Table Vertex) (a:Address) (l lf tree c j:Nat) (q:Query) :
  (∃f,chainRead a l lf tree c j q=some f ∧ f.Matches t) ↔
  chainQuery l lf tree c j (before (labelStart (familyAt t)) (earlier (publicAt t) a) l tree lf c j)=q := by
  let x:=stepArg a l tree lf c j
  let real:ChainIn:=⟨x.read t,word_bound t x⟩
  have law:=read_matches t (.inr a) (chainFrame l lf tree c j) (fun x=>[x.val]) [x] q real (chainFrame_inj ..)
    (by intro a b eq;apply Fin.ext;simpa only [List.cons.injEq,and_true,true_and] using eq) rfl
  exact law.trans (by simp only [chainFrame,real,x,step_read])

private theorem leaf_words_inj (n:Nat) : Function.Injective (fun xs:LeafIn n=>List.ofFn (fun i=>(xs i).val)) := by
  intro a b e
  funext i;apply Fin.ext
  have p:=congrArg (fun ls:List Nat=>ls[i.val]?) e
  simpa only [List.getElem?_ofFn,i.isLt,dif_pos,Option.some.injEq,Fin.eta] using p

theorem leaf_read_exact (t:Table Vertex) (a:Address) (l lf tree:Nat) (q:Query) :
  (∃f,leafRead a l lf tree q=some f ∧ f.Matches t) ↔
   leafQuery l lf tree (ends (labelStart (familyAt t)) (earlier (publicAt t) a) l tree lf)=q := by
  let z:=params (region l tree lf) l
  let terms:=fun i:Fin z.len=>stepArg a l tree lf i.val (z.cap i.val)
  let real:LeafIn z.len:=fun i=>⟨(terms i).read t,word_bound t (terms i)⟩
  have len:z.len≤23:=by cases e:region l tree lf <;>unfold z params <;>simp only [e,Bool.false_eq_true,if_false,if_true] <;>split <;>decide
  have eq:(List.ofFn terms).map (Arg.read t)=List.ofFn (fun i=>(real i).val) := by rw [List.map_ofFn];rfl
  have law:=read_matches t (.inr a) (leafFrame l lf tree z.len) _ (List.ofFn terms) q real (leafFrame_inj _ _ _ _ len) (leaf_words_inj _) eq
  exact law.trans (by simp only [leafFrame,real,terms,ends,z,step_read])

private theorem merge_words_inj : Function.Injective (fun v:MerkleIn×MerkleIn=>[v.1.val,v.2.val]) := by
  intro a b e
  have eq : a.1.val=b.1.val ∧ a.2.val=b.2.val:=by simpa only [List.cons.injEq,and_true] using e
  exact Prod.ext (Fin.ext eq.1) (Fin.ext eq.2)

theorem merge_read_exact (t:Table Vertex) (a:Address) (l level j tree:Nat) (q:Query) :
  (∃f,mergeRead a l level j tree q=some f ∧ f.Matches t) ↔
  mergeQuery l level j tree (project 112 (earlier (publicAt t) a (rowSite l tree (level-1) (2*j))))
      (project 112 (earlier (publicAt t) a (rowSite l tree (level-1) (2*j+1))))=q := by
  let node:=fun b:Address=>(⟨project 112 (earlier (publicAt t) a b),project_lt 112 _⟩:MerkleIn)
  let left:=rowSite l tree (level-1) (2*j)
  let right:=rowSite l tree (level-1) (2*j+1)
  let terms:=[childArg a left,childArg a right]
  let real:MerkleIn×MerkleIn:=(node left,node right)
  have eq:terms.map (Arg.read t)=[real.1.val,real.2.val]:=by simp [terms,real,node,child_read]
  exact read_matches t (.inr a) (mergeFrame l level j tree) _ terms q real (mergeFrame_inj ..) merge_words_inj eq

#print axioms chain_read_exact
#print axioms leaf_read_exact
#print axioms merge_read_exact
end
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant
open ShrincsGolf Logical Blind PacketWords
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

/-- Dispatch on the actual first two SHA message words. Malformed queries, including
stray high bits or a wrong SHA frame length, must pass the same lossless decoder. -/
def htDecode (q:Query) : Option (Frame Vertex) :=
 let a:=address q
 let hdr:=a.1.toNat
 let tree:=a.2.toNat
 let l:=hdr/256%16
 let lf:=hdr/4096%4096
 if hdr%256=24 then chainRead a l lf tree (hdr/2^24%256) (hdr/2^32%256) q
 else if hdr%256=28 then leafRead a l lf (hdr/2^24) q
 else if hdr%256=32 then mergeRead a l (hdr/4096%16) (hdr/65536) tree q
 else none

theorem ht_decode_exact (t:Table Vertex) (q:Query) :
 (∃f,htDecode q=some f ∧ f.Matches t) ↔
 htWire (labelStart (familyAt t)) (earlier (publicAt t) (address q)) (address q)=some q := by
   unfold htDecode htWire fromHeader
   dsimp only
   by_cases ch:(address q).1.toNat%256=24
   · simp only [if_pos ch,Option.some.injEq];exact chain_read_exact ..
   · by_cases lf:(address q).1.toNat%256=28
     · simp only [if_neg ch,if_pos lf,Option.some.injEq];exact leaf_read_exact ..
     · by_cases me:(address q).1.toNat%256=32
       · simp only [if_neg ch,if_neg lf,if_pos me,Option.some.injEq];exact merge_read_exact ..
       · simp [ch,lf,me]

#print axioms ht_decode_exact
end
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant
open OracleSpec ShrincsGolf Logical Blind PacketWords ForestRecipe F5_2871.SecPlanting F5_2871.SecTransfer
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

def decodePublic (q:Query) := if forestKind ((address q).1.toNat%256) then forestDecode q else htDecode q

private theorem else_empty {A:Type} (x:Option A) : x.orElse (fun _=>none)=x := by cases x <;>rfl

private theorem forest_separate (i:Nat) (k:forestKind i=true) : i≠24 ∧ i≠28 ∧ i≠32 := by
   simp [forestKind] at k
   omega

theorem decoded_public (t:Table Vertex) (q:Query) :
 (∃f,decodePublic q=some f ∧ f.Matches t) ↔
 publicWire (labelStart (familyAt t)) (schemeForest (familyAt t)) (earlier (publicAt t) (address q)) (address q)=some q := by
  cases k:forestKind ((address q).1.toNat%256) with
  | false=>
    simpa only [decodePublic,k,if_false,Bool.false_eq_true,publicWire,schemeForest,else_empty]
       using ht_decode_exact t q
  | true=>
    obtain ⟨c,l,m⟩:=forest_separate _ k
    simpa only [decodePublic,k,if_true,publicWire,schemeForest,htWire,fromHeader,if_neg c,if_neg l,if_neg m,Option.orElse_none]
       using forest_decode_exact t q

private theorem read_at_site {A:Type} (d:Vertex) (f:A→Query) (w:A→List Nat) (args:List Arg) (q:Query) (out:Frame Vertex)
  (ok:read d f w args q=some out) : out.site=d := by
    cases ex:unpack f q with
    | none=>simp [read,ex] at ok
    | some x=>
      cases eq:claims args (w x) with
      | none=>simp [read,ex,eq] at ok
      | some ps=>simp [read,ex,eq] at ok;subst out;rfl

theorem decoded_site (q:Query) (f:Frame Vertex) (found:decodePublic q=some f) : f.site=.inr (address q) := by
   unfold decodePublic at found
   split at found
   next=>
      cases node:checkedNode rank (address q) with
      | none=>simp [forestDecode,node] at found
      | some n=>
        simp only [forestDecode,node,Bind.bind,Option.bind] at found
        exact read_at_site _ _ _ _ _ _ found
   next=>
      unfold htDecode at found;dsimp only at found
      split at found
      next=>exact read_at_site _ _ _ _ _ _ found
      next=>
         split at found
         next=>exact read_at_site _ _ _ _ _ _ found
         next=>split at found
               next=>exact read_at_site _ _ _ _ _ _ found
               next=>contradiction

/-- On every physical query the planted SHA table is precisely the blind
decoder's addressed label on a complete match, and its own residual otherwise. -/
theorem hash_read (E:Finset Query) (t:Table Vertex) (base:Words E) (q:E) :
 canonical t decodePublic (F5_2871.SecTransfer.extend E ∅ base) q.val=schemeHash E (familyAt t) (publicAt t) base q.val := by
   classical
   have residual : F5_2871.SecTransfer.extend E ∅ base q.val=base q := by
      simp only [F5_2871.SecTransfer.extend,QueryCache.empty_apply,Option.getD_none,dif_pos q.property]
   unfold schemeHash
   rw [painted_value]
   cases dec:decodePublic q.val with
   | none=>
      have no:=not_congr (decoded_public t q.val)
      have ne:=no.mp (by simp [dec])
      simp [canonical,dec,ne,residual]
   | some f=>
      have iff:=decoded_public t q.val
      simp only [dec,Option.some.injEq,exists_eq_left'] at iff
      by_cases good:f.Matches t
      · simp only [canonical,dec,if_pos good,if_pos (iff.mp good),decoded_site _ _ dec,publicAt]
      · simp only [canonical,dec,if_neg good,if_neg (fun e=>good (iff.mpr e)),residual]

#print axioms hash_read
end
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant
end
