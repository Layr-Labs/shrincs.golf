import ShrincsGolfCandidate.Caps2833.Forest.Properties

set_option Elab.async false

section

namespace ShrincsGolfCandidate.Caps2833.Forest
open ShrincsGolf F5Caps2833.Address
set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 400000
set_option maxRecDepth 8192
private theorem id_bind {α β : Type} (x : Id α) (f : α → Id β) : (x >>= f) = f x := rfl
private theorem id_pure {α : Type} (x : α) : (pure x : Id α) = x := rfl

theorem chain_add (h : Hash) (pos tag shift n node a b : Nat) :
    chainM (m:=Id) h pos tag shift n node (a+b)=
      chainM (m:=Id) h pos tag shift (n+a) (chainM (m:=Id) h pos tag shift n node a) b := by
  induction a generalizing n node with
  | zero => simp [chainM,id_pure]
  | succ a ih =>
    simp only [Nat.succ_add,chainM,id_bind]
    rw [ih]
    simp only [Nat.add_assoc,Nat.add_comm 1]

theorem chainOpen_value (h : Hash) (pos tag shift n node : Nat) (save : Option (Nat×Nat)) :
    (chainOpen (m:=Id) h pos tag shift n node save).1 = chainM (m:=Id) h pos tag shift 0 node n := by
  cases save with
  | none => rfl
  | some v =>
    obtain ⟨slot,tap⟩:=v
    have leq:=Nat.min_le_right tap n
    simpa only [chainOpen,id_bind,id_pure,Nat.zero_add,Nat.add_sub_of_le leq,Prod.fst] using
      (chain_add h pos tag shift 0 node (min tap n) (n-min tap n)).symm

theorem fold_rel {α β γ : Type} (P : β → γ → Prop) (xs : List α)
    (f : β → α → Id β) (g : γ → α → Id γ) (a : β) (b : γ) (hab : P a b)
    (step : ∀ x y v, P x y → P (f x v) (g y v)) : P (xs.foldlM f a) (xs.foldlM g b) := by
  induction xs generalizing a b with
  | nil => exact hab
  | cons v xs ih => exact ih _ _ (step _ _ _ hab)

theorem tree_value (h : Hash) (d e : Decoded) (rd : d.route=e.route) (pd : d.position=e.position)
    (r : Fin 12) (ow : Nat) (next guards : Array Nat) (height idx : Nat) :
    (treeM (m:=Id) h d r ow next guards height idx).1=
      (treeM (m:=Id) h e r ow next guards height idx).1 := by
  change Query → Id (BitVec 256) at h
  induction height generalizing idx with
  | zero =>
    cases hr : guarded r <;> simp only [treeM,id_bind,id_pure,hr,Bool.false_eq_true,if_true,if_false,chainOpen_value,rd,pd] <;> rw [pd] <;> simp only [chainOpen_value,rd,pd]
  | succ n ih =>
    simp only [treeM,id_bind,id_pure,chainOpen_value,rd,pd,ih]

theorem row_value (h : Hash) (sk : SecretKey) (d e : Decoded) (rd : d.route=e.route) (pd : d.position=e.position)
    (r : Fin 12) (x y : Array Nat×Saved) (hv : x.1=y.1) :
    (signRow (m:=Id) h sk d x r).1=(signRow (m:=Id) h sk e y r).1 := by
  have owners : nOwners d r=nOwners e r := by simp only [nOwners,rd]
  have guards : guardTape (m:=Id) h sk d r=guardTape (m:=Id) h sk e r := by unfold guardTape; rw [pd]
  simp only [signRow,id_bind,id_pure,owners,guards,hv]
  apply fold_rel (fun (v w : Array Nat×Saved) => v.1=w.1) _ _ _ (#[],x.2) (#[],y.2) rfl
  intro a b ow hab
  simp only [id_bind,id_pure,hab,tree_value h d e rd pd]

theorem layers_value (h : Hash) (sk : SecretKey) (d e : Decoded) (rd : d.route=e.route) (pd : d.position=e.position) :
    ((List.finRange 12).reverse.foldlM (signRow (m:=Id) h sk d) (#[],[])).1 =
      ((List.finRange 12).reverse.foldlM (signRow (m:=Id) h sk e) (#[],[])).1 :=
  fold_rel (fun (v w : Array Nat×Saved) => v.1=w.1) _ _ _ _ _ rfl (fun x y r eq=>row_value h sk d e rd pd r x y eq)

theorem top_value (h : Hash) (d e : Decoded) (pd : d.position=e.position)
    (j : Nat) (row : Array Nat) (a b : Saved) (n : Nat) :
    (topBuild (m:=Id) h d j row a n).1=(topBuild (m:=Id) h e j row b n).1 := by
  induction n generalizing j row a b with
  | zero => rfl
  | succ n ih =>
    simp only [topBuild,id_bind,id_pure,pd]
    rw [pd]
    split <;> first | rfl | exact ih _ _ _ _

def canonical (p : Position) : Decoded := ⟨decide (124≤p.1.val),p,0,fun _=>0,fun _=>0,fun _ _=>0⟩

def rootAt (h : Hash) (sk : SecretKey) (p : Position) : BitVec 256 :=
  let d := canonical p
  let row := ((List.finRange 12).reverse.foldlM (signRow (m:=Id) h sk d) (#[],[])).1
  (topBuild (m:=Id) h d 0 row [] (3+d.route.toNat)).1

theorem sign_root (h : Hash) (sk : SecretKey) (msg : Message) (f : Signed)
    (hs : sign h sk msg=some f) : f.claim=rootAt h sk f.decode.position := by
  have route := sign_route h sk msg f hs
  have seek := sign_seek h sk msg f hs
  unfold sign signWith at hs
  simp only [id_bind,id_pure,seek] at hs
  have claim := congrArg (fun z : Option Signed => z.map Signed.claim) hs
  simp only [Option.map_some,Option.some.injEq] at claim
  rw [←claim]
  let e:=canonical f.decode.position
  have rd : f.decode.route=e.route := route
  have pd : f.decode.position=e.position := rfl
  unfold rootAt
  have layers := layers_value h sk f.decode e rd pd
  rw [layers,rd]
  apply top_value h _ e pd

#print axioms sign_root
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
open ShrincsGolf F5Caps2833.Address
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option exponentiation.threshold 1024

/-- All private trees, selected siblings, and the final full digest for the specified
decoder output. This function can authenticate a decoder value that salt search never selected. -/
def authMaterial (h : Hash) (sk : SecretKey) (d : Decoded) :
    BitVec 256 × (Fin (52+d.route.toNat) → Nat) :=
  let layers := (List.finRange 12).reverse.foldlM (signRow (m:=Id) h sk d) (#[],[])
  let built := topBuild (m:=Id) h d 0 layers.1 layers.2 (3+d.route.toNat)
  (built.1,fun i => ((built.2.find? (fun p => p.1=i.val)).map Prod.snd).getD 0)

theorem auth_root (h : Hash) (sk : SecretKey) (d : Decoded)
    (route : d.route=decide (124≤d.position.1.val)) :
    (authMaterial h sk d).1=rootAt h sk d.position := by
  let e:=canonical d.position
  have rd : d.route=e.route := route
  have pd : d.position=e.position := rfl
  change (topBuild (m:=Id) h d 0 _ _ (3+d.route.toNat)).1=_
  unfold rootAt
  have layers := layers_value h sk d e rd pd
  rw [layers,rd]
  apply top_value h d e pd

theorem sign_authMaterial (h : Hash) (sk : SecretKey) (msg : Message) (f : Signed)
    (hs : sign h sk msg=some f) :
    (f.claim,f.openings)=authMaterial h sk f.decode := by
  have seek := sign_seek h sk msg f hs
  unfold sign signWith at hs
  have ib {α β : Type} (x : Id α) (f : α → Id β) : (x >>= f) = f x := rfl
  have ip {α : Type} (x : α) : (pure x : Id α) = x := rfl
  simp only [ib,ip,seek] at hs
  have e : (⟨f.decode,f.salt,(authMaterial h sk f.decode).1,(authMaterial h sk f.decode).2,f.trials⟩ : Signed)=f :=
    Option.some.inj hs
  apply Prod.ext
  · exact (congrArg Signed.claim e).symm
  · funext i
    have same := congrArg (fun q : Signed=>openAt q.openings i.val) e
    simpa only [openAt,dif_pos i.isLt] using same.symm

#print axioms auth_root
#print axioms sign_authMaterial
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
open ShrincsGolf
set_option autoImplicit false
set_option maxHeartbeats 150000

theorem chainOpen_capture (h : Hash) (pos tag shift n node slot digit : Nat) (bound : digit≤n) :
    let out := chainOpen (m:=Id) h pos tag shift n node (some (slot,n-digit))
    ∃ opened, out.2=[(slot,opened)] ∧
      chainM (m:=Id) h pos tag shift (n-digit) opened digit=out.1 ∧
      out.1=chainM (m:=Id) h pos tag shift 0 node n := by
  let opened := chainM (m:=Id) h pos tag shift 0 node (n-digit)
  refine ⟨opened,?_,?_,chainOpen_value _ _ _ _ _ _ _⟩
  · change [(slot,chainM (m:=Id) h pos tag shift 0 node (min (n-digit) n))]=[(slot,opened)]
    rw [Nat.min_eq_left (Nat.sub_le ..)]
  · change chainM (m:=Id) h pos tag shift (n-digit) opened digit =
      chainM (m:=Id) h pos tag shift (min (n-digit) n)
        (chainM (m:=Id) h pos tag shift 0 node (min (n-digit) n)) (n-min (n-digit) n)
    rw [Nat.min_eq_left (Nat.sub_le ..),show n-(n-digit)=digit by omega]

/-- At one selected binary-tree level the sibling cut and the verified child reconstruct
the two fully advanced children in their original left-to-right query order. -/
theorem sibling_cut (h : Hash) (pos base merge idx cap digit child sibling slot : Nat) (bd : digit≤cap) :
    let side:=idx ^^^ 1
    let extension:=fun (k x : Nat) => chainM (m:=Id) h pos (base+k*2^23) 28 0 x cap
    let pair:=if idx%2=0 then (extension idx child,extension side sibling) else (extension side sibling,extension idx child)
    let out:=chainOpen (m:=Id) h pos (base+side*2^23) 28 cap sibling (some (slot,cap-digit))
    ∃ v, out.2=[(slot,v)] ∧
      (let a:=extension idx child
       let b:=chainM (m:=Id) h pos (base+side*2^23) 28 (cap-digit) v digit
       project false (h (nodeQuery pos merge (if idx%2=0 then a else b) (if idx%2=0 then b else a) false))) =
      project false (h (nodeQuery pos merge pair.1 pair.2 false)) := by
  change Query → Id (BitVec 256) at h
  dsimp only
  obtain ⟨v,hv,more,last⟩:=chainOpen_capture h pos (base+(idx^^^1)*2^23) 28 cap sibling slot digit bd
  refine ⟨v,hv,?_⟩
  rw [more,last]
  by_cases even : idx%2=0 <;> simp only [even,if_true,if_false]

#print axioms sibling_cut
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open ShrincsGolf Forest F5Caps2833.Address
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

abbrev Location := BitVec 64 × BitVec 64
def headerSite (tag pos : Nat) : Location := (.ofNat 64 tag,.ofNat 64 pos)

abbrev Guards := Forest.Decoded → Fin 12 → Array Nat

inductive Input
  | zero
  | guard (p : Position) (r : Fin 12) (i : Nat)
  | oracle (merkle : Bool) (atSite : Location)

def Input.read (z : Guards) (g : Location→BitVec 256) : Input → Nat
 | .zero=>0
 | .guard p r i=>(z (canonical p) r)[i]?.getD 0
 | .oracle merkle a=>project merkle (g a)

def Input.before (rank : Location→Nat) (a : Location) : Input → Bool
 | .oracle _ b=>decide (rank b<rank a)
 | _=>true

structure Node where
  tag : Nat
  p : Position
  top : Bool
  x : Input
  y : Input

def Node.query (z : Guards) (g : Location→BitVec 256) (n : Node) : Query :=
  nodeQuery (flat n.p) n.tag (n.x.read z g) (n.y.read z g) n.top

theorem Input.causal (rank : Location→Nat) (z : Guards) (g k : Location→BitVec 256)
    (a : Location) (agree : ∀ b,rank b<rank a→g b=k b) (x : Input) (before : x.before rank a=true) :
    x.read z g=x.read z k := by
  cases x with
  | zero=>rfl
  | guard p r i=>rfl
  | oracle w b=>exact congrArg (project w) (agree b (of_decide_eq_true before))

def leafTag (r o idx : Nat) := 8+256*r+4096*o+idx*2^20
def guardTag (r o idx step : Nat) := 4+256*r+4096*o+idx*2^20+step*2^24
def chainTag (r o col idx step : Nat) := 12+256*r+4096*o+col*2^20+idx*2^23+step*2^28
def mergeTag (r o col idx : Nat) := 16+256*r+4096*o+col*2^20+idx*2^23
def outerTag (level idx : Nat) := 20+256*level+4096*idx
def cap (p : Position) (r col : Nat) := ((rowCaps (canonical p).route r)[col]?).getD 0

def outputFrom (p : Position) (tag : Nat) (merkle : Bool := false) : Input := .oracle merkle (headerSite tag (flat p))

def guardNode (p : Position) (r : Fin 12) (o idx step : Nat) : Node :=
  ⟨guardTag r o idx step,p,false,
   if step=0 then .guard p r (o*2^(rowDepth r)+idx) else outputFrom p (guardTag r o idx (step-1)),.zero⟩

def leafNode (p : Position) (r : Fin 12) (o idx : Nat) : Node :=
  ⟨leafTag r o idx,p,false,
   if guarded r then outputFrom p (guardTag r o idx (cap p r (rowDepth r)-1)) else .zero,
   if r.val=11 then .zero else outputFrom p (mergeTag (r.val+1) (o%16*16+idx) 0 0)⟩

def chainNode (p : Position) (r : Fin 12) (o col idx step : Nat) : Node :=
  ⟨chainTag r o col idx step,p,false,
   if step>0 then outputFrom p (chainTag r o col idx (step-1)) else
   if col+1=rowDepth r then outputFrom p (leafTag r o idx) else outputFrom p (mergeTag r o (col+1) idx),.zero⟩

def mergeNode (p : Position) (r : Fin 12) (o col idx : Nat) : Node :=
  ⟨mergeTag r o col idx,p,false,outputFrom p (chainTag r o col (2*idx) (cap p r col-1)),
      outputFrom p (chainTag r o col (2*idx+1) (cap p r col-1))⟩

def outerNode (p : Position) (level idx : Nat) : Node :=
  let leaf:=level+1=3+(canonical p).route.toNat
  let child:=fun i=>if leaf then outputFrom p (mergeTag 0 i 0 0) else outputFrom p (outerTag (level+1) i) true
  ⟨outerTag level idx,p,decide (¬leaf),child (2*idx),child (2*idx+1)⟩

def positionOf (n : Nat) : Option Position :=
  if h : n/536870912<318 then some (⟨n/536870912,h⟩,⟨n%536870912,Nat.mod_lt _ (by decide)⟩) else none

theorem position_of_flat (p : Position) : positionOf (flat p)=some p := by
  rcases p with ⟨⟨top,ht⟩,⟨low,hl⟩⟩
  have div : (top*536870912+low)/536870912=top := by omega
  have rem : (top*536870912+low)%536870912=low := by omega
  simp [positionOf,flat,div,rem,ht]

def candidate (a : Location) : Option Node := do
  let p←positionOf a.2.toNat
  let t:=a.1.toNat
  let kind:=t%256
  let row:=t/256%16
  if kind=20 then
    let idx:=t/4096
    guard (row < 3+(canonical p).route.toNat ∧ idx < 2^row)
    return outerNode p row idx
  if hr : row < 12 then
    let r : Fin 12 := ⟨row,hr⟩
    let o:=t/4096%256
    guard (o<nOwners (canonical p) r)
    let dep:=rowDepth r
    match kind with
    | 4 =>
      let idx:=t/2^20%16
      let k:=t/2^24
      guard (guarded r ∧ idx<2^dep ∧ k<cap p r dep)
      return guardNode p r o idx k
    | 8 =>
      let idx:=t/2^20
      guard (idx<2^dep)
      return leafNode p r o idx
    | 12 =>
      let col:=t/2^20%8
      let idx:=t/2^23%32
      let k:=t/2^28
      guard (col<dep ∧ idx<2^(col+1) ∧ k<cap p r col)
      return chainNode p r o col idx k
    | 16 =>
      let col:=t/2^20%8
      let idx:=t/2^23
      guard (col<dep ∧ idx<2^col)
      return mergeNode p r o col idx
    | _ => none
  else none

end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end
