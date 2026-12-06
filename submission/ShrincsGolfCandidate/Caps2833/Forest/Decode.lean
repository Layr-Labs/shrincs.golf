import ShrincsGolfCandidate.Caps2833.Semantics.Address
import ShrincsGolf.Oracle
import ShrincsGolfCandidate.Caps2833.Forest.Rows
import ShrincsGolfCandidate.Caps2833.PacketModel
import ShrincsGolfCandidate.Caps2833.Logical.Count
import ShrincsGolfCandidate.Caps2833.Forest.DigitFacts
import ShrincsGolfCandidate.Caps2833.Occupancy.RankBounds

set_option Elab.async false

section

namespace ShrincsGolfCandidate.Caps2833.Forest
open ShrincsGolf F5Caps2833.Address
set_option autoImplicit false
set_option exponentiation.threshold 1024

def frame (w0 w1 w2 w3 w4 w5 w6 w7 : Nat) : Query :=
  ⟨0,BitVec.ofNat 512 (w0 % 2^64 + 2^64*(w1 % 2^64 + 2^64*(w2 % 2^64 +
    2^64*(w3 % 2^64 + 2^64*(w4 % 2^64 + 2^64*(w5 % 2^64 +
    2^64*(w6 % 2^64 + 2^64*(w7 % 2^64))))))))⟩

def word64 (digest : BitVec 256) (i : Nat) : Nat := (digest.extractLsb' (64*i) 64).toNat

def seedQuery (sk : SecretKey) (msg : Message) : Query :=
  frame 2 0 (word64 sk 2) (word64 sk 3) (word64 msg 0) (word64 msg 1) (word64 msg 2) (word64 msg 3)

def hmsgQuery (salt : Nat) (msg : Message) : Query :=
  frame (3+256*(salt / 2^128)) 0 salt (salt / 2^64)
    (word64 msg 0) (word64 msg 1) (word64 msg 2) (word64 msg 3)

def initialSalt (digest : BitVec 256) : Nat :=
  word64 digest 0 + 2^64 * ((digest.toNat / 2^64) % 20310671369487515648)

def field (n off len : Nat) : Nat := (n >>> off) % 2^len

structure Decoded where
  route : Bool
  position : Position
  owner : Nat
  leaves : Fin 12 → Nat
  ranks : Fin 12 → Nat
  digits : Fin 12 → Nat → Nat

def positionOfFlat (n : Nat) (h : n < 170724950016) : Position :=
  (⟨n / 536870912, by omega⟩, ⟨n % 536870912, Nat.mod_lt _ (by decide)⟩)

theorem positionOfFlat_flat (n : Nat) (h : n < 170724950016) :
    flat (positionOfFlat n h) = n := by
  simp only [flat,positionOfFlat]
  omega

def rankBits (j : Nat) := ([10,9,9,9,9,15,9,9,12,12,12,13] : List Nat)[j]?.getD 0
def rankOffset (j : Nat) := ([0,10,19,28,37,36,46,55,0,12,24,51] : List Nat)[j]?.getD 0
def rankLane (j : Nat) := if j=5 ∨ 8≤j then 3 else 2
def gateSize (route : Bool) : Nat := if route then 1484 else 2367

def decode (digest : BitVec 256) : Option Decoded := Id.run do
  let a := word64 digest 0
  let b := word64 digest 1
  let x := a % 137438953472
  let route := decide (33285996544 ≤ x)
  if a / 137438953472 ≥ gateSize route then return none
  let p := if route then x+33285996544 else 2*x+b/9223372036854775808%2
  have hp : p < 170724950016 := by
    have bx : x < 137438953472 := Nat.mod_lt _ (by decide)
    simp only [p,route,decide_eq_true_eq]
    split <;> omega
  let ow := 3+route.toNat
  let high := b >>> (47+ow)
  let rank := fun j : Fin 12 =>
    field (word64 digest (rankLane j.val)) (rankOffset j.val) (rankBits j.val) +
      (field high j.val 1) * 2^(rankBits j.val)
  return some ⟨route,positionOfFlat p hp,field b 47 ow,
    fun j => field b (4*j.val) (if j.val=11 then 3 else 4),rank,
    fun j k => Rows.digit route j.val (rank j) k⟩

def rowCaps (route : Bool) (j : Nat) : List Nat :=
  match j with
  | 0 => [5,8,9,10]
  | 5 => if route then [5,6,7,6,8] else [5,6,6,6,8]
  | 9 => [6,8,8,4]
  | 11 => [7,8,10,16]
  | _ => [7,8,8,4]

def ownerAt (d : Decoded) : Nat → Nat
  | 0 => d.owner
  | n+1 => 16*(ownerAt d n % 16) + d.leaves ⟨n%12,Nat.mod_lt _ (by decide)⟩

structure Signed where
  decode : Decoded
  salt : Nat
  claim : BitVec 256
  openings : Fin (52 + decode.route.toNat) → Nat
  trials : Nat

end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate.SeedReduce
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

abbrev width : Nat := 18446744073709551616
abbrev modulus : Nat := 20310671369487515648
abbrev cutoff : Nat := 1863927295777964031
abbrev negLow : Nat := 16582816777931587584

def want (hi lo : Nat) : Bool := if hi=1 then decide (cutoff<lo) else decide (2≤hi)
def advance (acc bit : Nat) : Nat :=
  let v:=acc*2+bit
  if v<modulus then v else v-modulus

theorem comparator (hi lo : Nat) (hl : lo<width) :
    want hi lo=decide (modulus≤hi*width+lo) := by
  unfold width at hl ⊢
  unfold modulus
  by_cases hit : 20310671369487515648≤hi*18446744073709551616+lo
  · rw [decide_eq_true hit]
    by_cases h : hi=1
    · simp [want,h,cutoff];omega
    · simp [want,h];omega
  · rw [decide_eq_false hit]
    by_cases h : hi=1
    · simp [want,h,cutoff];omega
    · simp [want,h];omega

theorem update (acc bit : Nat) (inside : acc<modulus) (b : bit<2) :
    advance acc bit=(acc*2+bit)%modulus := by
  dsimp only [advance,modulus] at inside ⊢
  split <;> omega

theorem normalized (acc bit : Nat) (inside : acc<modulus) (b : bit<2) : advance acc bit<modulus := by
  rw [update acc bit inside b];exact Nat.mod_lt _ (by decide)

theorem shift_halves (hi lo bit : Nat) (l : lo<width) (h : hi*width+lo<modulus) (b : bit<2) :
    ((hi*2+lo/2^63)*width+(lo*2%width+bit))=(hi*width+lo)*2+bit ∧ lo*2%width+bit<width := by
  norm_num [width,modulus] at *;omega

theorem subtract_halves (hi lo : Nat) (l : lo<width) (v : hi*width+lo<2*modulus) :
    let sel:=want hi lo
    let lowAdd:=lo+(if sel then negLow else 0)
    let low:=lowAdd%width
    let high:=(hi+(if sel then width-2 else 0)+(if low<lo then 1 else 0))%width
    high*width+low=(hi*width+lo)%modulus := by
  dsimp only
  rw [comparator hi lo l]
  by_cases hit : modulus≤hi*width+lo
  · rw [decide_eq_true hit]
    simp only [if_true]
    split <;> norm_num [width,modulus,negLow] at * <;> omega
  · rw [decide_eq_false hit]
    simp only [Bool.false_eq_true,if_false,Nat.add_zero,Nat.mod_eq_of_lt l,Nat.lt_irrefl]
    rw [Nat.mod_eq_of_lt (Nat.lt_of_not_ge hit)]
    have hiSmall : hi<width := by norm_num [width,modulus] at *;omega
    rw [Nat.mod_eq_of_lt hiSmall]

theorem step_headNat (headNat : Nat) (word : Nat) (k : Nat) :
    advance (headNat%modulus) ((word/2^k)%2) =
      (headNat*2+(word/2^k)%2)%modulus := by
  have sm : headNat%modulus<modulus := Nat.mod_lt _ (by decide)
  rw [update _ _ sm (Nat.mod_lt _ (by decide))]
  exact (Nat.add_mod _ _ _).trans (by rw [Nat.mul_mod, Nat.mod_mod];simp [Nat.add_mod,Nat.mul_mod])

def reduceWord (word : Nat) (init : Nat) : Nat→Nat
  | 0=>init
  | k+1=>advance (reduceWord word init k) ((word/2^(63-k))%2)

theorem reduce_headNat (word init : Nat) (inside : init<modulus) (fit : word<width)
    (n : Nat) (hn : n≤64) : reduceWord word init n=(init*2^n+word/2^(64-n))%modulus := by
  induction n with
  | zero=>simp [reduceWord,Nat.div_eq_of_lt fit,Nat.mod_eq_of_lt inside]
  | succ k ih=>
    rw [reduceWord,ih (by omega),step_headNat]
    have sub : 64-k=(63-k)+1 := by omega
    have d : 64-(k+1)=63-k := by omega
    rw [sub,d,pow_succ]
    have tail : word/(2^(63-k)*2)=(word/2^(63-k))/2 := (Nat.div_div_eq_div_mul _ _ _).symm
    rw [tail,pow_succ]
    congr 1
    rw [←Nat.mul_assoc init (2^k) 2]
    omega

theorem reduce_word (word init : Nat) (inside : init<modulus) (fit : word<width) :
    reduceWord word init 64=(init*width+word)%modulus := by
  simpa using reduce_headNat word init inside fit 64 (by decide)

#print axioms subtract_halves
#print axioms reduce_word
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate.SeedReduce
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate.SeedReduce
set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 320000

def appendWord (a w : Nat) := (a*width+w)%modulus
theorem append_mod (a w : Nat) : appendWord (a%modulus) w=appendWord a w := by
  unfold appendWord
  simpa only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]

theorem high_words (d : BitVec 256) :
    appendWord (appendWord (appendWord 0 (word64 d 3)) (word64 d 2)) (word64 d 1) =
      (d.toNat/2^64)%modulus := by
  unfold appendWord
  simp only [Nat.zero_mul,Nat.zero_add]
  rw [←show ∀a b,(a*width+b)%modulus=(a%modulus*width+b)%modulus from fun a b=>(append_mod a b).symm]
  have small : word64 d 3<modulus := (d.extractLsb' (64*3) 64).isLt.trans (by decide : 2^64<modulus)
  rw [Nat.mod_eq_of_lt small]
  congr 1
  have room:=d.isLt
  simp only [word64]
  norm_num [width] at room ⊢
  omega

theorem initialSalt_words (d : BitVec 256) :
    word64 d 0 + width*appendWord (appendWord (appendWord 0 (word64 d 3)) (word64 d 2)) (word64 d 1) = initialSalt d := by
  rw [high_words]
  rfl
#print axioms high_words
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate.SeedReduce
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate.SeedMachine
open SeedReduce
set_option autoImplicit false
set_option maxHeartbeats 320000
def reductionPrefix (word init done : Nat) := (init*2^done+word/2^(64-done))%modulus

theorem prefix_next (word init done : Nat) (fit:word<width) (inside:init<modulus) (hd:done<64) :
    advance (reductionPrefix word init done) (word/2^(63-done)%2)=reductionPrefix word init (done+1) := by
  unfold reductionPrefix
  rw [←reduce_headNat word init inside fit done (Nat.le_of_lt hd),
    ←reduce_headNat word init inside fit (done+1) (by omega)]
  rfl

#print axioms prefix_next
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerGate.SeedMachine
end

section

namespace ShrincsGolfCandidate.Caps2833.Forest
open ShrincsGolf F5Caps2833.Address OracleComp OracleSpec
set_option autoImplicit false
set_option exponentiation.threshold 1024

/-- External node representation used by the wire codec. C has 113 low bits and M has 112. -/
def project (merkle : Bool) (x : BitVec 256) : Nat :=
  let width := if merkle then 112 else 113
  x.toNat % 2^width + 2^width * ((x.toNat / 2^128) % 36079)

def nodeQuery (pos tag left right : Nat) (top : Bool) : Query :=
  if top then
    frame tag pos left (left / 2^64) right (right / 2^64) 0 0
  else
    frame tag pos left ((left/2^64) % 2^62) right ((right/2^64) % 2^62)
      (left/2^126) (right/2^126)

def chainM {m : Type → Type} [Monad m] (ask : Query → m (BitVec 256)) (pos tag shift : Nat)
    (start node : Nat) : Nat → m Nat
  | 0 => pure node
  | n+1 => do
    let x ← ask (nodeQuery pos (tag+start*2^shift) node 0 false)
    chainM ask pos tag shift (start+1) (project false x) n

def rowDepth (r : Nat) := if r=11 then 3 else 4
def guarded (r : Nat) : Bool := decide (r=5 ∨ r=11)
def offset (r : Nat) := 4*r + (if 5<r then 1 else 0)

def openAt {n : Nat} (op : Fin n → Nat) (i : Nat) : Nat :=
  if h : i<n then op ⟨i,h⟩ else 0

def rowM {m : Type → Type} [Monad m] (ask : Query → m (BitVec 256)) (d : Decoded)
    (opening : Nat → Nat) (cur : Nat) (r : Fin 12) : m Nat := do
  let pos := flat d.position
  let depth := rowDepth r
  let guard := guarded r
  let lf := d.leaves r
  let tag := 256*r.val+4096*ownerAt d r
  let cap := fun k : Nat => (rowCaps d.route r)[k]?.getD 0
  let digit := d.digits r
  let off := offset r
  let g ← if guard then
    chainM ask pos (4+tag+lf*2^20) 24 (cap depth - digit depth) (opening off) (digit depth)
    else pure 0
  let first ← ask (nodeQuery pos (8+tag+lf*2^20) g cur false)
  (List.range depth).foldlM (fun val j => do
    let k := depth-1-j
    let idx := lf >>> j
    let side := idx ^^^ 1
    let prefixTag := 12+tag+k*2^20
    let a ← chainM ask pos (prefixTag+idx*2^23) 28 0 val (cap k)
    let b ← chainM ask pos (prefixTag+side*2^23) 28 (cap k-digit k)
      (opening (off+guard.toNat+k)) (digit k)
    let pair := if idx%2=0 then (a,b) else (b,a)
    let w ← ask (nodeQuery pos (16+tag+k*2^20+(idx/2)*2^23) pair.1 pair.2 false)
    pure (project false w)) (project false first)

def finishM {m : Type → Type} [Monad m] (ask : Query → m (BitVec 256)) (d : Decoded)
    (op : Nat → Nat) (j limit cur : Nat) : Nat → m (BitVec 256)
  | 0 => pure 0
  | n+1 => do
    let level := limit-1-j
    let idx := d.owner >>> j
    let pair := if idx%2=0 then (cur,op (49+j)) else (op (49+j),cur)
    let x ← ask (nodeQuery (flat d.position) (20+256*level+4096*(idx/2)) pair.1 pair.2 (decide (0<j)))
    if level=0 then pure x else finishM ask d op (j+1) limit (project true x) n

def verifyWith {m : Type → Type} [Monad m] (ask : Query → m (BitVec 256)) (d : Decoded)
    (openings : Fin (52+d.route.toNat) → Nat) : m (BitVec 256) := do
  let op := openAt openings
  let root ← (List.finRange 12).reverse.foldlM (rowM ask d op) 0
  let height := 3+d.route.toNat
  finishM ask d op 0 height root height

def verify (h : Hash) (d : Decoded) (openings : Fin (52+d.route.toNat) → Nat) : BitVec 256 :=
  verifyWith (m := Id) h d openings

def verifyM (d : Decoded) (openings : Fin (52+d.route.toNat) → Nat) : OracleComp HashSpec (BitVec 256) :=
  verifyWith (m := OracleComp HashSpec) (fun q => HashSpec.query q) d openings

end ShrincsGolfCandidate.Caps2833.Forest
end

section

namespace ShrincsGolfCandidate.Caps2833.Forest
open ShrincsGolf F5Caps2833.Address OracleComp OracleSpec
set_option autoImplicit false
set_option exponentiation.threshold 1024

abbrev Saved := List (Nat × Nat)

def privateQuery (sk : SecretKey) (pos row index : Nat) : Query :=
  frame (46+256*row+4096*index) pos (word64 sk 0) (word64 sk 1) 0 0 0 0

def guardTape {m : Type → Type} [Monad m] (ask : Query → m (BitVec 256)) (sk : SecretKey)
    (d : Decoded) (r : Fin 12) : m (Array Nat) := do
  if !guarded r.val then return #[]
  let groups := if r.val=5 then 8 else 4
  (List.range groups).foldlM (fun tape g => do
    let answers ← (List.range 258).foldlM (fun (vs : Array (BitVec 256)) j => do
      let x ← ask (privateQuery sk (flat d.position) r.val (258*g+j))
      pure (vs.push x)) #[]
    let atWord := fun i : Nat => answers[i]?.getD 0
    let low := PacketModel.plane atWord 0 226
    let high := PacketModel.plane atWord 226 32
    pure ((List.range 512).foldl (fun (acc : Array Nat) j =>
      acc.push (PacketModel.nodeOfPlanes 512 low high j)) tape)) #[]

def chainOpen {m : Type → Type} [Monad m] (ask : Query → m (BitVec 256))
    (pos tag shift n node : Nat) (save : Option (Nat × Nat)) : m (Nat × Saved) := do
  match save with
  | none => return (← chainM ask pos tag shift 0 node n,[])
  | some (slot,tap) =>
    let cut := min tap n
    let opened ← chainM ask pos tag shift 0 node cut
    let last ← chainM ask pos tag shift cut opened (n-cut)
    return (last,[(slot,opened)])

def treeM {m : Type → Type} [Monad m] (ask : Query → m (BitVec 256)) (d : Decoded)
    (r : Fin 12) (owner : Nat) (next guards : Array Nat) : Nat → Nat → m (Nat × Saved)
  | 0, idx => do
    let prefixTag := 256*r.val+4096*owner
    let dep := rowDepth r
    let position := flat d.position
    let cap := (rowCaps d.route r)[dep]?.getD 0
    let g ← if guarded r then
      chainOpen ask position (4+prefixTag+idx*2^20) 24 cap (guards[(owner*2^dep+idx)]?.getD 0)
        (if owner=ownerAt d r ∧ idx=d.leaves r then some (offset r,cap-d.digits r dep) else none)
      else pure (0,[])
    let child := if r.val=11 then 0 else next[(owner%16*16+idx)]?.getD 0
    let x ← ask (nodeQuery position (8+prefixTag+idx*2^20) g.1 child false)
    return (project false x,g.2)
  | height+1, idx => do
    let pos := flat d.position
    let k := rowDepth r-(height+1)
    let cap := (rowCaps d.route r)[k]?.getD 0
    let prefixTag := 256*r.val+4096*owner+k*2^20
    let extend := fun child (a : Nat × Saved) => do
      let want := owner=ownerAt d r ∧ child=((d.leaves r >>> height) ^^^ 1)
      let slot := offset r+(guarded r).toNat+k
      let (z,more) ← chainOpen ask pos (12+prefixTag+child*2^23) 28 cap a.1
        (if want then some (slot,cap-d.digits r k) else none)
      pure (z,a.2++more)
    let l ← treeM ask d r owner next guards height (2*idx)
    let l' ← extend (2*idx) l
    let b ← treeM ask d r owner next guards height (2*idx+1)
    let b' ← extend (2*idx+1) b
    let x ← ask (nodeQuery pos (16+prefixTag+idx*2^23) l'.1 b'.1 false)
    return (project false x,l'.2++b'.2)

def nOwners (d : Decoded) (r : Fin 12) : Nat :=
  if r.val=0 then 2^(3+d.route.toNat) else if r.val=1 then 16*2^(3+d.route.toNat) else 256

def signRow {m : Type → Type} [Monad m] (ask : Query → m (BitVec 256)) (sk : SecretKey)
    (d : Decoded) (s : Array Nat × Saved) (r : Fin 12) : m (Array Nat × Saved) := do
  let guards ← guardTape ask sk d r
  (List.range (nOwners d r)).foldlM (fun (acc : Array Nat × Saved) ow => do
    let (z,opened) ← treeM ask d r ow s.1 guards (rowDepth r) 0
    pure (acc.1.push z,opened++acc.2)) (#[],s.2)

def topBuild {m : Type → Type} [Monad m] (ask : Query → m (BitVec 256)) (d : Decoded)
    (j : Nat) (values : Array Nat) (opened : Saved) : Nat → m (BitVec 256 × Saved)
  | 0 => pure (0,opened)
  | n+1 => do
    let more := (49+j, values[((d.owner >>> j) ^^^ 1)]?.getD 0)::opened
    let (next,last) ← (List.range (2^n)).foldlM (fun (state : Array Nat × BitVec 256) i => do
      let x ← ask (nodeQuery (flat d.position) (20+256*n+4096*i)
        (values[(2*i)]?.getD 0) (values[(2*i+1)]?.getD 0) (decide (0<j)))
      pure (state.1.push (project true x),x)) (#[],0)
    if n=0 then return (last,more)
    topBuild ask d (j+1) next more n

def seekSalt {m : Type → Type} [Monad m] (ask : Query → m (BitVec 256)) (msg : Message)
    (initial i : Nat) : Nat → m (Option (Nat × Nat × Decoded))
  | 0 => pure none
  | n+1 => do
    let salt := initial ^^^ i
    let x ← ask (hmsgQuery salt msg)
    match decode x with
    | some d => pure (some (salt,i+1,d))
    | none => seekSalt ask msg initial (i+1) n

def signWith {m : Type → Type} [Monad m] (ask : Query → m (BitVec 256)) (sk : SecretKey) (msg : Message) :
    m (Option Signed) := do
  let seed ← ask (seedQuery sk msg)
  let some (salt,n,d) ← seekSalt ask msg (initialSalt seed) 0 (2^25)
    | return none
  let (row,inner) ← (List.finRange 12).reverse.foldlM (signRow ask sk d) (#[],[])
  let (root,all) ← topBuild ask d 0 row inner (3+d.route.toNat)
  let opening := fun (i : Fin (52+d.route.toNat)) =>
    ((all.find? (fun p => p.1=i.val)).map Prod.snd).getD 0
  return some ⟨d,salt,root,opening,n⟩

def sign (h : Hash) (sk : SecretKey) (msg : Message) : Option Signed :=
  signWith (m := Id) h sk msg

def signM (sk : SecretKey) (msg : Message) : OracleComp HashSpec (Option Signed) :=
  signWith (m := OracleComp HashSpec) (fun q => HashSpec.query q) sk msg

end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
open ShrincsGolf
set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 350000
private theorem id_bind {α β : Type} (x : Id α) (f : α → Id β) : (x >>= f) = f x := rfl
private theorem id_pure {α : Type} (x : α) : (pure x : Id α) = x := rfl

abbrev cLimit : Nat := 36079*2^113
abbrev mLimit : Nat := 36079*2^112
def limitAt (i : Nat) := if i<50 then cLimit else mLimit

theorem project_lt (m : Bool) (x : BitVec 256) : project m x < (if m then mLimit else cLimit) := by
  have hr:=Nat.mod_lt (x.toNat / 2^128) (by decide : 0<36079)
  cases m <;> simp only [project, Bool.false_eq_true, if_false, if_true,cLimit,mLimit] <;> omega

theorem chain_lt (h : Hash) (pos tag shift n node k : Nat) (hv : node<cLimit) :
    Id.run (chainM (m:=Id) h pos tag shift n node k) < cLimit := by
  induction k generalizing n node with
  | zero => exact hv
  | succ k ih => apply ih; exact project_lt false _

def BoundArray (a : Array Nat) (limit : Nat) : Prop := ∀ i : Nat, a[i]?.getD 0 < limit
def BoundSaved (s : Saved) : Prop := ∀ p ∈ s, p.2 < limitAt p.1

theorem bound_empty (n : Nat) (h : 0<n) : BoundArray #[] n := by simp [BoundArray,h]

theorem bound_push (a : Array Nat) (limit v : Nat) (ha : BoundArray a limit) (hv : v<limit) :
    BoundArray (a.push v) limit := by
  intro i
  rw [Array.getElem?_push]
  split <;> simp_all [BoundArray]

theorem fold_id_invariant {α β : Type} (P : β → Prop) (xs : List α) (f : β → α → Id β) (z : β)
    (hz : P z) (step : ∀ s a, P s → P (f s a)) : P (xs.foldlM f z) := by
  induction xs generalizing z with
  | nil => exact hz
  | cons a xs ih => exact ih (f z a) (step z a hz)

theorem fold_invariant {α β : Type} (P : β → Prop) (xs : List α) (f : β → α → β) (z : β)
    (hz : P z) (step : ∀ s a, P s → P (f s a)) : P (xs.foldl f z) := by
  induction xs generalizing z with
  | nil => exact hz
  | cons a xs ih => exact ih (f z a) (step z a hz)

theorem guardTape_lt (h : Hash) (sk : SecretKey) (d : Decoded) (r : Fin 12) :
    BoundArray (guardTape (m:=Id) h sk d r) cLimit := by
  unfold guardTape
  split
  · exact bound_empty _ (by decide)
  · apply fold_id_invariant (fun a => BoundArray a cLimit) _ _ #[] (bound_empty cLimit (by decide))
    intro tape g ht
    apply fold_invariant (fun a => BoundArray a cLimit) _ _ tape ht
    intro acc j ha
    apply bound_push _ _ _ ha
    simpa [PacketModel.radix,PacketModel.lowRadix,Nat.mul_comm] using PacketModel.nodeOfPlanes_lt 512 _ _ j

theorem saved_empty : BoundSaved [] := by simp [BoundSaved]
theorem saved_append {x y : Saved} (hx : BoundSaved x) (hy : BoundSaved y) : BoundSaved (x++y) := by
  intro p hp
  rcases List.mem_append.mp hp with hi|hi
  · exact hx _ hi
  · exact hy _ hi

theorem chainOpen_lt (h : Hash) (p tag shift cap node : Nat) (save : Option (Nat×Nat))
    (hv : node<cLimit) (hs : ∀ v∈save,v.1<50) :
    let out:=chainOpen (m:=Id) h p tag shift cap node save
    out.1<cLimit ∧ BoundSaved out.2 := by
  cases save with
  | none => exact ⟨chain_lt _ _ _ _ _ _ _ hv,saved_empty⟩
  | some v =>
    obtain ⟨slot,tap⟩:=v
    have hslot:=hs (slot,tap) (by simp)
    refine ⟨chain_lt _ _ _ _ _ _ _ (chain_lt _ _ _ _ _ _ _ hv),?_⟩
    intro q hq
    change q ∈ [(_, _)] at hq
    simp only [List.mem_singleton] at hq
    subst q
    simp only [limitAt, hslot, if_true]
    exact chain_lt _ _ _ _ _ _ _ hv

theorem slot_guards (r : Fin 12) : offset r < 50 := by fin_cases r <;> decide
theorem slot_inner (r : Fin 12) (n : Nat) : offset r+(guarded r).toNat+(rowDepth r-(n+1))<50 := by
  fin_cases r <;> simp [offset,guarded,rowDepth] <;> omega

theorem tree_bounds (h : Hash) (d : Decoded) (r : Fin 12) (ow : Nat) (next guards : Array Nat)
    (hg : BoundArray guards cLimit) (height idx : Nat) :
    let z:=treeM (m:=Id) h d r ow next guards height idx
    z.1<cLimit ∧ BoundSaved z.2 := by
  induction height generalizing idx with
  | zero =>
    by_cases hr : guarded r = true <;> simp only [treeM,hr,if_true,if_false,id_bind,id_pure]
    · refine ⟨project_lt false _,?_⟩
      apply (chainOpen_lt _ _ _ _ _ _ _ (hg _) ?_).2
      intro v hv
      split at hv
      · change some _=some v at hv; cases hv; exact slot_guards _
      · contradiction
    · exact ⟨project_lt false _,saved_empty⟩
  | succ n ih =>
    simp only [treeM,id_bind,id_pure]
    refine ⟨project_lt false _,saved_append (saved_append (ih (2*idx)).2 ?_) (saved_append (ih (2*idx+1)).2 ?_)⟩
    all_goals
      apply (chainOpen_lt _ _ _ _ _ _ _ (ih _).1 ?_).2
      intro v hv
      split at hv
      · change some _=some v at hv; cases hv; exact slot_inner _ _
      · contradiction

theorem row_bounds (h : Hash) (sk : SecretKey) (d : Decoded) (s : Array Nat × Saved) (r : Fin 12)
    (hs : BoundSaved s.2) : let z:=signRow (m:=Id) h sk d s r
    BoundArray z.1 cLimit ∧ BoundSaved z.2 := by
  simp only [signRow,id_bind,id_pure]
  apply fold_id_invariant (fun z : Array Nat × Saved => BoundArray z.1 cLimit ∧ BoundSaved z.2) _ _ (#[],s.2)
    ⟨bound_empty cLimit (by decide),hs⟩
  intro q ow hq
  have t:=tree_bounds h d r ow s.1 _ (guardTape_lt h sk d r) (rowDepth r) 0
  exact ⟨bound_push _ _ _ hq.1 t.1,saved_append t.2 hq.2⟩

#print axioms row_bounds
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
open ShrincsGolf
set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 250000

theorem decoded_limits (raw : BitVec 256) (d : Decoded) (hit : decode raw=some d) :
    d.owner < 2^(3+d.route.toNat) ∧ (∀ r : Fin 12, d.leaves r < 2^(rowDepth r)) ∧
      (∀ r : Fin 12, d.ranks r < 2^(rankBits r+1)) := by
  unfold decode at hit
  dsimp only [Id.run] at hit
  split at hit
  · contradiction
  · cases hit
    refine ⟨Nat.mod_lt _ (by positivity),?_,?_⟩
    · intro r
      exact Nat.mod_lt _ (by positivity)
    · intro r
      simp only [field,pow_succ]
      have hB := Nat.mod_lt (word64 raw (rankLane r.val) >>> rankOffset r.val) (by positivity : 0<2^rankBits r.val)
      have := Nat.mod_lt ((word64 raw 1 >>> (47+(3+(decide (33285996544≤word64 raw 0%137438953472)).toNat))) >>> r.val) (by decide : 0<2)
      interval_cases ((word64 raw 1 >>> (47+(3+(decide (33285996544≤word64 raw 0%137438953472)).toNat))) >>> r.val)%2 <;> simp_all <;> omega

theorem owner_count (d : Decoded) (r : Fin 12) : nOwners d r=Logical.Count.owners d.route r.val := by
  unfold nOwners Logical.Count.owners Logical.Count.rootOwners
  cases d.route <;> rfl

theorem owner_path (d : Decoded) (own : d.owner<2^(3+d.route.toNat))
    (leaves : ∀r : Fin 12, d.leaves r < 2^(rowDepth r)) (j : Fin 12) : ownerAt d j < nOwners d j := by
  rw [owner_count]
  have h : ∀ k, k<12 → ownerAt d k < Logical.Count.owners d.route k := by
    intro k;induction k with
    | zero => intro _;cases hr:d.route <;> simpa [ownerAt,Logical.Count.owners,Logical.Count.rootOwners,hr] using own
    | succ k ih =>
      intro hk
      let r : Fin 12:=⟨k%12,Nat.mod_lt _ (by decide)⟩
      have hh:=leaves r
      have bd : d.leaves r<16 := by unfold rowDepth at hh;split at hh <;> omega
      have step:=Logical.Count.childOwner_lt d.route k (ownerAt d k) (d.leaves r) (ih (by omega)) bd
      simpa only [ownerAt,Logical.Count.childOwner,Nat.mul_comm 16] using step
  exact h _ j.isLt

#print axioms decoded_limits
#print axioms owner_path
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
open ShrincsGolf F5Caps2833.Occupancy.Bounds
set_option autoImplicit false
set_option maxHeartbeats 250000

theorem decoded_digits (x : BitVec 256) (d : Decoded) (hit : decode x=some d) (r : Fin 12) :
    (∀ k < (rowCaps d.route r).length, d.digits r k≤(rowCaps d.route r)[k]?.getD 0) ∧
    ((List.range (rowCaps d.route r).length).map (d.digits r)).sum=rowWeight r := by
  have hb:=(decoded_limits _ _ hit).2.2 r
  have rc : 2^(rankBits r+1)=rankCount r := by fin_cases r <;> decide
  rw [rc] at hb
  have bounded := selected_in_range d.route r (d.ranks r) hb
  have h:=cellsCheck_correct (digits_checked d.route r) bounded
  have digits (k : Nat) : d.digits r k=Rows.digit d.route r (d.ranks r) k := by
    unfold decode at hit
    dsimp only [Id.run] at hit
    split at hit
    · contradiction
    · cases hit; rfl
  have caps : rowCaps d.route r=digitCaps d.route r := by fin_cases r <;> cases d.route <;> rfl
  let entries:=Rows.cells d.route r
  let index:=Rows.select entries.2 (d.ranks r) 12 0 entries.1
  let packed:=Rows.cell entries.2 index / 65536
  have readings : d.digits r=packedDigit packed := by
    funext k
    rw [digits k]
    simp only [Rows.digit,Rows.word,packedDigit,packed,index,entries]
  rw [caps,readings]
  exact h

#print axioms decoded_digits
end ShrincsGolfCandidate.Caps2833.Forest
end
