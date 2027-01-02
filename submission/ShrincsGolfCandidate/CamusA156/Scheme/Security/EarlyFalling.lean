-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Security.TraceUniform
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.GuardedRoots
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.PinsChronology
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.SheetReserve
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
set_option exponentiation.threshold 512
set_option maxHeartbeats 390000
set_option maxRecDepth 5300
section
noncomputable section
namespace A156.Early.Falling
open A156.Trace A156.Frequency A156.Early.Weighted
open scoped Classical
def choose : Nat→ Nat→ Nat
 | _,0=>1
 | 0,_ + 1=>0
 | n + 1,k + 1=>choose n k + choose n (k + 1)
def fact : Nat→ Nat
 | 0=>1
 | n + 1=>(n + 1) * fact n
section Prefix
variable {Q V R : Type}
def playPrefix (t : Nat) (h : Q→ V) : Plan Q V R→ List (Q × V)
 | .done _=>[]
 | .ask q k =>
  match t with
  | 0=>[]
  | t' + 1 => (q, h q) :: playPrefix t' h (k (h q))
end Prefix
section LogHelpers
variable {Q M G V : Type} [DecidableEq Q]
end LogHelpers
section TraceCounts
variable {Q M G V R : Type} [DecidableEq Q] [DecidableEq M]
variable {G_card F : Nat}
theorem mass_mono {A : Type} (xs : List A) {P Q : A→ Prop} (h : ∀ a ∈ xs,P a→ Q a) :
    mass xs P ≤ mass xs Q:=by
  rw [← wsum_ind_eq_mass,← wsum_ind_eq_mass]
  apply wsum_le
  intro a ha
  by_cases hp : P a
  · rw [if_pos hp,if_pos (h a ha hp)]
    exact Nat.le_refl _
  · rw [if_neg hp]
    exact Nat.zero_le _
section MainBounds
variable [DecidableEq G] [DecidableEq V]
end MainBounds
end TraceCounts
end A156.Early.Falling
end
end
section
namespace A156.Window
open A156.Trace A156.Sampling
abbrev Query:=(n : Nat) × BitVec (8 * (64 * (n+1)))
abbrev World:=Query→ Answer
abbrev Seen (R : Type):=List (Query × Answer) × R
variable {R : Type} (p : Plan Query Answer R) (h : World)
  (next : Seen R→ Query) (free : Fresh p h (next (play h p)))
include free
variable (keep : Seen R→ Mask) (target : Seen R→ Target)
theorem position (j : Position) :
  let s:=play h p
  let x:=next s
  let e:=visit (target s) j
  (∀ u v : Rest p h x × Fin (total j),plant e u=plant e v→ u=v) ∧
  (∀ g,(play g p=s∧Pass (keep (play g p)) (target (play g p)) (g (next (play g p))) ∧
     (readDraw (g (next (play g p)))).pos=j) ↔
   keep s j ∧ ∃ w : Rest p h x × Fin (total j),plant e w=g) :=
 lift_event next (fun s a ↦ Pass (keep s) (target s) a∧(readDraw a).pos=j)
  free _ _ (exact_position _ _ j)
end A156.Window
end
section
namespace A156.Paid
open A156.Trace A156.Window A156.Sampling
variable {A B : Type}
def link (p : Plan Query Answer A) (k : A→ Plan Query Answer B) :
  Plan Query Answer B :=
 match p with
 | .done r=>k r
 | .ask x f => .ask x (fun v ↦ link (f v) k)
theorem play_link (p : Plan Query Answer A) (k : A→ Plan Query Answer B) (h : World) :
  play h (link p k) =
   let u:=play h p
   let v:=play h (k u.2)
   (u.1 ++ v.1,v.2):=by
 induction p with
 | done a=>simp [link,play]
 | ask x f ih=>simp [link,play,ih]
abbrev Log:=List (Query × Answer)
def blocks (l : Log):=(l.map fun e ↦ e.1.1 + 1).sum
theorem link_calls (p : Plan Query Answer A) (k : A→ Plan Query Answer B) (h : World) :
  (play h (link p k)).1.length =
   (play h p).1.length + (play h (k (play h p).2)).1.length:=by
 simp [play_link]
theorem link_blocks (p : Plan Query Answer A) (k : A→ Plan Query Answer B) (h : World) :
  blocks (play h (link p k)).1 =
   blocks (play h p).1 + blocks (play h (k (play h p).2)).1:=by
 simp [blocks,play_link]
abbrev Message:=BitVec (8 * 32)
abbrev Signature:=BitVec (8 * 2745)
structure Record where
 message : Message
 output : Option Signature
 queries : Log
def returned (rs : List Record) (m : Message) (sig : Signature) : Prop :=
 ∃ r ∈ rs,r.message=m∧r.output=some sig
def signCalls (rs : List Record):=(rs.map fun r ↦ r.queries.length).sum
theorem all_paid (rs : List Record) (s : Nat)
  (floor : ∀ r ∈ rs,s ≤ r.queries.length) : s * rs.length ≤ signCalls rs:=by
 induction rs with
 | nil=>simp [signCalls]
 | cons r rs ih =>
  obtain ⟨a,b⟩:=List.forall_mem_cons.mp floor
  have h:=ih b
  simp only [signCalls,List.length_cons,Nat.mul_succ,List.map_cons,List.sum_cons] at *
  omega
def minCalls : Nat:=412 * 22 * 42
def lifetime : Nat:=2^40
def padded : Nat:=lifetime + 2^31 + 2^20
structure Paid (keygen : Log) (rs : List Record) (other Q : Nat) : Prop where
 key : minCalls ≤ keygen.length
 each : ∀ r ∈ rs,minCalls ≤ r.queries.length
 budget : keygen.length + signCalls rs + other ≤ Q
 lifetimeBound : rs.length ≤ lifetime
variable {keygen : Log} {rs : List Record} {other Q : Nat}
theorem requests (paid : Paid keygen rs other Q) :
  minCalls ≤ Q∧rs.length ≤ min lifetime (Q / minCalls - 1):=by
 have step:=all_paid _ _ paid.each
 obtain ⟨a,b,c,d⟩:=paid
 unfold minCalls at *
 omega
def early (Q : Nat) :=
 if Q ≤ 2^23 then 4 else if Q ≤ minCalls * lifetime then 9 else 2^31 + 2^20
end A156.Paid
end
section
noncomputable section
namespace A156.Finite
open A156.Trace A156.Frequency A156.Sampling A156.Window
open scoped Classical
variable {R : Type} (p : Plan Query Answer R) (h : World) (xs : List World)
  (next : Seen R→ Query) (free : Fresh p h (next (play h p)))
  (unif : Balanced xs (next (play h p)))
theorem uniform_at (D : List Query) (defaultWorld : World) (x : Query)
  (hx : x ∈ D) (nd : xs.Nodup)
  (complete : ∀ g,g ∈ xs ↔ ∀ y ∉ D,g y=defaultWorld y) :
  Balanced xs x:=by
 apply balanced_of_closed _ _ nd
 intro g mem a
 apply (complete _).mpr
 intro y hy
 have ne : y ≠ x:=fun eq ↦ hy (eq.symm ▸ hx)
 exact (show put g x a y=g y by simp [put,ne]).trans ((complete g).mp mem y hy)
include free unif
theorem full_mass :
  mass xs (fun g ↦ play g p=play h p) =
  2^256 * mass xs (fun g ↦ play g p=play h p∧g (next (play h p))=0):=by
 let e:=fun i : Fin (2^256) ↦ BitVec.ofFin i
 have inj : ∀ i j,e i=e j→ i=j:=fun _ _ eq ↦ congrArg BitVec.toFin eq
 have all (a : Answer) : ∃ i,e i=a:=⟨a.toFin,rfl⟩
 have b:=count_fibers xs (fun g ↦ play g p=play h p)
  (fun g ↦ g (next (play h p))) e inj _
  (fun a ↦ fresh_balance free unif a 0)
 simpa only [all,and_true] using b
theorem probability (event : Seen R→ Answer→ Prop) (selected : Prop)
  [Decidable selected] {n : Nat} (e : Fin n→ Answer)
  (row : (∀ i j,e i=e j→ i=j) ∧
   (∀ a,event (play h p) a ↔ selected ∧ ∃ i,e i=a)) :
  2^256 * mass xs (fun g ↦ play g p=play h p∧event (play g p) (g (next (play g p)))) =
  (if selected then n else 0) * mass xs (fun g ↦ play g p=play h p):=by
 rw [fresh_event next event free unif selected e row 0,full_mass p h xs next free unif]
 split <;> simp [Nat.mul_left_comm]
end A156.Finite
end
end
section
namespace A156.Flow
open A156.Trace A156.Sampling A156.Paid A156.Window
abbrev Secret:=BitVec 256
abbrev Key:=BitVec 128
abbrev Salt:=BitVec 97
abbrev Node:=BitVec 129
abbrev Pair:=Node × Node
abbrev Job (α : Type):=Plan Query Answer α
def seedOf (sk : Secret) : Key := sk.extractLsb' 128 128
def prfOf (sk : Secret) : Key := sk.extractLsb' 0 128
def saltOf (a : Answer) : Salt := a.extractLsb' 0 97
def salt (r : Salt) (i : Nat):=r + BitVec.ofNat 97 i
def one (x : Nat) : Query:=⟨0,BitVec.ofNat 512 x⟩
def secretMsg (k : Key) (m : Message):=one (2 + k.toNat * 2^64 + m.toNat * 2^192)
def hashMsg (r : Salt) (m : Message):=one (3 + r.toNat * 2^64 + m.toNat * 2^192)
def value (q : Query):=q.2.toNat
theorem salt_unique (r : Salt) {i j : Nat} (hi : i < 2^26) (hj : j < 2^26)
    (e : salt r i=salt r j) : i=j:=by
  have h:=(BitVec.add_right_inj r).mp e
  have k:=congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat] at k
  omega
theorem msg_bits (r : Salt) (m : Message) :
  value (hashMsg r m)=3 + r.toNat * 2^64 + m.toNat * 2^192:=by
 change (BitVec.ofNat 512 _).toNat=_
 rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
 have hr : r.toNat < 2^97:=r.isLt
 have hm : m.toNat < 2^256:=m.isLt
 omega
theorem msg_unique {r t : Salt} {m n : Message} (e : hashMsg r m=hashMsg t n) :
    r=t∧m=n:=by
  have z:=congrArg value e
  rw [msg_bits,msg_bits] at z
  have hr : r.toNat < 2^97:=r.isLt
  have ht : t.toNat < 2^97:=t.isLt
  constructor <;> apply BitVec.eq_of_toNat_eq <;> omega
theorem msg_prf (r : Salt) (m n : Message) (k : Key) : hashMsg r m ≠ secretMsg k n:=by
 intro e
 have z:=congrArg value e
 rw [msg_bits] at z
 change _=(BitVec.ofNat 512 (2 + k.toNat * 2^64 + n.toNat * 2^192)).toNat at z
 rw [BitVec.toNat_ofNat] at z
 omega
theorem no_repeat (r : Salt) (m : Message) {i j : Nat} (hi : i < 2^26) (hj : j < 2^26)
    (e : hashMsg (salt r i) m=hashMsg (salt r j) m) : i=j :=
  salt_unique r hi hj (msg_unique e).1
def positionWord (p : Position) :=
 p.f0.val + p.f1.val*2^9 + p.f2.val*2^19 + p.f3.val*2^28
def leafAt (p : Position) : Fin 4→ Nat
 | 0=>p.f0.val | 1=>p.f1.val | 2=>p.f2.val | _=>p.f3.val
def treeAt (p : Position) : Fin 4→ Nat
 | 0=>p.f1.val+1024*p.f2.val+524288*p.f3.val
 | 1=>p.f2.val+512*p.f3.val | 2=>p.f3.val | _=>0
def hdr (tag kind layer i j step mask : Nat) :=
 tag%256 + kind%16*2^8 + layer%16*2^12 + i%4096*2^16 +
 j%32*2^28 + step%128*2^33 + mask%2^24*2^40
def hi : List Node→ Nat
 | []=>0 | n::ns=>n.toNat / 2^128 + 2 * hi ns
def payload : List Node→ Nat
 | []=>0 | n::ns=>n.toNat % 2^128 + 2^128 * payload ns
def circuit (kind layer tree idx arg step : Nat) (ns : List Node) : Query :=
 let x:=hdr 0 kind layer idx arg step (hi ns) + tree%2^64*2^64 + payload ns*2^128
 if kind=2 then ⟨1,BitVec.ofNat 1024 x⟩ else one x
def rootKey (p : Pair):=circuit 3 3 0 0 8 0 [p.1,p.2]
def groupKey (seed : Key) (l t g j : Nat) :=
 one (hdr 1 0 l g j 0 0 + t%2^64*2^64 + seed.toNat*2^128)
def wotsKey (p : Position) (l : Fin 4) (pair : Pair) :=
 let nodes:=[pair.1,pair.2]
 one (4 + l.val*2^8 + leafAt p l*2^12 + hi nodes*2^48 +
  treeAt p l*2^64 + payload nodes*2^128)
def project (bits : Nat) (a : Answer) : Node :=
 BitVec.ofNat 129 (a.toNat%2^bits + (a.toNat/2^128%2^64%150)*2^bits)
def pkOf (a : Answer) : Key := a.extractLsb' 0 128
theorem circuit_length (k l t i j s : Nat) (ns : List Node) :
  (circuit k l t i j s ns).1=if k=2 then 1 else 0:=by
 simp only [circuit]
 split <;> rfl
end A156.Flow
end
section
namespace A156.Flow
open A156.Trace A156.Sampling A156.Paid A156.Window
variable {A B : Type}
def Exact (p : Job A) (calls units : Nat) : Prop :=
 ∀ h,(play h p).1.length=calls∧blocks (play h p).1=units
def query (q : Query) : Job Answer := .ask q .done
def series (f : Nat→ Job A) : Nat→ Nat→ Job (List A)
 | 0,_ => .done []
 | n+1,i=>link (f i) fun a=>link (series f n (i+1)) fun xs => .done (a::xs)
theorem exact_done (a : A) : Exact (.done a) 0 0:=by
 intro h
 simp [play,blocks]
theorem exact_query (q : Query) : Exact (query q) 1 (q.1+1):=by
 intro h
 simp [query,play,blocks]
theorem exact_link {p : Job A} {f : A→ Job B} {n u m v : Nat}
    (hp : Exact p n u) (hf : ∀ a,Exact (f a) m v) :
    Exact (link p f) (n+m) (u+v):=by
  intro h
  rw [link_calls,link_blocks,(hp h).1,(hp h).2,(hf _ h).1,(hf _ h).2]
  simp
theorem exact_series (f : Nat→ Job A) (n i a b : Nat) (hf : ∀ j,Exact (f j) a b) :
  Exact (series f n i) (n*a) (n*b):=by
 induction n generalizing i with
 | zero=>simp only [series,Nat.zero_mul]; exact exact_done _
 | succ n ih =>
  rw [series,Nat.succ_mul,Nat.succ_mul,Nat.add_comm (n*a),Nat.add_comm (n*b)]
  apply exact_link (hf i)
  intro x
  exact exact_link (ih (i+1)) (fun _=>exact_done _)
def chain (mk : Nat→ Node→ Query) : Nat→ Nat→ Node→ Job Node
 | 0,_,x => .done x
 | n+1,i,x => .ask (mk i x) fun y=>chain mk n (i+1) (project 121 y)
theorem chain_size (mk : Nat→ Node→ Query) (len : ∀ i x,(mk i x).1=0)
  (n i : Nat) (x : Node) : Exact (chain mk n i x) n n:=by
 intro h
 induction n generalizing i x with
 | zero=>simp [chain,play,blocks]
 | succ n ih =>
  have z:=ih (i+1) (project 121 (h (mk i x)))
  unfold blocks at z
  simp only [chain,play,List.length_cons,z.1,z.2,blocks,List.map_cons,List.sum_cons,len]
  exact ⟨trivial,Nat.add_comm 1 n⟩
def prime : Nat:=(0x12bffffffffffffb6<<<64)+1
def joinRaw : List Answer→ Nat
 | []=>0 | a::xs=>a.toNat + 2^256 * joinRaw xs
def poly (x : Nat) : Nat→ Nat→ Nat
 | 0,_=>0
 | n+1,a=>(a%prime+x*poly x n (a/prime))%prime
def start (v lf j : Nat) : Node:=BitVec.ofNat 129 (poly (22*(lf%4)+j+1) 9 v)
def ordinary (v lf j : Nat) :=
 chain (fun i a=>circuit 0 3 0 lf j i [a]) 42 0 (start v lf j)
def absorb (v lf : Nat) (xs : List Node) (j : Nat) :=
 chain (fun i a =>
  let k:=2*((41-i)%8)
  circuit 1 3 0 lf j i [a,xs.getD k 0,xs.getD (k+1) 0]) 42 0 (start v lf j)
def topPair (xs ms : List Node) (i : Nat) : Node × Node :=
 let k:=41-i
 if k < 2 then (ms.getD (2*k) 0,ms.getD (2*k+1) 0) else
   let j:=2*((k-2)%8)
   (xs.getD j 0,xs.getD (j+1) 0)
def topEnd (v lf : Nat) (xs ms : List Node) (j : Nat) :=
 chain (fun i a =>
  let z:=topPair xs ms i
  circuit 1 3 0 lf j i [a,z.1,z.2]) 42 0 (start v lf j)
def topLeaf (v lf : Nat) : Job Node :=
 link (series (ordinary v lf) 15 0) fun xs =>
  link (series (absorb v lf xs) 4 15) fun ms =>
   link (series (topEnd v lf xs ms) 3 19) fun ys =>
    .ask (circuit 12 3 0 lf 0 0 ys) fun ans => .done (project 120 ans)
def topGroup (s : Key) (g : Nat) : Job (List Node) :=
 link (series (fun j=>query (groupKey s 3 0 g j)) 5 0) fun xs =>
  series (fun j=>topLeaf (joinRaw xs) (4*g+j)) 4 0
def topRows (s : Key) : Job (List Node) :=
 link (series (topGroup s) 103 0) fun gs => .done gs.flatten
theorem ordinary_size (v lf j : Nat) : Exact (ordinary v lf j) 42 42 :=
 chain_size _ (fun _ _=>rfl) _ _ _
theorem absorb_size (v lf : Nat) (xs : List Node) (j : Nat) :
  Exact (absorb v lf xs j) 42 42:=chain_size _ (fun _ _=>rfl) _ _ _
theorem topEnd_size (v lf : Nat) (xs ms : List Node) (j : Nat) :
  Exact (topEnd v lf xs ms j) 42 42:=chain_size _ (fun _ _=>rfl) _ _ _
theorem leaf_size (v lf : Nat) : Exact (topLeaf v lf) 925 925:=by
 unfold topLeaf
 refine exact_link (m:=295) (v:=295) (exact_series _ _ _ _ _ (ordinary_size v lf)) ?_
 intro xs
 refine exact_link (m:=127) (v:=127) (exact_series _ _ _ _ _ (absorb_size v lf xs)) ?_
 intro ms
 refine exact_link (m:=1) (v:=1) (exact_series _ _ _ _ _ (topEnd_size v lf xs ms)) ?_
 intro ys h
 simp only [play,blocks,List.length_cons,List.length_nil,List.map_cons,List.sum_cons,
  List.map_nil,List.sum_nil,circuit_length]
 decide
theorem group_size (s : Key) (g : Nat) : Exact (topGroup s g) 3705 3705:=by
 unfold topGroup
 refine exact_link (n:=5) (u:=5) (m:=3700) (v:=3700) ?_ ?_
 · exact exact_series _ 5 0 1 1 (fun j=>exact_query (groupKey s 3 0 g j))
 · exact fun xs=>exact_series _ 4 0 925 925 (fun j=>leaf_size (joinRaw xs) (4*g+j))
theorem table_size (s : Key) : Exact (topRows s) 381615 381615 :=
 exact_link (exact_series _ 103 0 _ _ (group_size s)) (fun _=>exact_done _)
end A156.Flow
end
section
noncomputable section
namespace A156.Finite
open A156.Trace A156.Frequency A156.Sampling A156.Window
open scoped Classical
variable {R : Type} (p : Plan Query Answer R) (h : World) (xs : List World)
  (next : Seen R→ Query) (free : Fresh p h (next (play h p)))
  (unif : Balanced xs (next (play h p)))
  (keep : Seen R→ Mask) (target : Seen R→ Target)
include free unif
theorem position_count (j : Position) :
  2^256 * mass xs (fun g ↦ play g p=play h p ∧
   Pass (keep (play g p)) (target (play g p)) (g (next (play g p))) ∧
   (readDraw (g (next (play g p)))).pos=j) =
  (if keep (play h p) j then slots j * unitMass else 0) *
   mass xs (fun g ↦ play g p=play h p):=by
 simpa only [position_mass,unitMass] using
  probability p h xs next free unif
   (fun s a ↦ Pass (keep s) (target s) a∧(readDraw a).pos=j)
   (keep (play h p) j) (visit (target (play h p)) j)
   (exact_position _ _ j)
end A156.Finite
end
end
section
noncomputable section
namespace A156.Counts
open A156.Trace A156.Frequency A156.Sampling A156.Window
open scoped Classical
variable {A B : Type} {xs : List A}
theorem mono {p q : A→ Prop} (h : ∀ x,p x→ q x) :
    mass xs p ≤ mass xs q:=by
  apply List.countP_mono_left
  simp only [decide_eq_true_eq]
  exact fun x _ ↦ h x
theorem union (p q : A→ Prop) :
  mass xs (fun x ↦ p x∨q x) ≤ mass xs p + mass xs q:=by
 have eq : mass xs (fun x ↦ p x∨q x)=mass xs p + mass xs (fun x ↦ ¬ p x∧q x):=by
  rw [← mass_sum xs p _ (fun _ h d ↦ d.1 h)]
  apply mass_congr
  intro x
  by_cases hp : p x <;> simp [hp]
 rw [eq]
 exact Nat.add_le_add_left (mono (fun _ a ↦ a.2)) _
theorem split (p q : A→ Prop) :
  mass xs (fun x ↦ p x∧q x) + mass xs (fun x ↦ p x ∧ ¬ q x)=mass xs p:=by
 rw [← mass_sum xs _ _ (fun _ h d ↦ d.2 h.2)]
 apply mass_congr
 intro x
 by_cases h : q x <;> simp [h]
theorem any_le (p : B→ A→ Prop) (bs : List B) (z n : Nat)
  (h : ∀ b,z * mass xs (p b) ≤ n) :
  z * mass xs (fun x ↦ ∃ b ∈ bs,p b x) ≤ bs.length*n:=by
 induction bs with
 | nil=>simp [mass]
 | cons b bs ih =>
  have eq : mass xs (fun x ↦ ∃ j ∈ b::bs,p j x) =
    mass xs (fun x ↦ p b x ∨ ∃ j ∈ bs,p j x):=by
   apply mass_congr
   intro x
   simp
  rw [eq,List.length_cons,Nat.succ_mul,Nat.add_comm]
  exact Nat.le_trans (Nat.mul_le_mul_left z (union (xs:=xs) (p b) (fun x ↦ ∃ j ∈ bs,p j x)))
   (by rw [Nat.mul_add]; exact Nat.add_le_add (h b) ih)
theorem each_message {p : A156.Paid.Message→ A→ Prop} {k n : Nat}
    (h : ∀ b,2^(k+256) * mass xs (p b) ≤ n) :
    2^k * mass xs (fun x ↦ ∃ b,p b x) ≤ n:=by
  have bound:=any_le (xs:=xs) (fun i : Fin (2^256) ↦ p (BitVec.ofFin i))
    (List.finRange (2^256)) (2^(k+256)) n (fun _ ↦ h _)
  have eq : mass xs (fun x ↦ ∃ i ∈ List.finRange (2^256),p (BitVec.ofFin i) x) =
      mass xs (fun x ↦ ∃ b,p b x):=by
    apply mass_congr
    intro x
    exact ⟨fun ⟨i,_,hx⟩ ↦ ⟨_,hx⟩,fun ⟨b,hb⟩ ↦ ⟨b.toFin,List.mem_finRange _,hb⟩⟩
  rw [eq,List.length_finRange,Nat.pow_add,Nat.mul_comm (2^k),Nat.mul_assoc] at bound
  exact Nat.le_of_mul_le_mul_left bound (by decide)
theorem names (xs : List B) : ∃ bs : List B,bs.Nodup ∧ ∀ b ∈ xs,b ∈ bs:=by
 induction xs with
 | nil=>exact ⟨[],by simp⟩
 | cons a xs ih =>
   obtain ⟨bs,nd,h⟩:=ih
   by_cases mem : a ∈ bs
   · exact ⟨bs,nd,by simpa using And.intro mem h⟩
   · exact ⟨a::bs,List.nodup_cons.mpr ⟨mem,nd⟩,by
       intro b hb
       rcases List.mem_cons.mp hb with eq | prev
       · exact List.mem_cons.mpr (.inl eq)
       · exact List.mem_cons.mpr (.inr (h b prev))⟩
theorem stratify (tag : A→ B) (p q : A→ Prop) (z : Nat)
  (each : ∀ b,z * mass xs (fun x ↦ tag x=b∧p x) ≤
   mass xs (fun x ↦ tag x=b∧q x)) :
  z * mass xs p ≤ mass xs q:=by
 let atS:=fun bs : List B ↦ fun r : A→ Prop ↦ fun x ↦ tag x ∈ bs∧r x
 have step (b : B) (bs : List B) (no : b ∉ bs) (r : A→ Prop) :
   mass xs (atS (b::bs) r)=mass xs (fun x ↦ tag x=b∧r x) + mass xs (atS bs r):=by
  rw [← mass_sum xs (fun x ↦ tag x=b∧r x) (atS bs r) (fun _ h d ↦ no (h.1 ▸ d.1))]
  apply mass_congr
  intro x
  simp [atS,or_and_right]
 have claim (bs : List B) (nd : bs.Nodup) : z * mass xs (atS bs p) ≤ mass xs (atS bs q):=by
  induction bs with
  | nil=>simp [atS,mass]
  | cons b bs ih =>
   obtain ⟨no,tail⟩:=List.nodup_cons.mp nd
   rw [step b bs no p,step b bs no q,Nat.mul_add]
   exact Nat.add_le_add (each b) (ih tail)
 obtain ⟨bs,nd,all⟩:=names (xs.map tag)
 have eq (r : A→ Prop) : mass xs (atS bs r)=mass xs r:=by
  apply List.countP_congr
  intro x hx
  simp [atS,all (tag x) (List.mem_map.mpr ⟨x,hx,rfl⟩)]
 simpa only [eq] using claim bs nd
end A156.Counts
end
end
section
noncomputable section
namespace A156.P2
open A156.Trace A156.Frequency A156.Window A156.Paid A156.Sampling
open scoped Classical
def predBool {α : Type} (P : α → Prop) (a : α) : Bool :=
  @decide (P a) (Classical.propDecidable _)
theorem predBool_pos {α : Type} {P : α → Prop} {a : α} (h : P a) : predBool P a=true:=by
  unfold predBool; exact decide_eq_true h
theorem predBool_neg {α : Type} {P : α → Prop} {a : α} (h : ¬ P a) : predBool P a=false:=by
  unfold predBool; exact decide_eq_false h
theorem predBool_eq_true {α : Type} {P : α → Prop} {a : α} : predBool P a=true ↔ P a:=by
  unfold predBool; exact decide_eq_true_iff
def filterP {α : Type} (xs : List α) (P : α → Prop) : List α :=
  xs.filter (predBool P)
theorem mem_filterP {α : Type} {xs : List α} {P : α → Prop} {a : α} :
    a ∈ filterP xs P ↔ a ∈ xs∧P a:=by
  unfold filterP
  rw [List.mem_filter,predBool_eq_true]
theorem filterP_cons_pos {α : Type} {a : α} {xs : List α} {P : α → Prop} (h : P a) :
    filterP (a :: xs) P=a :: filterP xs P:=by
  unfold filterP
  simp [predBool_pos h]
theorem filterP_cons_neg {α : Type} {a : α} {xs : List α} {P : α → Prop} (h : ¬ P a) :
    filterP (a :: xs) P=filterP xs P:=by
  unfold filterP
  simp [predBool_neg h]
theorem mass_eq_filterP_length {α : Type} (xs : List α) (P : α → Prop) :
    mass xs P=(filterP xs P).length:=by
  induction xs with
  | nil=>rfl
  | cons a xs ih =>
    unfold mass at *
    rw [List.countP_cons]
    by_cases h : P a
    · rw [decide_eq_true h,filterP_cons_pos h,List.length_cons,ih]
      simp
    · rw [decide_eq_false h,filterP_cons_neg h,ih]
      simp
def ratSum {α : Type} (xs : List α) (w : α → Rat) : Rat :=
  (xs.map w).sum
theorem ratSum_nil {α : Type} (w : α → Rat) : ratSum [] w=0:=rfl
theorem ratSum_cons {α : Type} (a : α) (xs : List α) (w : α → Rat) :
    ratSum (a :: xs) w=w a + ratSum xs w:=rfl
theorem ratSum_nonneg {α : Type} (xs : List α) (w : α → Rat) (hw : ∀ a ∈ xs,0 ≤ w a) :
    0 ≤ ratSum xs w:=by
  induction xs with
  | nil=>exact Rat.le_refl
  | cons a xs ih =>
    rw [ratSum_cons]
    have h1 : 0 ≤ w a:=hw a List.mem_cons_self
    have h2 : 0 ≤ ratSum xs w:=ih fun b hb=>hw b (List.mem_cons_of_mem a hb)
    grind
theorem ratSum_mono {α : Type} (xs : List α) (u v : α → Rat) (h : ∀ a ∈ xs,u a ≤ v a) :
    ratSum xs u ≤ ratSum xs v:=by
  induction xs with
  | nil=>exact Rat.le_refl
  | cons a xs ih =>
    rw [ratSum_cons,ratSum_cons]
    have h1:=h a List.mem_cons_self
    have h2:=ih fun b hb=>h b (List.mem_cons_of_mem a hb)
    grind
theorem ratSum_congr {α : Type} (xs : List α) (u v : α → Rat) (h : ∀ a ∈ xs,u a=v a) :
    ratSum xs u=ratSum xs v:=by
  induction xs with
  | nil=>rfl
  | cons a xs ih =>
    rw [ratSum_cons,ratSum_cons,h a List.mem_cons_self,ih fun b hb=>h b (List.mem_cons_of_mem a hb)]
theorem ratSum_const {α : Type} (xs : List α) (c : Rat) :
    ratSum xs (fun _=>c)=c * (xs.length : Rat):=by
  induction xs with
  | nil=>simp [ratSum]
  | cons _ xs ih =>
    rw [ratSum_cons,ih,List.length_cons,Rat.natCast_add]
    grind
theorem ratSum_add {α : Type} (xs : List α) (u v : α → Rat) :
    ratSum xs (fun a=>u a + v a)=ratSum xs u + ratSum xs v:=by
  induction xs with
  | nil=>rw [ratSum_nil,ratSum_nil,ratSum_nil]; grind
  | cons a xs ih =>
    rw [ratSum_cons,ratSum_cons,ratSum_cons,ih]
    grind
theorem ratSum_mul_left {α : Type} (xs : List α) (c : Rat) (w : α → Rat) :
    ratSum xs (fun a=>c * w a)=c * ratSum xs w:=by
  induction xs with
  | nil=>simp [ratSum]
  | cons a xs ih =>
    rw [ratSum_cons,ratSum_cons,ih]
    grind
theorem ratSum_filterP_add_not {α : Type} (xs : List α) (P : α → Prop) (w : α → Rat) :
    ratSum (filterP xs P) w + ratSum (filterP xs (fun a => ¬ P a)) w=ratSum xs w:=by
  induction xs with
  | nil=>rw [filterP,filterP]; simp [ratSum]; grind
  | cons a xs ih =>
    by_cases hp : P a
    · have hnp : ¬ ¬ P a:=fun h=>h hp
      rw [filterP_cons_pos (P:=P) hp,filterP_cons_neg (P:=fun x => ¬ P x) hnp,ratSum_cons,ratSum_cons]
      grind
    · rw [filterP_cons_neg (P:=P) hp,filterP_cons_pos (P:=fun x => ¬ P x) hp,ratSum_cons,ratSum_cons]
      grind
theorem ratSum_filterP_eq_ite {α : Type} (xs : List α) (P : α → Prop) (w : α → Rat) :
    ratSum (filterP xs P) w=ratSum xs (fun a=>if P a then w a else 0):=by
  induction xs with
  | nil=>rfl
  | cons a xs ih =>
    by_cases hp : P a
    · rw [filterP_cons_pos hp,ratSum_cons,ratSum_cons,if_pos hp,ih]
    · rw [filterP_cons_neg hp,ratSum_cons,if_neg hp,ih]; grind
theorem filterP_filterP_ne {α β : Type} (xs : List α) (f : α → β) (k s : β) (hne : k ≠ s) :
    filterP (filterP xs (fun a=>f a ≠ k)) (fun a=>f a=s)=filterP xs (fun a=>f a=s):=by
  induction xs with
  | nil=>rfl
  | cons a xs ih =>
    by_cases hk : f a=k
    · have hs : f a ≠ s:=fun e=>hne (hk.symm.trans e)
      have hnk : ¬ (f a ≠ k):=fun h=>h hk
      rw [filterP_cons_neg (P:=fun x=>f x ≠ k) hnk,filterP_cons_neg (P:=fun x=>f x=s) hs,ih]
    · rw [filterP_cons_pos (P:=fun x=>f x ≠ k) hk]
      by_cases hs : f a=s
      · rw [filterP_cons_pos (P:=fun x=>f x=s) hs,filterP_cons_pos (P:=fun x=>f x=s) hs,ih]
      · rw [filterP_cons_neg (P:=fun x=>f x=s) hs,filterP_cons_neg (P:=fun x=>f x=s) hs,ih]
theorem ratSum_partition {α β : Type} (xs : List α) (f : α → β) (w : α → Rat)
    (ks : List β) (hnd : ks.Nodup) (hcov : ∀ a ∈ xs,f a ∈ ks) :
    ratSum xs w=ratSum ks (fun k=>ratSum (filterP xs (fun a=>f a=k)) w):=by
  induction ks generalizing xs with
  | nil =>
    cases xs with
    | nil=>rfl
    | cons a _=>exact absurd (hcov a List.mem_cons_self) List.not_mem_nil
  | cons k ks ih =>
    obtain ⟨hk,hnd'⟩:=List.nodup_cons.mp hnd
    rw [ratSum_cons,← ratSum_filterP_add_not xs (fun a=>f a=k) w]
    congr 1
    have hcov' : ∀ a ∈ filterP xs (fun a => f a ≠ k), f a ∈ ks := by
      intro a ha
      obtain ⟨hm,hne⟩:=mem_filterP.mp ha
      rcases List.mem_cons.mp (hcov a hm) with e | hm'
      · exact absurd e hne
      · exact hm'
    rw [ih (filterP xs (fun a => f a ≠ k)) hnd' hcov']
    apply ratSum_congr
    intro s hs
    have hne : k ≠ s:=fun e=>hk (e ▸ hs)
    rw [filterP_filterP_ne xs f k s hne]
def dedupList {β : Type} : List β → List β
  | []=>[]
  | b :: bs=>if b ∈ bs then dedupList bs else b :: dedupList bs
theorem mem_dedupList {β : Type} (bs : List β) (x : β) : x ∈ dedupList bs ↔ x ∈ bs:=by
  induction bs with
  | nil=>simp [dedupList]
  | cons b bs ih =>
    unfold dedupList
    by_cases hb : b ∈ bs
    · rw [if_pos hb,ih]
      constructor
      · exact fun h=>List.mem_cons_of_mem b h
      · intro h
        rcases List.mem_cons.mp h with rfl | h'
        · exact hb
        · exact h'
    · rw [if_neg hb,List.mem_cons,List.mem_cons,ih]
theorem nodup_dedupList {β : Type} (bs : List β) : (dedupList bs).Nodup:=by
  induction bs with
  | nil=>exact List.nodup_nil
  | cons b bs ih =>
    unfold dedupList
    by_cases hb : b ∈ bs
    · rw [if_pos hb]; exact ih
    · rw [if_neg hb]
      exact List.nodup_cons.mpr ⟨fun hm=>hb ((mem_dedupList bs b).mp hm),ih⟩
theorem ratSum_partition_obs {α β : Type} (xs : List α) (f : α → β) (w : α → Rat) :
    ratSum xs w=ratSum (dedupList (xs.map f))
      (fun k=>ratSum (filterP xs (fun a=>f a=k)) w) :=
  ratSum_partition xs f w (dedupList (xs.map f)) (nodup_dedupList _)
    fun _ ha=>(mem_dedupList _ _).mpr (List.mem_map_of_mem ha)
theorem ratSum_ite_one {α : Type} (xs : List α) (P : α → Prop) [DecidablePred P] :
    ratSum xs (fun a=>if P a then (1 : Rat) else 0)=(mass xs P : Rat):=by
  have heq : ratSum xs (fun a=>if P a then (1 : Rat) else 0) =
      ratSum (filterP xs P) (fun _=>(1 : Rat)):=by
    rw [ratSum_filterP_eq_ite]
    apply ratSum_congr
    intro a _
    by_cases h : P a <;> simp [h]
  rw [heq,ratSum_const,mass_eq_filterP_length]
  grind
theorem length_partition_obs {α β : Type} (xs : List α) (f : α → β) :
    ratSum (dedupList (xs.map f)) (fun k=>((filterP xs (fun a=>f a=k)).length : Rat)) =
      (xs.length : Rat):=by
  have hpart:=ratSum_partition_obs xs f (fun _=>(1 : Rat))
  rw [ratSum_const] at hpart
  have hr : ∀ k ∈ dedupList (xs.map f),
      ratSum (filterP xs (fun a=>f a=k)) (fun _=>(1 : Rat)) =
        ((filterP xs (fun a=>f a=k)).length : Rat):=fun k _=>by
    rw [ratSum_const]; grind
  rw [ratSum_congr _ _ _ hr] at hpart
  grind
def mgfSum (z : Rat) {A : Type} (p : Plan Query Answer A) (xs : List World) : Rat :=
  ratSum xs fun h=>z ^ blocks (play h p).1
def mgfLe (z : Rat) {A : Type} (p : Plan Query Answer A) (xs : List World) (B : Rat) : Prop :=
  mgfSum z p xs ≤ B * (xs.length : Rat)
def fiber {A : Type} (p : Plan Query Answer A) (s : Seen A) (xs : List World) : List World :=
  filterP xs fun h=>play h p=s
def failMass {A : Type} (p : Plan Query Answer (Option A)) (xs : List World) : Nat :=
  mass xs fun h=>(play h p).2=none
def failLe {A : Type} (p : Plan Query Answer (Option A)) (xs : List World) (f : Rat) : Prop :=
  (failMass p xs : Rat) ≤ f * (xs.length : Rat)
theorem balanced_filterP_of_swap {xs : List World} {q : Query} (hb : Balanced xs q)
    (P : World→ Prop) (hinv : ∀ g a b,P (swap q a b g) ↔ P g) :
    Balanced (filterP xs P) q:=by
  intro a b
  have h1 : ∀ l : List World,(filterP l P).map (swap q a b)=filterP (l.map (swap q a b)) P:=by
    intro l
    induction l with
    | nil=>rfl
    | cons g l ih =>
      have eqv : P (swap q a b g) ↔ P g:=hinv g a b
      by_cases hp : P g
      · have hp' : P (swap q a b g) := eqv.mpr hp
        rw [filterP_cons_pos hp,List.map_cons,List.map_cons,filterP_cons_pos hp',ih]
      · have hp' : ¬ P (swap q a b g) := fun h => hp (eqv.mp h)
        rw [filterP_cons_neg hp,List.map_cons,filterP_cons_neg hp',ih]
  rw [h1 xs]
  exact (hb a b).filter (predBool P)
theorem balanced_filterP_answer {xs : List World} {q q' : Query} (hne : q ≠ q')
    (hb : Balanced xs q') (a : Answer) :
    Balanced (filterP xs fun g => g q = a) q' := by
  refine balanced_filterP_of_swap hb _ fun g u v => ?_
  have h : swap q' u v g q = g q := by simp [swap, put, hne]
  rw [h]
theorem mgfSum_nonneg {z : Rat} (hz : 0 ≤ z) {A : Type} (p : Plan Query Answer A) (xs : List World) :
    0 ≤ mgfSum z p xs :=
  ratSum_nonneg xs _ fun _ _=>rat_pow_nonneg hz _
theorem mgfSum_done (z : Rat) {A : Type} (a : A) (xs : List World) :
    mgfSum z (.done a) xs=(xs.length : Rat):=by
  unfold mgfSum
  have h : ∀ h ∈ xs,z ^ blocks (play h (.done a)).1=(1 : Rat):=fun _ _=>by
    simp [play,blocks,Rat.pow_zero]
  rw [ratSum_congr xs _ _ h,ratSum_const]
  grind
theorem mgfLe_done {z : Rat} {A : Type} (a : A) (xs : List World) {B : Rat} (hB : 1 ≤ B) :
    mgfLe z (.done a) xs B:=by
  unfold mgfLe
  rw [mgfSum_done]
  have hlen : (0 : Rat) ≤ (xs.length : Rat):=rat_natCast_nonneg _
  have:=Rat.mul_le_mul_of_nonneg_right hB hlen
  grind
theorem mgfLe_mono {z : Rat} {A : Type} {p : Plan Query Answer A} {xs : List World} {B₁ B₂ : Rat}
    (h1 : mgfLe z p xs B₁) (h2 : B₁ ≤ B₂) : mgfLe z p xs B₂ :=
  Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_right h2 (rat_natCast_nonneg _))
theorem mgfLe_of_blocks_le {z : Rat} (hz : 1 ≤ z) {A : Type} {p : Plan Query Answer A}
    {xs : List World} {C : Nat} (hC : ∀ h ∈ xs,blocks (play h p).1 ≤ C) :
    mgfLe z p xs (z ^ C):=by
  unfold mgfLe mgfSum
  have h:=ratSum_mono xs (fun h=>z ^ blocks (play h p).1) (fun _=>z ^ C)
    fun h hm=>rat_pow_mono_exp hz (hC h hm)
  rwa [ratSum_const] at h
theorem mgfLe_ask_const {z : Rat} (hz : 0 ≤ z) {A : Type} (q : Query) (k : Answer→ Plan Query Answer A)
    (xs : List World) {B : Rat}
    (hk : ∀ a,mgfLe z (k a) (filterP xs fun h=>h q=a) B) :
    mgfLe z (.ask q k) xs (z ^ (q.1 + 1) * B):=by
  unfold mgfLe mgfSum
  rw [ratSum_partition_obs xs (fun h=>h q)]
  have hstep : ∀ a ∈ dedupList (xs.map fun h=>h q),
      ratSum (filterP xs fun h=>h q=a) (fun h=>z ^ blocks (play h (.ask q k)).1)
        ≤ z ^ (q.1 + 1) * B * ((filterP xs fun h=>h q=a).length : Rat):=by
    intro a _
    let Fa:=filterP xs fun h=>h q=a
    have hcongr : ratSum Fa (fun h=>z ^ blocks (play h (.ask q k)).1)
        = z ^ (q.1 + 1) * mgfSum z (k a) Fa:=by
      unfold mgfSum
      rw [← ratSum_mul_left]
      apply ratSum_congr
      intro h hm
      have ha : h q=a:=(mem_filterP.mp hm).2
      simp only [play,blocks,List.map_cons,List.sum_cons,ha]
      rw [rat_pow_add]
    rw [hcongr]
    have hpow : 0 ≤ z ^ (q.1 + 1):=rat_pow_nonneg hz _
    have hle:=Rat.mul_le_mul_of_nonneg_left (hk a) hpow
    grind
  have hsum:=ratSum_mono _ _ _ hstep
  have hlen : ratSum (dedupList (xs.map fun h=>h q))
      (fun a=>z ^ (q.1 + 1) * B * ((filterP xs fun h=>h q=a).length : Rat))
      = z ^ (q.1 + 1) * B * (xs.length : Rat):=by
    rw [ratSum_mul_left,length_partition_obs]
  exact Rat.le_trans hsum (by rw [hlen]; exact Rat.le_refl)
theorem mgfSum_link_fiber {z : Rat} {A B : Type} (p : Plan Query Answer A)
    (k : A→ Plan Query Answer B) (xs : List World) (s : Seen A) :
    mgfSum z (link p k) (fiber p s xs)=z ^ blocks s.1 * mgfSum z (k s.2) (fiber p s xs):=by
  unfold mgfSum
  rw [← ratSum_mul_left]
  apply ratSum_congr
  intro h hm
  have hs : play h p=s:=(mem_filterP.mp hm).2
  rw [link_blocks,hs,rat_pow_add]
theorem mgfSum_fiber {z : Rat} {A : Type} (p : Plan Query Answer A) (xs : List World) (s : Seen A) :
    mgfSum z p (fiber p s xs)=z ^ blocks s.1 * ((fiber p s xs).length : Rat):=by
  unfold mgfSum
  have hc : ∀ h ∈ fiber p s xs,z ^ blocks (play h p).1=z ^ blocks s.1:=fun h hm=>by
    have hs : play h p=s:=(mem_filterP.mp hm).2
    rw [hs]
  rw [ratSum_congr _ _ _ hc,ratSum_const]
theorem mgfLe_link {z : Rat} (hz : 0 ≤ z) {A B : Type} (p : Plan Query Answer A)
    (k : A→ Plan Query Answer B) (xs : List World) {M K : Rat} (hK : 0 ≤ K)
    (hM : mgfLe z p xs M)
    (hk : ∀ h ∈ xs,mgfLe z (k (play h p).2) (fiber p (play h p) xs) K) :
    mgfLe z (link p k) xs (M * K):=by
  unfold mgfLe
  unfold mgfSum
  rw [ratSum_partition_obs xs (fun h=>play h p)]
  have hstep : ∀ s ∈ dedupList (xs.map fun h=>play h p),
      ratSum (filterP xs (fun h=>play h p=s)) (fun h=>z ^ blocks (play h (link p k)).1)
        ≤ K * mgfSum z p (fiber p s xs):=by
    intro s hs
    obtain ⟨h,hm,rfl⟩:=List.mem_map.mp ((mem_dedupList _ _).mp hs)
    change mgfSum z (link p k) (fiber p (play h p) xs) ≤ K * mgfSum z p (fiber p (play h p) xs)
    rw [mgfSum_link_fiber,mgfSum_fiber]
    have hpow : 0 ≤ z ^ blocks (play h p).1:=rat_pow_nonneg hz _
    have hle:=Rat.mul_le_mul_of_nonneg_left (hk h hm) hpow
    grind
  have h1:=ratSum_mono _ _ _ hstep
  rw [ratSum_mul_left] at h1
  have hpart : ratSum (dedupList (xs.map fun h=>play h p)) (fun s=>mgfSum z p (fiber p s xs))
      = mgfSum z p xs:=(ratSum_partition_obs xs (fun h=>play h p) (fun h=>z ^ blocks (play h p).1)).symm
  rw [hpart] at h1
  have h2:=Rat.mul_le_mul_of_nonneg_left hM hK
  exact Rat.le_trans h1 (by grind)
theorem mgfLe_two {z : Rat} (hz : 1 ≤ z) {A B : Type} (p : Plan Query Answer (Option A))
    (k : Option A→ Plan Query Answer B) (xs : List World)
    {M Bs Bf f : Rat} {C : Nat}
    (hBs : 0 ≤ Bs) (hBf : 0 ≤ Bf)
    (hM : mgfLe z p xs M)
    (hC : ∀ h ∈ xs,blocks (play h p).1 ≤ C)
    (hf : failLe p xs f)
    (hs : ∀ h ∈ xs,∀ a,(play h p).2=some a→ mgfLe z (k (some a)) (fiber p (play h p) xs) Bs)
    (hn : ∀ h ∈ xs,(play h p).2=none→ mgfLe z (k none) (fiber p (play h p) xs) Bf) :
    mgfLe z (link p k) xs (M * Bs + z ^ C * f * Bf):=by
  have hz0 : 0 ≤ z:=Rat.le_trans (by decide) hz
  unfold mgfLe
  unfold mgfSum
  rw [ratSum_partition_obs xs (fun h=>play h p)]
  have hstep : ∀ s ∈ dedupList (xs.map fun h=>play h p),
      ratSum (filterP xs (fun h=>play h p=s)) (fun h=>z ^ blocks (play h (link p k)).1)
        ≤ Bs * mgfSum z p (fiber p s xs) +
          z ^ C * Bf * (if s.2=none then ((fiber p s xs).length : Rat) else 0):=by
    intro s hs_mem
    obtain ⟨h,hm,rfl⟩:=List.mem_map.mp ((mem_dedupList _ _).mp hs_mem)
    change mgfSum z (link p k) (fiber p (play h p) xs) ≤ _
    rw [mgfSum_link_fiber,mgfSum_fiber]
    have hpow : 0 ≤ z ^ blocks (play h p).1:=rat_pow_nonneg hz0 _
    cases hout : (play h p).2 with
    | some a =>
      have hne : (some a : Option A) ≠ none:=by simp
      rw [if_neg hne]
      have hle:=Rat.mul_le_mul_of_nonneg_left (hs h hm a hout) hpow
      grind
    | none =>
      rw [if_pos rfl]
      have hcap : z ^ blocks (play h p).1 ≤ z ^ C:=rat_pow_mono_exp hz (hC h hm)
      have hfk : mgfSum z (k none) (fiber p (play h p) xs) ≤ Bf * ((fiber p (play h p) xs).length : Rat) :=
        hn h hm hout
      have hkn : 0 ≤ mgfSum z (k none) (fiber p (play h p) xs):=mgfSum_nonneg hz0 _ _
      have h1 : z ^ blocks (play h p).1 * mgfSum z (k none) (fiber p (play h p) xs)
          ≤ z ^ C * (Bf * ((fiber p (play h p) xs).length : Rat)) :=
        rat_mul_le_mul hcap hfk hkn (rat_pow_nonneg hz0 C)
      have hnn : 0 ≤ Bs * (z ^ blocks (play h p).1 * ((fiber p (play h p) xs).length : Rat)) :=
        Rat.mul_nonneg hBs (Rat.mul_nonneg hpow (rat_natCast_nonneg _))
      grind
  have hsum:=ratSum_mono _ _ _ hstep
  rw [ratSum_add,ratSum_mul_left,ratSum_mul_left] at hsum
  have hpartM : ratSum (dedupList (xs.map fun h=>play h p)) (fun s=>mgfSum z p (fiber p s xs))
      = mgfSum z p xs:=(ratSum_partition_obs xs (fun h=>play h p) (fun h=>z ^ blocks (play h p).1)).symm
  have hpartF : ratSum (dedupList (xs.map fun h=>play h p))
      (fun s=>if s.2=none then ((fiber p s xs).length : Rat) else 0)=(failMass p xs : Rat):=by
    unfold failMass
    have hp:=ratSum_partition_obs xs (fun h=>play h p) (fun h=>if (play h p).2=none then (1 : Rat) else 0)
    rw [ratSum_ite_one] at hp
    rw [hp]
    apply ratSum_congr
    intro s _
    by_cases he : s.2=none
    · rw [if_pos he]
      have hc : ∀ h ∈ fiber p s xs,(if (play h p).2=none then (1 : Rat) else 0)=1:=fun h hm=>by
        have hEq : play h p=s:=(mem_filterP.mp hm).2
        rw [hEq,if_pos he]
      change ((fiber p s xs).length : Rat)=ratSum (fiber p s xs) _
      rw [ratSum_congr _ _ _ hc,ratSum_const]
      grind
    · rw [if_neg he]
      have hc : ∀ h ∈ fiber p s xs,(if (play h p).2=none then (1 : Rat) else 0)=0:=fun h hm=>by
        have hEq : play h p=s:=(mem_filterP.mp hm).2
        rw [hEq,if_neg he]
      change (0 : Rat)=ratSum (fiber p s xs) _
      rw [ratSum_congr _ _ _ hc,ratSum_const]
      grind
  rw [hpartM,hpartF] at hsum
  have h1:=Rat.mul_le_mul_of_nonneg_left hM hBs
  have h2:=Rat.mul_le_mul_of_nonneg_left hf (Rat.mul_nonneg (rat_pow_nonneg hz0 C) hBf)
  exact Rat.le_trans hsum (by grind)
theorem mgfLe_two_old {z : Rat} (hz : 1 ≤ z) {A B : Type} (p : Plan Query Answer (Option A))
    (k : Option A→ Plan Query Answer B) (xs : List World)
    {Bs Bf : Rat} {C : Nat}
    (hBs : 0 ≤ Bs) (hBf : 0 ≤ Bf)
    (hC : ∀ h ∈ xs,blocks (play h p).1 ≤ C)
    (hs : ∀ h ∈ xs,∀ a,(play h p).2=some a→ mgfLe z (k (some a)) (fiber p (play h p) xs) Bs)
    (hn : ∀ h ∈ xs,(play h p).2=none→ mgfLe z (k none) (fiber p (play h p) xs) Bf) :
    mgfLe z (link p k) xs (z ^ C * (Bs + Bf)):=by
  have hz0 : 0 ≤ z:=Rat.le_trans (by decide) hz
  refine mgfLe_link hz0 p k xs (by grind : 0 ≤ Bs + Bf) (mgfLe_of_blocks_le hz hC) ?_
  intro h hm
  cases hout : (play h p).2 with
  | some a=>exact mgfLe_mono (hs h hm a hout) (by grind)
  | none=>exact mgfLe_mono (hn h hm hout) (by grind)
theorem honest_sign_mgfLe {z : Rat} (hz : 1 ≤ z) {R : Type} (kgOk : World→ Bool)
    (signPlan : Plan Query Answer R) (xs : List World) {B : Rat}
    (hsign : mgfLe z signPlan xs B) :
    ratSum xs (fun h=>if kgOk h then z ^ blocks (play h signPlan).1 else 1) ≤ B * (xs.length : Rat):=by
  have h1 : ratSum xs (fun h=>if kgOk h then z ^ blocks (play h signPlan).1 else 1)
      ≤ mgfSum z signPlan xs:=by
    unfold mgfSum
    apply ratSum_mono
    intro h _
    by_cases hk : kgOk h=true
    · rw [if_pos hk]; exact Rat.le_refl
    · rw [if_neg hk]; exact rat_one_le_pow hz _
  exact Rat.le_trans h1 hsign
end A156.P2
end
end
section
noncomputable section
namespace A156.P2
open A156.Trace A156.Frequency A156.Window A156.Paid A156.Sampling A156.Finite
open scoped Classical
def sumFin (n : Nat) (f : Fin n→ Rat) : Rat :=
 ratSum (List.finRange n) f
def sumPos (f : Position→ Rat) : Rat :=
 sumFin 512 fun f0 =>
 sumFin 992 fun f1 =>
 sumFin 512 fun f2 =>
 sumFin 412 fun f3=>f ⟨f0,f1,f2,f3⟩
theorem sumFin_congr {n : Nat} (u v : Fin n→ Rat) (h : ∀ i,u i=v i) :
    sumFin n u=sumFin n v :=
  ratSum_congr _ u v fun i _=>h i
theorem sumFin_mono {n : Nat} (u v : Fin n→ Rat) (h : ∀ i,u i ≤ v i) :
    sumFin n u ≤ sumFin n v :=
  ratSum_mono _ u v fun i _=>h i
theorem sumFin_add {n : Nat} (u v : Fin n→ Rat) :
    sumFin n (fun i=>u i + v i)=sumFin n u + sumFin n v :=
  ratSum_add _ u v
theorem sumFin_mul_left {n : Nat} (c : Rat) (u : Fin n→ Rat) :
    sumFin n (fun i=>c * u i)=c * sumFin n u :=
  ratSum_mul_left _ c u
theorem sumFin_zero (n : Nat) : sumFin n (fun _=>0)=0:=by
 unfold sumFin
 rw [ratSum_const]; grind
theorem sumFin_const (n : Nat) (c : Rat) : sumFin n (fun _=>c)=c * (n : Rat):=by
 unfold sumFin
 rw [ratSum_const,List.length_finRange]
theorem sumFin_nonneg {n : Nat} (u : Fin n→ Rat) (h : ∀ i,0 ≤ u i) : 0 ≤ sumFin n u :=
  ratSum_nonneg _ u fun i _=>h i
private theorem ratSum_ite_eq_of_nodup {α : Type} [DecidableEq α] (l : List α) (hnd : l.Nodup) (x : α) (c : Rat) :
    ratSum l (fun y=>if y=x then c else 0)=if x ∈ l then c else 0:=by
  induction l with
  | nil=>simp [ratSum]
  | cons a l ih =>
    obtain ⟨ha,hnd'⟩:=List.nodup_cons.mp hnd
    rw [ratSum_cons,ih hnd']
    by_cases hax : a=x
    · subst hax
      simp only [List.mem_cons,true_or,if_true,if_neg ha]
      grind
    · have hxa : x ≠ a:=fun e=>hax e.symm
      simp only [if_neg hax,List.mem_cons,hxa,false_or]
      grind
theorem sumFin_ite_eq {n : Nat} (i₀ : Fin n) (c : Rat) :
    sumFin n (fun i=>if i=i₀ then c else 0)=c:=by
  unfold sumFin
  rw [ratSum_ite_eq_of_nodup (List.finRange n) (List.nodup_finRange n) i₀ c,
      if_pos (List.mem_finRange i₀)]
private theorem countP_finRange_lt (n d : Nat) (hd : d ≤ n) :
  (List.finRange n).countP (fun i=>decide (i.val < d))=d:=by
 induction n generalizing d with
 | zero =>
  have : d=0:=by omega
  subst this; rfl
 | succ n ih =>
  rw [List.finRange_succ,List.countP_cons,List.countP_map]
  cases d with
  | zero =>
   simp only [Nat.not_lt_zero,decide_false,Bool.false_eq_true,↓reduceIte]
   simp
  | succ d =>
   have h0 : decide ((0 : Fin (n + 1)).val < d + 1)=true:=decide_eq_true (Nat.zero_lt_succ d)
   rw [h0]
   simp only [↓reduceIte]
   have hcongr : (List.finRange n).countP ((fun i : Fin (n + 1)=>decide (i.val < d + 1)) ∘ Fin.succ)
     = (List.finRange n).countP (fun i : Fin n=>decide (i.val < d)):=by
    apply List.countP_congr
    intro i _
    simp [Function.comp,Fin.val_succ]
   rw [hcongr,ih d (by omega)]
private theorem countP_add_not {α : Type} (l : List α) (P : α → Bool) :
    l.countP P + l.countP (fun x => !P x)=l.length:=by
  induction l with
  | nil=>rfl
  | cons x l ih =>
    cases hp : P x <;> simp [hp] <;> omega
private theorem ratSum_split_list {α : Type} (l : List α) (P : α → Bool) (a b : Rat) :
    ratSum l (fun x=>if P x then a else b) =
      (l.countP P : Rat) * a + (l.countP (fun x => !P x) : Rat) * b:=by
  induction l with
  | nil=>simp [ratSum]; decide +kernel
  | cons x l ih =>
    rw [ratSum_cons,ih]
    cases hp : P x with
    | true =>
      simp only [List.countP_cons,hp,Bool.not_true,↓reduceIte,Bool.false_eq_true,
        Rat.natCast_add]
      grind
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte,List.countP_cons,hp,Bool.not_false,
        Rat.natCast_add]
      grind
theorem sumFin_split (d n : Nat) (hd : d ≤ n) (a b : Rat) :
  sumFin n (fun i=>if i.val < d then a else b) =
   (d : Rat) * a + ((n - d : Nat) : Rat) * b:=by
 unfold sumFin
 have h1:=ratSum_split_list (List.finRange n) (fun i=>decide (i.val < d)) a b
 have hc1 : (List.finRange n).countP (fun i=>decide (i.val < d))=d :=
  countP_finRange_lt n d hd
 have htot : (List.finRange n).countP (fun i=>decide (i.val < d)) +
   (List.finRange n).countP (fun i => !decide (i.val < d))=n:=by
  have:=countP_add_not (List.finRange n) (fun i : Fin n=>decide (i.val < d))
  rw [List.length_finRange] at this
  exact this
 have hc2 : (List.finRange n).countP (fun i => !decide (i.val < d))=n - d:=by omega
 have heq : ∀ i ∈ List.finRange n,(if i.val < d then a else b)=(if decide (i.val < d) then a else b):=by
  intro i _; by_cases h : i.val < d <;> simp [h]
 rw [ratSum_congr _ _ _ heq,h1,hc1,hc2]
theorem sumPos_congr (u v : Position→ Rat) (h : ∀ p,u p=v p) : sumPos u=sumPos v :=
 sumFin_congr _ _ fun f0=>sumFin_congr _ _ fun f1 =>
  sumFin_congr _ _ fun f2=>sumFin_congr _ _ fun f3=>h ⟨f0,f1,f2,f3⟩
theorem sumPos_mono (u v : Position→ Rat) (h : ∀ p,u p ≤ v p) : sumPos u ≤ sumPos v :=
 sumFin_mono _ _ fun f0=>sumFin_mono _ _ fun f1 =>
  sumFin_mono _ _ fun f2=>sumFin_mono _ _ fun f3=>h ⟨f0,f1,f2,f3⟩
theorem sumPos_add (u v : Position→ Rat) :
  sumPos (fun p=>u p + v p)=sumPos u + sumPos v:=by
 unfold sumPos
 simp only [sumFin_add]
theorem sumPos_mul_left (c : Rat) (u : Position→ Rat) :
  sumPos (fun p=>c * u p)=c * sumPos u:=by
 unfold sumPos
 simp only [sumFin_mul_left]
theorem sumPos_zero : sumPos (fun _=>0)=0:=by
 unfold sumPos
 simp only [sumFin_zero]
theorem sumPos_nonneg (u : Position→ Rat) (h : ∀ p,0 ≤ u p) : 0 ≤ sumPos u :=
 sumFin_nonneg _ fun f0=>sumFin_nonneg _ fun f1 =>
  sumFin_nonneg _ fun f2=>sumFin_nonneg _ fun f3=>h ⟨f0,f1,f2,f3⟩
theorem sumPos_ite_eq (p₀ : Position) (c : Rat) :
   sumPos (fun p=>if p=p₀ then c else 0)=c:=by
 rcases p₀ with ⟨a0,a1,a2,a3⟩
 unfold sumPos
 have e0 : ∀ f0 : Fin 512,
     (sumFin 992 fun f1=>sumFin 512 fun f2=>sumFin 412 fun f3 =>
       if ({ f0:=f0,f1:=f1,f2:=f2,f3:=f3 } : Position)=⟨a0,a1,a2,a3⟩ then c else 0)
     = if f0=a0 then c else 0:=by
   intro f0
   by_cases h0 : f0=a0
   · subst h0
     rw [if_pos rfl]
     have e1 : ∀ f1 : Fin 992,
         (sumFin 512 fun f2=>sumFin 412 fun f3 =>
           if ({ f0:=f0,f1:=f1,f2:=f2,f3:=f3 } : Position)=⟨f0,a1,a2,a3⟩ then c else 0)
         = if f1=a1 then c else 0:=by
       intro f1
       by_cases h1 : f1=a1
       · subst h1
         rw [if_pos rfl]
         have e2 : ∀ f2 : Fin 512,
             (sumFin 412 fun f3 =>
               if ({ f0:=f0,f1:=f1,f2:=f2,f3:=f3 } : Position)=⟨f0,f1,a2,a3⟩ then c else 0)
             = if f2=a2 then c else 0:=by
           intro f2
           by_cases h2 : f2=a2
           · subst h2
             rw [if_pos rfl]
             have e3 : ∀ f3 : Fin 412,
                 (if ({ f0:=f0,f1:=f1,f2:=f2,f3:=f3 } : Position)=⟨f0,f1,f2,a3⟩ then c else 0)
                 = if f3=a3 then c else 0:=fun f3=>by
               by_cases h3 : f3=a3 <;> simp [h3]
             rw [sumFin_congr _ _ e3,sumFin_ite_eq]
           · rw [if_neg h2]
             have e3 : ∀ f3 : Fin 412,
                 (if ({ f0:=f0,f1:=f1,f2:=f2,f3:=f3 } : Position)=⟨f0,f1,a2,a3⟩ then c else 0)=0 :=
               fun f3=>if_neg fun h=>h2 (congrArg Position.f2 h)
             rw [sumFin_congr _ _ e3,sumFin_zero]
         rw [sumFin_congr _ _ e2,sumFin_ite_eq]
       · rw [if_neg h1]
         have e2 : ∀ f2 : Fin 512,
             (sumFin 412 fun f3 =>
               if ({ f0:=f0,f1:=f1,f2:=f2,f3:=f3 } : Position)=⟨f0,a1,a2,a3⟩ then c else 0)=0 :=
           fun f2=>by
             have e3 : ∀ f3 : Fin 412,
                 (if ({ f0:=f0,f1:=f1,f2:=f2,f3:=f3 } : Position)=⟨f0,a1,a2,a3⟩ then c else 0)=0 :=
               fun f3=>if_neg fun h=>h1 (congrArg Position.f1 h)
             rw [sumFin_congr _ _ e3,sumFin_zero]
         rw [sumFin_congr _ _ e2,sumFin_zero]
     rw [sumFin_congr _ _ e1,sumFin_ite_eq]
   · rw [if_neg h0]
     have e1 : ∀ f1 : Fin 992,
         (sumFin 512 fun f2=>sumFin 412 fun f3 =>
           if ({ f0:=f0,f1:=f1,f2:=f2,f3:=f3 } : Position)=⟨a0,a1,a2,a3⟩ then c else 0)=0 :=
       fun f1=>by
         have e2 : ∀ f2 : Fin 512,
             (sumFin 412 fun f3 =>
               if ({ f0:=f0,f1:=f1,f2:=f2,f3:=f3 } : Position)=⟨a0,a1,a2,a3⟩ then c else 0)=0 :=
           fun f2=>by
             have e3 : ∀ f3 : Fin 412,
                 (if ({ f0:=f0,f1:=f1,f2:=f2,f3:=f3 } : Position)=⟨a0,a1,a2,a3⟩ then c else 0)=0 :=
               fun f3=>if_neg fun h=>h0 (congrArg Position.f0 h)
             rw [sumFin_congr _ _ e3,sumFin_zero]
         rw [sumFin_congr _ _ e2,sumFin_zero]
     rw [sumFin_congr _ _ e1,sumFin_zero]
 rw [sumFin_congr _ _ e0,sumFin_ite_eq]
theorem ratSum_sumPos_swap {α : Type} (xs : List α) (f : α → Position→ Rat) :
    ratSum xs (fun a=>sumPos (f a))=sumPos (fun p=>ratSum xs (fun a=>f a p)):=by
  induction xs with
  | nil=>simp [ratSum,sumPos_zero]
  | cons a xs ih =>
    rw [ratSum_cons,ih,← sumPos_add]
    exact sumPos_congr _ _ fun p=>rfl
abbrev Z1 : Nat:=4992
abbrev Z3 : Nat:=2160
abbrev Z : Nat:=2826625351680
abbrev npos0 : Nat:=78517370880
abbrev npos1 : Nat:=27783069696
abbrev npos2 : Nat:=838860800
def shClass (p : Position) : Fin 3 :=
 if p.f1.val < 960 then
  if p.f3.val < 312 then 0 else 1
 else
  if p.f3.val < 312 then 1 else 2
theorem sumPos_by_class (g : Fin 3→ Rat) :
   sumPos (fun p=>(slots p : Rat) * g (shClass p)) =
     ((npos0 * 25 : Nat) : Rat) * g 0 +
     ((npos1 * 30 : Nat) : Rat) * g 1 +
     ((npos2 * 36 : Nat) : Rat) * g 2:=by
 unfold sumPos
 have inner : ∀ (f0 : Fin 512) (f1 : Fin 992) (f2 : Fin 512),
     (sumFin 412 fun f3=>(slots ⟨f0,f1,f2,f3⟩ : Rat) * g (shClass ⟨f0,f1,f2,f3⟩)) =
       if f1.val < 960 then
         (312 : Rat) * ((25 : Rat) * g 0) + ((412 - 312 : Nat) : Rat) * ((30 : Rat) * g 1)
       else
         (312 : Rat) * ((30 : Rat) * g 1) + ((412 - 312 : Nat) : Rat) * ((36 : Rat) * g 2):=by
   intro f0 f1 f2
   by_cases h1 : f1.val < 960
   · rw [if_pos h1]
     have h3 : ∀ f3 : Fin 412,
         (slots ⟨f0,f1,f2,f3⟩ : Rat) * g (shClass ⟨f0,f1,f2,f3⟩) =
           if f3.val < 312 then (25 : Rat) * g 0 else (30 : Rat) * g 1:=fun f3=>by
       unfold slots weight shClass
       by_cases hf3 : f3.val < 312 <;> simp [h1,hf3]
     rw [sumFin_congr _ _ h3,sumFin_split 312 412 (by decide)]; grind
   · rw [if_neg h1]
     have h3 : ∀ f3 : Fin 412,
         (slots ⟨f0,f1,f2,f3⟩ : Rat) * g (shClass ⟨f0,f1,f2,f3⟩) =
           if f3.val < 312 then (30 : Rat) * g 1 else (36 : Rat) * g 2:=fun f3=>by
       unfold slots weight shClass
       by_cases hf3 : f3.val < 312 <;> simp [h1,hf3]
     rw [sumFin_congr _ _ h3,sumFin_split 312 412 (by decide)]; grind
 have e2 : ∀ (f0 : Fin 512) (f1 : Fin 992),
     (sumFin 512 fun f2=>sumFin 412 fun f3=>(slots ⟨f0,f1,f2,f3⟩ : Rat) * g (shClass ⟨f0,f1,f2,f3⟩)) =
       if f1.val < 960 then
         ((312 : Rat) * ((25 : Rat) * g 0) + ((412 - 312 : Nat) : Rat) * ((30 : Rat) * g 1)) * (512 : Rat)
       else
         ((312 : Rat) * ((30 : Rat) * g 1) + ((412 - 312 : Nat) : Rat) * ((36 : Rat) * g 2)) * (512 : Rat):=by
   intro f0 f1
   rw [sumFin_congr _ _ (inner f0 f1),sumFin_const]
   by_cases h1 : f1.val < 960 <;> simp [h1]
 have e1 : ∀ f0 : Fin 512,
     (sumFin 992 fun f1=>sumFin 512 fun f2=>sumFin 412 fun f3 =>
       (slots ⟨f0,f1,f2,f3⟩ : Rat) * g (shClass ⟨f0,f1,f2,f3⟩)) =
       (960 : Rat) * (((312 : Rat) * ((25 : Rat) * g 0) + ((412 - 312 : Nat) : Rat) * ((30 : Rat) * g 1)) * (512 : Rat)) +
       ((992 - 960 : Nat) : Rat) * (((312 : Rat) * ((30 : Rat) * g 1) + ((412 - 312 : Nat) : Rat) * ((36 : Rat) * g 2)) * (512 : Rat)):=by
   intro f0
   rw [sumFin_congr _ _ (e2 f0),sumFin_split 960 992 (by decide)]; grind
 rw [sumFin_congr _ _ e1,sumFin_const]
 grind
theorem sumPos_slots : sumPos (fun p=>(slots p : Rat))=(Z : Rat):=by
 have h:=sumPos_by_class (fun _=>(1 : Rat))
 have h1 : sumPos (fun p=>(slots p : Rat) * 1)=sumPos (fun p=>(slots p : Rat)) :=
  sumPos_congr _ _ fun p=>by grind
 rw [h1] at h
 rw [h]
 decide +kernel
def Skip (b3 : List (Fin 412)) (b2 : List (Fin 412 × Fin 512)) (p : Position) : Prop :=
 p.f3 ∈ b3∨(p.f3,p.f2) ∈ b2
def Old (dl : List (Fin 412 × Fin 512 × Fin 992)) (p : Position) : Prop :=
 (p.f3,p.f2,p.f1) ∈ dl
theorem slots_le_36 (p : Position) : slots p ≤ 36:=by
 unfold slots weight
 by_cases h1 : p.f1.val < 960 <;> by_cases h3 : p.f3.val < 312 <;> simp [h1,h3]
theorem weight_le_6 (d l : Nat) : weight d l ≤ 6:=by
 unfold weight; split <;> omega
theorem sumPos_top_slice (x : Fin 412) :
   sumPos (fun p=>if p.f3=x then (slots p : Rat) else 0) ≤
     (6 : Rat) / (Z3 : Rat) * (Z : Rat):=by
 have hbound : sumPos (fun p=>if p.f3=x then (slots p : Rat) else 0) ≤
     sumPos (fun p=>if p.f3=x then ((weight 960 p.f1.val * 6 : Nat) : Rat) else 0):=by
   apply sumPos_mono
   intro p
   by_cases hx : p.f3=x
   · rw [if_pos hx,if_pos hx]
     exact Rat.natCast_le_natCast.mpr (Nat.mul_le_mul_left _ (weight_le_6 312 p.f3.val))
   · rw [if_neg hx,if_neg hx]; exact Rat.le_refl
 have heval : sumPos (fun p=>if p.f3=x then ((weight 960 p.f1.val * 6 : Nat) : Rat) else 0) =
     (512 * (Z1 * (512 * 6)) : Nat):=by
   unfold sumPos
   have e3 : ∀ (f0 : Fin 512) (f1 : Fin 992) (f2 : Fin 512),
       (sumFin 412 fun f3=>if f3=x then ((weight 960 f1.val * 6 : Nat) : Rat) else 0) =
         ((weight 960 f1.val * 6 : Nat) : Rat):=fun _ f1 _=>sumFin_ite_eq x _
   have e2 : ∀ (f0 : Fin 512) (f1 : Fin 992),
       (sumFin 512 fun f2=>sumFin 412 fun f3=>if f3=x then ((weight 960 f1.val * 6 : Nat) : Rat) else 0) =
         ((weight 960 f1.val * 6 : Nat) : Rat) * (512 : Rat):=fun f0 f1=>by
     rw [sumFin_congr _ _ (e3 f0 f1),sumFin_const]; grind
   have e1 : ∀ f0 : Fin 512,
       (sumFin 992 fun f1=>sumFin 512 fun f2=>sumFin 412 fun f3 =>
         if f3=x then ((weight 960 f1.val * 6 : Nat) : Rat) else 0) =
         (960 : Rat) * (((5 * 6 : Nat) : Rat) * (512 : Rat)) +
         ((992 - 960 : Nat) : Rat) * (((6 * 6 : Nat) : Rat) * (512 : Rat)):=fun f0=>by
     rw [sumFin_congr _ _ (e2 f0)]
     have hsp : ∀ f1 : Fin 992,
         ((weight 960 f1.val * 6 : Nat) : Rat) * (512 : Rat) =
           if f1.val < 960 then ((5 * 6 : Nat) : Rat) * (512 : Rat)
           else ((6 * 6 : Nat) : Rat) * (512 : Rat):=fun f1=>by
       unfold weight; by_cases h : f1.val < 960 <;> simp [h]
     rw [sumFin_congr _ _ hsp,sumFin_split 960 992 (by decide)]; grind
   rw [sumFin_congr _ _ e1,sumFin_const]
   decide +kernel
 refine Rat.le_trans hbound ?_
 rw [heval]
 decide +kernel
theorem sumPos_pair_slice (x : Fin 412) (y : Fin 512) :
   sumPos (fun p=>if (p.f3,p.f2)=(x,y) then (slots p : Rat) else 0) ≤
     (6 : Rat) / (Z3 : Rat) * (Z : Rat):=by
 refine Rat.le_trans ?_ (sumPos_top_slice x)
 apply sumPos_mono
 intro p
 by_cases h : (p.f3,p.f2)=(x,y)
 · have hx : p.f3=x:=congrArg Prod.fst h
   rw [if_pos h,if_pos hx]; exact Rat.le_refl
 · rw [if_neg h]
   by_cases hx : p.f3=x
   · rw [if_pos hx]; exact rat_natCast_nonneg _
   · rw [if_neg hx]; exact Rat.le_refl
theorem sumPos_list_bound {β : Type} [DecidableEq β] (f : Position→ β) (C : Rat) (hC : 0 ≤ C)
    (h1 : ∀ x,sumPos (fun p=>if f p=x then (slots p : Rat) else 0) ≤ C) :
    ∀ xs : List β,sumPos (fun p=>if f p ∈ xs then (slots p : Rat) else 0) ≤ (xs.length : Rat) * C
  | []=>by
    have : sumPos (fun p=>if f p ∈ ([] : List β) then (slots p : Rat) else 0)=0:=by
      rw [sumPos_congr _ (fun _=>0) fun _=>by simp,sumPos_zero]
    rw [this]; simp
  | x :: xs=>by
    have hsplit : sumPos (fun p=>if f p ∈ x :: xs then (slots p : Rat) else 0) ≤
        sumPos (fun p=>if f p=x then (slots p : Rat) else 0) +
        sumPos (fun p=>if f p ∈ xs then (slots p : Rat) else 0):=by
      rw [← sumPos_add]
      apply sumPos_mono
      intro p
      have hnn : (0 : Rat) ≤ (slots p : Rat):=rat_natCast_nonneg _
      by_cases hx : f p=x <;> by_cases hm : f p ∈ xs <;>
        simp only [List.mem_cons,hx,hm,true_or,or_true,false_or,if_true,if_false] <;> grind
    have h2:=sumPos_list_bound f C hC h1 xs
    have h3:=h1 x
    rw [List.length_cons,Rat.natCast_add]
    grind
theorem sumPos_skip_le (b3 : List (Fin 412)) (b2 : List (Fin 412 × Fin 512)) {j : Nat}
    (hlen : b3.length + b2.length ≤ j) :
    sumPos (fun p=>if Skip b3 b2 p then (slots p : Rat) else 0) ≤
      (j : Rat) * ((6 : Rat) / (Z3 : Rat)) * (Z : Rat):=by
  let C : Rat:=(6 : Rat) / (Z3 : Rat) * (Z : Rat)
  have hC : 0 ≤ C:=by decide +kernel
  have h1:=sumPos_list_bound (fun p=>p.f3) C hC sumPos_top_slice b3
  have h2:=sumPos_list_bound (fun p=>(p.f3,p.f2)) C hC (fun xy=>sumPos_pair_slice xy.1 xy.2) b2
  have hor : sumPos (fun p=>if Skip b3 b2 p then (slots p : Rat) else 0) ≤
      sumPos (fun p=>if p.f3 ∈ b3 then (slots p : Rat) else 0) +
      sumPos (fun p=>if (p.f3,p.f2) ∈ b2 then (slots p : Rat) else 0):=by
    rw [← sumPos_add]
    apply sumPos_mono
    intro p
    unfold Skip
    have hnn : (0 : Rat) ≤ (slots p : Rat):=rat_natCast_nonneg _
    by_cases ha : p.f3 ∈ b3 <;> by_cases hb : (p.f3,p.f2) ∈ b2 <;>
      simp only [ha,hb,true_or,or_true,false_or,if_true,if_false] <;> grind
  have hlenR : ((b3.length : Rat) + (b2.length : Rat)) ≤ (j : Rat):=by
    rw [← Rat.natCast_add]; exact Rat.natCast_le_natCast.mpr hlen
  have hmul:=Rat.mul_le_mul_of_nonneg_right hlenR hC
  grind
theorem sumPos_low_slice (x : Fin 412) (y : Fin 512) (w : Fin 992) :
   sumPos (fun p=>if (p.f3,p.f2,p.f1)=(x,y,w) then (slots p : Rat) else 0) ≤
     ((512 * 36 : Nat) : Rat):=by
 have hbound : sumPos (fun p=>if (p.f3,p.f2,p.f1)=(x,y,w) then (slots p : Rat) else 0) ≤
     sumPos (fun p=>if (p.f3,p.f2,p.f1)=(x,y,w) then (36 : Rat) else 0):=by
   apply sumPos_mono
   intro p
   by_cases h : (p.f3,p.f2,p.f1)=(x,y,w)
   · rw [if_pos h,if_pos h]
     exact Rat.natCast_le_natCast.mpr (slots_le_36 p)
   · rw [if_neg h,if_neg h]; exact Rat.le_refl
 have heval : sumPos (fun p=>if (p.f3,p.f2,p.f1)=(x,y,w) then (36 : Rat) else 0) =
     ((512 * 36 : Nat) : Rat):=by
   unfold sumPos
   have e3 : ∀ (f0 : Fin 512) (f1 : Fin 992) (f2 : Fin 512),
       (sumFin 412 fun f3=>if (f3,f2,f1)=(x,y,w) then (36 : Rat) else 0) =
         if f1=w∧f2=y then (36 : Rat) else 0:=by
     intro f0 f1 f2
     by_cases h12 : f1=w∧f2=y
     · rw [if_pos h12]
       have h3 : ∀ f3 : Fin 412,(if (f3,f2,f1)=(x,y,w) then (36 : Rat) else 0) =
           if f3=x then (36 : Rat) else 0:=fun f3=>by
         by_cases hx : f3=x <;> simp [hx,h12.1,h12.2]
       rw [sumFin_congr _ _ h3,sumFin_ite_eq]
     · rw [if_neg h12]
       have h3 : ∀ f3 : Fin 412,(if (f3,f2,f1)=(x,y,w) then (36 : Rat) else 0)=0:=fun f3 =>
         if_neg fun e=>h12 ⟨congrArg (fun t=>t.2.2) e,congrArg (fun t=>t.2.1) e⟩
       rw [sumFin_congr _ _ h3,sumFin_zero]
   have e2 : ∀ (f0 : Fin 512) (f1 : Fin 992),
       (sumFin 512 fun f2=>sumFin 412 fun f3=>if (f3,f2,f1)=(x,y,w) then (36 : Rat) else 0) =
         if f1=w then (36 : Rat) else 0:=by
     intro f0 f1
     rw [sumFin_congr _ _ (e3 f0 f1)]
     by_cases hw : f1=w
     · rw [if_pos hw]
       have h2 : ∀ f2 : Fin 512,(if f1=w∧f2=y then (36 : Rat) else 0) =
           if f2=y then (36 : Rat) else 0:=fun f2=>by simp [hw]
       rw [sumFin_congr _ _ h2,sumFin_ite_eq]
     · rw [if_neg hw]
       have h2 : ∀ f2 : Fin 512,(if f1=w∧f2=y then (36 : Rat) else 0)=0:=fun f2=>by simp [hw]
       rw [sumFin_congr _ _ h2,sumFin_zero]
   have e1 : ∀ f0 : Fin 512,
       (sumFin 992 fun f1=>sumFin 512 fun f2=>sumFin 412 fun f3 =>
         if (f3,f2,f1)=(x,y,w) then (36 : Rat) else 0)=(36 : Rat):=by
     intro f0
     rw [sumFin_congr _ _ (e2 f0),sumFin_ite_eq]
   rw [sumFin_congr _ _ e1,sumFin_const]
   decide +kernel
 exact Rat.le_trans hbound (by rw [heval]; exact Rat.le_refl)
theorem old_slice_eq :
  ((512 * 36 : Nat) : Rat)=((6 : Rat) / (Z3 : Rat)) * ((6 : Rat) / ((512 * Z1 : Nat) : Rat)) * (Z : Rat):=by
 decide +kernel
theorem sumPos_old_le (dl : List (Fin 412 × Fin 512 × Fin 992)) {j : Nat} (hlen : dl.length ≤ j) :
    sumPos (fun p=>if Old dl p then (slots p : Rat) else 0) ≤
      (j : Rat) * ((6 : Rat) / (Z3 : Rat)) * ((6 : Rat) / ((512 * Z1 : Nat) : Rat)) * (Z : Rat):=by
  let C : Rat:=((512 * 36 : Nat) : Rat)
  have hC : 0 ≤ C:=by decide +kernel
  have h1:=sumPos_list_bound (fun p=>(p.f3,p.f2,p.f1)) C hC
    (fun t=>sumPos_low_slice t.1 t.2.1 t.2.2) dl
  have hlenR : (dl.length : Rat) ≤ (j : Rat):=Rat.natCast_le_natCast.mpr hlen
  have h2:=Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_right hlenR hC)
  have heq : C=((6 : Rat) / (Z3 : Rat)) * ((6 : Rat) / ((512 * Z1 : Nat) : Rat)) * (Z : Rat):=old_slice_eq
  rw [heq] at h2
  unfold Old
  grind
def alpha : Rat:=((Z * unitMass : Nat) : Rat) / ((2 ^ 256 : Nat) : Rat)
private theorem filterP_of_true {α : Type} (xs : List α) (P : α → Prop) (h : ∀ a ∈ xs,P a) :
    filterP xs P=xs:=by
  induction xs with
  | nil=>rfl
  | cons a xs ih =>
    rw [filterP_cons_pos (h a (List.mem_cons_self ..)),
        ih (fun b hb=>h b (List.mem_cons_of_mem _ hb))]
private theorem filterP_filterP_imp {α : Type} (xs : List α) (P Q : α → Prop)
    (h : ∀ a,Q a→ P a) : filterP (filterP xs P) Q=filterP xs Q:=by
  induction xs with
  | nil=>rfl
  | cons a xs ih =>
    by_cases hQ : Q a
    · rw [filterP_cons_pos (h a hQ),filterP_cons_pos hQ,filterP_cons_pos hQ,ih]
    · by_cases hP : P a
      · rw [filterP_cons_pos hP,filterP_cons_neg hQ,filterP_cons_neg hQ,ih]
      · rw [filterP_cons_neg hP,filterP_cons_neg hQ,ih]
theorem mass_position_balanced (xs : List World) (x : Query) (hb : Balanced xs x)
  (t : Target) (p : Position) :
  2 ^ 256 * mass xs (fun g=>Pass (fun _=>True) t (g x)∧(readDraw (g x)).pos=p) =
   slots p * unitMass * xs.length:=by
 let h0 : World:=fun _=>0
 have hfree : Fresh (.done ()) h0 x:=fun hm=>absurd hm List.not_mem_nil
 have hcnt:=position_count (.done ()) h0 xs (fun _=>x) hfree hb (fun _ _=>True) (fun _=>t) p
 have hleft : mass xs (fun g=>play g (.done ())=play h0 (.done ()) ∧
   Pass (fun _=>True) t (g x)∧(readDraw (g x)).pos=p) =
   mass xs (fun g=>Pass (fun _=>True) t (g x)∧(readDraw (g x)).pos=p) :=
  mass_congr xs _ _ fun g=>by simp [play]
 have hright : mass xs (fun g=>play g (.done ())=play h0 (.done ()))=xs.length:=by
  rw [mass_eq_filterP_length,filterP_of_true xs _ (fun _ _=>by simp [play])]
 simpa [hleft,hright] using hcnt
theorem mass_position_rat (xs : List World) (x : Query) (hb : Balanced xs x)
  (t : Target) (p : Position) :
  (mass xs (fun g=>Pass (fun _=>True) t (g x)∧(readDraw (g x)).pos=p) : Rat) =
   alpha * ((slots p : Rat) / (Z : Rat)) * (xs.length : Rat):=by
 have hnat:=mass_position_balanced xs x hb t p
 have h256 : ((2 ^ 256 : Nat) : Rat) ≠ 0:=by decide
 have hZ : (Z : Rat) ≠ 0:=by decide
 have hrat : ((2 ^ 256 : Nat) : Rat) *
   (mass xs (fun g=>Pass (fun _=>True) t (g x)∧(readDraw (g x)).pos=p) : Rat) =
   (slots p : Rat) * (unitMass : Rat) * (xs.length : Rat):=by
  have:=congrArg (fun n : Nat=>(n : Rat)) hnat
  simpa [Rat.natCast_mul] using this
 have hdiv : (mass xs (fun g=>Pass (fun _=>True) t (g x)∧(readDraw (g x)).pos=p) : Rat) =
   ((slots p : Rat) * (unitMass : Rat) * (xs.length : Rat)) / ((2 ^ 256 : Nat) : Rat):=by
  have h1:=congrArg (fun r=>r / ((2 ^ 256 : Nat) : Rat)) hrat
  have h2 : ((2 ^ 256 : Nat) : Rat) *
    (mass xs (fun g=>Pass (fun _=>True) t (g x)∧(readDraw (g x)).pos=p) : Rat) / ((2 ^ 256 : Nat) : Rat) =
    (mass xs (fun g=>Pass (fun _=>True) t (g x)∧(readDraw (g x)).pos=p) : Rat):=by
   rw [Rat.mul_comm,Rat.mul_div_cancel h256]
  rw [h2] at h1
  exact h1
 rw [hdiv]
 unfold alpha
 rw [Rat.natCast_mul]
 rw [Rat.div_def,Rat.div_def,Rat.div_def]
 have hzinv : (Z : Rat) * (Z : Rat)⁻¹ = 1:=Rat.mul_inv_cancel _ hZ
 grind
theorem mass_accepted_rat (xs : List World) (x : Query) (hb : Balanced xs x) (t : Target) :
   (mass xs (fun g=>Pass (fun _=>True) t (g x)) : Rat)=alpha * (xs.length : Rat):=by
 have h1 : (mass xs (fun g=>Pass (fun _=>True) t (g x)) : Rat) =
     sumPos (fun p=>(mass xs (fun g=>Pass (fun _=>True) t (g x)∧(readDraw (g x)).pos=p) : Rat)):=by
   rw [← ratSum_ite_one]
   have hpt : ∀ g ∈ xs,(if Pass (fun _=>True) t (g x) then (1 : Rat) else 0) =
       sumPos (fun p=>if Pass (fun _=>True) t (g x)∧(readDraw (g x)).pos=p then (1 : Rat) else 0):=by
     intro g _
     by_cases hp : Pass (fun _=>True) t (g x)
     · rw [if_pos hp]
       have heq : ∀ p : Position,
           (if Pass (fun _=>True) t (g x)∧(readDraw (g x)).pos=p then (1 : Rat) else 0) =
             if p=(readDraw (g x)).pos then (1 : Rat) else 0:=fun p=>by
         by_cases hpe : p=(readDraw (g x)).pos <;> simp [hp,hpe,eq_comm]
       rw [sumPos_congr _ _ heq,sumPos_ite_eq]
     · rw [if_neg hp]
       have heq : ∀ p : Position,
           (if Pass (fun _=>True) t (g x)∧(readDraw (g x)).pos=p then (1 : Rat) else 0)=0:=fun p=>by
         simp [hp]
       rw [sumPos_congr _ _ heq,sumPos_zero]
   rw [ratSum_congr _ _ _ hpt,ratSum_sumPos_swap]
   exact sumPos_congr _ _ fun p=>ratSum_ite_one xs _
 rw [h1]
 have h2:=sumPos_congr _ _ fun p=>mass_position_rat xs x hb t p
 rw [h2]
 have hZ : (Z : Rat) ≠ 0:=by decide
 have hfac : ∀ p : Position,
     alpha * ((slots p : Rat) / (Z : Rat)) * (xs.length : Rat) =
       (alpha * (xs.length : Rat) * (Z : Rat)⁻¹) * (slots p : Rat):=fun p=>by
   rw [Rat.div_def]; grind
 rw [sumPos_congr _ _ hfac,sumPos_mul_left,sumPos_slots]
 have hzinv : (Z : Rat)⁻¹ * (Z : Rat)=1:=Rat.inv_mul_cancel _ hZ
 grind
theorem mass_rejected_rat (xs : List World) (x : Query) (hb : Balanced xs x) (t : Target) :
  (mass xs (fun g => ¬ Pass (fun _=>True) t (g x)) : Rat)=(1 - alpha) * (xs.length : Rat):=by
 have htot : mass xs (fun g=>Pass (fun _=>True) t (g x)) +
   mass xs (fun g => ¬ Pass (fun _=>True) t (g x))=xs.length:=by
  have hdis : ∀ g : World,Pass (fun _=>True) t (g x)→ ¬ Pass (fun _=>True) t (g x)→ False :=
   fun _ h hn=>hn h
  rw [← mass_sum xs _ _ hdis,mass_eq_filterP_length,
    filterP_of_true xs _ (fun _ _=>Classical.em _)]
 have hrat : (mass xs (fun g=>Pass (fun _=>True) t (g x)) : Rat) +
   (mass xs (fun g => ¬ Pass (fun _=>True) t (g x)) : Rat)=(xs.length : Rat):=by
  rw [← Rat.natCast_add,htot]
 rw [mass_accepted_rat xs x hb t] at hrat
 grind
private theorem mgfSum_ask_subset {z : Rat} (hz : 0 ≤ z) {A : Type} (x : Query) (hx : x.1=0)
    (k : Answer→ Plan Query Answer A) (xs : List World) (P : Answer→ Prop) (B : Rat)
    (hk : ∀ a,P a→ mgfLe z (k a) (filterP xs fun h=>h x=a) B) :
    mgfSum z (.ask x k) (filterP xs fun h=>P (h x)) ≤
      z * B * (mass xs (fun h=>P (h x)) : Rat):=by
  let ys:=filterP xs fun h=>P (h x)
  have hylen : (ys.length : Rat)=(mass xs (fun h=>P (h x)) : Rat):=by
    rw [mass_eq_filterP_length]
  rw [← hylen]
  unfold mgfSum
  rw [ratSum_partition_obs ys (fun h=>h x)]
  have hstep : ∀ a ∈ dedupList (ys.map fun h=>h x),
      ratSum (filterP ys fun h=>h x=a) (fun h=>z ^ blocks (play h (.ask x k)).1) ≤
        z * B * ((filterP ys fun h=>h x=a).length : Rat):=by
    intro a ha_mem
    obtain ⟨h0,hm0,rfl⟩:=List.mem_map.mp ((mem_dedupList _ _).mp ha_mem)
    have hPa : P (h0 x):=(mem_filterP.mp hm0).2
    have hfeq : filterP ys (fun h=>h x=h0 x)=filterP xs (fun h=>h x=h0 x) :=
      filterP_filterP_imp xs (fun h=>P (h x)) (fun h=>h x=h0 x) (fun _ hg=>hg.symm ▸ hPa)
    rw [hfeq]
    let Fa:=filterP xs fun h=>h x=h0 x
    have hcongr : ratSum Fa (fun h=>z ^ blocks (play h (.ask x k)).1)=z * mgfSum z (k (h0 x)) Fa:=by
      unfold mgfSum
      rw [← ratSum_mul_left]
      apply ratSum_congr
      intro h hm
      have heq : h x=h0 x:=(mem_filterP.mp hm).2
      simp only [play,blocks,List.map_cons,List.sum_cons,hx,heq]
      rw [Nat.zero_add,rat_pow_add,Rat.pow_succ,Rat.pow_zero]
      grind
    rw [hcongr]
    have hle:=Rat.mul_le_mul_of_nonneg_left (hk (h0 x) hPa) hz
    grind
  have hsum:=ratSum_mono _ _ _ hstep
  have hlen : ratSum (dedupList (ys.map fun h=>h x))
      (fun a=>z * B * ((filterP ys fun h=>h x=a).length : Rat)) =
      z * B * (ys.length : Rat):=by
    rw [ratSum_mul_left,length_partition_obs]
  exact Rat.le_trans hsum (by rw [hlen]; exact Rat.le_refl)
theorem mgfLe_digest_step {z : Rat} (hz : 0 ≤ z) {A : Type} (x : Query) (hx : x.1=0)
    (k : Answer→ Plan Query Answer A) (xs : List World) (hb : Balanced xs x)
    (t : Target) (U : Rat) (B : Position→ Rat)
    (hrej : ∀ a,¬ Pass (fun _=>True) t a→ mgfLe z (k a) (filterP xs fun h=>h x=a) U)
    (hacc : ∀ a,Pass (fun _=>True) t a→
      mgfLe z (k a) (filterP xs fun h=>h x=a) (B (readDraw a).pos)) :
    mgfLe z (.ask x k) xs
      (z * ((1 - alpha) * U + alpha * sumPos (fun p=>(slots p : Rat) / (Z : Rat) * B p))):=by
  unfold mgfLe
  have hsplit : mgfSum z (.ask x k) xs =
      mgfSum z (.ask x k) (filterP xs fun h => ¬ Pass (fun _=>True) t (h x)) +
      mgfSum z (.ask x k) (filterP xs fun h=>Pass (fun _=>True) t (h x)):=by
    unfold mgfSum
    have h1:=ratSum_filterP_add_not xs (fun h=>Pass (fun _=>True) t (h x))
      (fun h=>z ^ blocks (play h (.ask x k)).1)
    grind
  have hRejLe : mgfSum z (.ask x k) (filterP xs fun h => ¬ Pass (fun _=>True) t (h x)) ≤
      z * ((1 - alpha) * U) * (xs.length : Rat):=by
    have h1:=mgfSum_ask_subset hz x hx k xs (fun a => ¬ Pass (fun _=>True) t a) U hrej
    rw [mass_rejected_rat xs x hb t] at h1
    grind
  have hAccDecomp : mgfSum z (.ask x k) (filterP xs fun h=>Pass (fun _=>True) t (h x)) =
      sumPos (fun p=>mgfSum z (.ask x k)
        (filterP xs fun h=>Pass (fun _=>True) t (h x)∧(readDraw (h x)).pos=p)):=by
    unfold mgfSum
    rw [ratSum_filterP_eq_ite]
    have hpt : ∀ h ∈ xs,
        (if Pass (fun _=>True) t (h x) then z ^ blocks (play h (.ask x k)).1 else 0) =
          sumPos (fun p=>if Pass (fun _=>True) t (h x)∧(readDraw (h x)).pos=p
            then z ^ blocks (play h (.ask x k)).1 else 0):=by
      intro h _
      by_cases hp : Pass (fun _=>True) t (h x)
      · rw [if_pos hp]
        have heq : ∀ p : Position,
            (if Pass (fun _=>True) t (h x)∧(readDraw (h x)).pos=p
              then z ^ blocks (play h (.ask x k)).1 else 0) =
              if p=(readDraw (h x)).pos then z ^ blocks (play h (.ask x k)).1 else 0:=fun p=>by
          by_cases hpe : p=(readDraw (h x)).pos <;> simp [hp,hpe,eq_comm]
        rw [sumPos_congr _ _ heq,sumPos_ite_eq]
      · rw [if_neg hp]
        have heq : ∀ p : Position,
            (if Pass (fun _=>True) t (h x)∧(readDraw (h x)).pos=p
              then z ^ blocks (play h (.ask x k)).1 else 0)=0:=fun p=>by
          simp [hp]
        rw [sumPos_congr _ _ heq,sumPos_zero]
    rw [ratSum_congr _ _ _ hpt,ratSum_sumPos_swap]
    exact sumPos_congr _ _ fun p=>by
      rw [ratSum_filterP_eq_ite]
      exact ratSum_congr _ _ _ fun h _=>by
        by_cases hp : Pass (fun _=>True) t (h x)∧(readDraw (h x)).pos=p <;> simp [hp]
  have hAccLe : mgfSum z (.ask x k) (filterP xs fun h=>Pass (fun _=>True) t (h x)) ≤
      z * (alpha * sumPos (fun p=>(slots p : Rat) / (Z : Rat) * B p)) * (xs.length : Rat):=by
    rw [hAccDecomp]
    have hp : ∀ p : Position,
        mgfSum z (.ask x k) (filterP xs fun h=>Pass (fun _=>True) t (h x)∧(readDraw (h x)).pos=p) ≤
          (z * alpha * (xs.length : Rat)) * ((slots p : Rat) / (Z : Rat) * B p):=by
      intro p
      have h1:=mgfSum_ask_subset hz x hx k xs
        (fun a=>Pass (fun _=>True) t a∧(readDraw a).pos=p) (B p)
        (fun a ⟨hp,hpos⟩=>hpos ▸ hacc a hp)
      rw [mass_position_rat xs x hb t p] at h1
      grind
    have hsum:=sumPos_mono _ _ hp
    rw [sumPos_mul_left] at hsum
    grind
  rw [hsplit]
  grind
end A156.P2
end
end
section
namespace A156.Flow
open A156.Trace A156.Sampling A156.Paid A156.Window A156.Digest
variable {A : Type}
def cutOK (z : Answer) : Prop :=
 let v:=(fields z.toNat).v
 v.f₁ < Q₁*B₁ ∧ v.f₂ < Q₂*B₂ ∧ v.f₃ < Q₃*B₃ ∧ gate v < K*T
def carry (z : Answer) : Fin T:=⟨gate (fields z.toNat).v % T,Nat.mod_lt _ (by decide)⟩
def matchesTarget (t : Target) (z : Answer) : Prop :=
 cutOK z∧carry z=t (readDraw z).pos.f3
instance (z : Answer) : Decidable (cutOK z):=by unfold cutOK; infer_instance
instance (t : Target) (z : Answer) : Decidable (matchesTarget t z) :=
 by unfold matchesTarget; infer_instance
theorem matches_pass (m : Mask) (t : Target) (z : Answer) :
  Pass m t z ↔ m (readDraw z).pos∧matchesTarget t z:=by
 have lemmaCut:=decoder_cut z (t (readDraw z).pos.f3)
 dsimp only at lemmaCut
 rw [Pass,lemmaCut]
 simp only [matchesTarget,cutOK,Fin.ext_iff,carry,and_assoc]
structure Dead where
 upper : List (Fin 412)
 middle : List (Fin 412 × Fin 512)
def skip (d : Dead) (p : Position) :=
 p.f3 ∈ d.upper∨(p.f3,p.f2) ∈ d.middle
instance (d : Dead) (p : Position) : Decidable (skip d p):=by unfold skip; infer_instance
def retire (d : Dead) (p : Position) (l : Nat) : Dead :=
 ⟨if l=3 then p.f3::d.upper else d.upper,
  if l=2 then (p.f3,p.f2)::d.middle else d.middle⟩
def Sound (m : Mask) (d : Dead) := ∀ p,skip d p→ ¬ m p
theorem sound_empty (m : Mask) : Sound m ⟨[],[]⟩:=by simp [Sound,skip]
theorem sound_retire {m : Mask} {d : Dead} (ok : Sound m d) (p : Position) (l : Nat)
    (top : l=3→ ∀ q : Position,q.f3=p.f3→ ¬m q)
    (mid : l=2→ ∀ q : Position,(q.f3,q.f2)=(p.f3,p.f2)→ ¬m q) :
    Sound m (retire d p l):=by
  intro q hs
  by_cases u : l=3
  · have v : l ≠ 2 := by omega
    simp only [skip,retire,if_pos u,if_neg v,List.mem_cons] at hs
    rcases hs with (h|h)|h
    · exact top u q h
    · exact ok q (.inl h)
    · exact ok q (.inr h)
  by_cases v : l=2
  · simp only [skip,retire,if_neg u,if_pos v,List.mem_cons] at hs
    rcases hs with h|h|h
    · exact ok q (.inl h)
    · exact mid v q h
    · exact ok q (.inr h)
  exact ok q (by simpa only [skip,retire,if_neg u,if_neg v] using hs)
abbrev Attempt (α : Type):=Salt→ Draw→ Job (Nat ⊕ α)
abbrev Hit (α : Type):=Option (Salt × Answer × α)
def scan (t : Target) (msg : Message) (r : Salt) (a : Attempt A) :
  Nat→ Nat→ Nat→ Dead→ Job (Hit A)
 | 0,_,_,_ => .done none
 | n+1,i,j,d => .ask (hashMsg (salt r i) msg) fun z =>
  if matchesTarget t z ∧ ¬skip d (readDraw z).pos then
   link (a (salt r i) (readDraw z)) fun out =>
    match out with
    | .inr v => .done (some (salt r i,z,v))
    | .inl l=>if 3 < l∨j+1 > 25 then .done none else
     scan t msg r a n (i+1) (j+1) (retire d (readDraw z).pos l)
  else scan t msg r a n (i+1) j d
structure Classifies (h : World) (m : Mask) (a : Attempt A) : Prop where
 success : ∀ r e x,(play h (a r e)).2 = .inr x→ m e.pos
 failed : ∀ r e l,(play h (a r e)).2 = .inl l→ ¬m e.pos
 upper : ∀ r e,(play h (a r e)).2 = .inl 3→ ∀ p : Position,p.f3=e.pos.f3→ ¬m p
 middle : ∀ r e,(play h (a r e)).2 = .inl 2→
   ∀ p : Position,(p.f3,p.f2)=(e.pos.f3,e.pos.f2)→ ¬m p
def First (h : World) (m : Mask) (t : Target) (msg : Message) (r : Salt)
  (i n : Nat) (v : Salt × Answer × A) : Prop :=
 ∃ k,i ≤ k∧k < i+n∧v.1=salt r k∧v.2.1=h (hashMsg (salt r k) msg) ∧
  Pass m t v.2.1∧(∀ s,i ≤ s→ s < k→ ¬Pass m t (h (hashMsg (salt r s) msg)))
theorem delay {h : World} {m : Mask} {t : Target} {msg : Message} {r : Salt}
    {i n : Nat} {v : Salt × Answer × A}
    (skip0 : ¬ Pass m t (h (hashMsg (salt r i) msg))) (b : First h m t msg r (i+1) n v) :
    First h m t msg r i (n+1) v:=by
  obtain ⟨k,hk,kn,he,ha,hp,before⟩:=b
  refine ⟨k,by omega,by omega,he,ha,hp,?_⟩
  intro s hs sk
  by_cases hsi : s=i
  · exact hsi.symm ▸ skip0
  exact before s (by omega) sk
theorem first_success {h : World} {m : Mask} (t : Target) (msg : Message) (r : Salt)
    (a : Attempt A) (cl : Classifies h m a) (n i j : Nat) (d : Dead)
    (ok : Sound m d) (v : Salt × Answer × A)
    (win : (play h (scan t msg r a n i j d)).2=some v) :
    First h m t msg r i n v∧(play h (a v.1 (readDraw v.2.1))).2 = .inr v.2.2:=by
  induction n generalizing i j d with
  | zero=>simp only [scan,play] at win; contradiction
  | succ n ih =>
    let z:=h (hashMsg (salt r i) msg)
    rw [scan] at win
    simp only [play] at win
    by_cases test : matchesTarget t z ∧ ¬skip d (readDraw z).pos
    · simp only [z] at test
      simp only [if_pos test,play_link] at win
      cases eq : (play h (a (salt r i) (readDraw z))).2 with
      | inr x =>
        simp only [z] at eq
        simp only [eq,play,Option.some.injEq] at win
        subst v
        refine ⟨?_,eq⟩
        exact ⟨i,Nat.le_refl i,by omega,rfl,rfl,
          (matches_pass m t z).mpr ⟨cl.success _ _ x eq,test.1⟩,by intros; omega⟩
      | inl l =>
        simp only [z] at eq
        by_cases fail : 3 < l∨j+1 > 25
        · simp only [eq,if_pos fail,play] at win; contradiction
        simp only [eq,if_neg fail] at win
        have nxt:=ih (i+1) (j+1) _ (sound_retire ok _ l
          (fun h3=>cl.upper _ _ (h3 ▸ eq)) (fun h2=>cl.middle _ _ (h2 ▸ eq))) win
        exact ⟨delay (fun p=>cl.failed _ _ l eq ((matches_pass m t z).mp p).1) nxt.1,nxt.2⟩
    · simp only [z] at test
      simp only [if_neg test] at win
      have nxt:=ih (i+1) j d ok win
      refine ⟨delay ?_ nxt.1,nxt.2⟩
      intro hp
      have hc:=(matches_pass m t z).mp hp
      exact test ⟨hc.2,fun hs=>ok _ hs hc.1⟩
end A156.Flow
end
section
noncomputable section
namespace A156.G2.Adaptive
open A156.C4 A156.Sampling A156.Tail A156.Frequency A156.Window A156.Trace A156.Flow A156.Paid
open scoped Classical
def retainedW (E : List Position) : Nat:=(E.map slots).sum
def maskOfE (E : List Position) : Mask:=fun p=>p ∈ E
def totalPass (E : List Position) : Nat:=(E.map total).sum
theorem totalPass_eq (E : List Position) : totalPass E=retainedW E * unitMass :=
 sum_position E
theorem unitMass_pos' : 0 < unitMass := by
 unfold unitMass A156.Digest.K A156.Digest.J
 exact Nat.mul_pos
  (Nat.mul_pos
   (Nat.mul_pos
    (Nat.mul_pos
     (Nat.mul_pos (by decide : 0 < 16) (Nat.mul_pos (by decide) (by decide)))
     (Nat.pow_pos (by decide : 0 < 2)))
    (by decide : 0 < 8112))
   (Nat.pow_pos (by decide : 0 < 52)))
  (by decide : 0 < 178)
theorem totalPass_pos {E : List Position} (h : 0 < retainedW E) : 0 < totalPass E:=by
  rw [totalPass_eq]
  exact Nat.mul_pos h unitMass_pos'
def passAns (y : Target) : (E : List Position)→ Fin (totalPass E)→ Answer
 | [],i=>Fin.elim0 i
 | p :: ps,i =>
  if h : i.val < total p then visit y p ⟨i.val,h⟩
  else passAns y ps ⟨i.val - total p,by
   have hi:=i.isLt
   change i.val < total p + totalPass ps at hi
   omega⟩
def unifPass (y : Target) (E : List Position) (hpos : 0 < totalPass E) : Mean Answer :=
 (uniform (totalPass E) hpos).bind (fun i=>Mean.point (passAns y E i))
def answerPadMean (y : Target) (E : List Position) (hpos : 0 < totalPass E) :
  Nat→ Mean (List Answer)
 | 0=>Mean.point []
 | k + 1 =>
  (unifPass y E hpos).bind (fun a =>
   (answerPadMean y E hpos k).bind (fun rest=>Mean.point (a :: rest)))
theorem unifPass_run (y : Target) (E : List Position) (hpos : 0 < totalPass E)
  (f : Answer→ Rat) :
  (unifPass y E hpos).run f =
   (totalPass E : Rat)⁻¹ * ratSum ((List.finRange (totalPass E)).map (fun i=>f (passAns y E i))) :=
 rfl
theorem answerPadMean_zero (y : Target) (E : List Position) (hpos : 0 < totalPass E)
  (Φ : List Answer→ Rat) :
  (answerPadMean y E hpos 0).run Φ = Φ [] :=
 rfl
theorem answerPadMean_succ (y : Target) (E : List Position) (hpos : 0 < totalPass E)
  (k : Nat) (Φ : List Answer→ Rat) :
  (answerPadMean y E hpos (k + 1)).run Φ =
   (unifPass y E hpos).run (fun a=>(answerPadMean y E hpos k).run (fun rest => Φ (a :: rest))) :=
 rfl
private theorem nodup_flatMap_aux {α β : Type} {l : List α} {f : α → List β}
    (hl : l.Nodup)
    (hf : ∀ a ∈ l,(f a).Nodup)
    (hdisj : ∀ a ∈ l,∀ b ∈ l,a ≠ b→ ∀ y,y ∈ f a→ y ∉ f b) :
    (l.flatMap f).Nodup:=by
  induction l with
  | nil=>simp
  | cons a t ih =>
    obtain ⟨ha_not,hnt⟩:=List.nodup_cons.mp hl
    simp only [List.flatMap_cons]
    rw [List.nodup_append]
    refine ⟨hf a List.mem_cons_self,
      ih hnt (fun b hb=>hf b (List.mem_cons_of_mem a hb))
        (fun x hx y hy hne z hzx hzy =>
          hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hne z hzx hzy),?_⟩
    intro x hxa y hyt heq
    subst heq
    rw [List.mem_flatMap] at hyt
    obtain ⟨b,hbt,hxb⟩:=hyt
    have hne : a ≠ b:=fun he=>ha_not (he ▸ hbt)
    exact hdisj a List.mem_cons_self b (List.mem_cons_of_mem a hbt) hne x hxa hxb
private theorem nodup_map_inj {α β : Type} {l : List α} {f : α → β}
    (hl : l.Nodup) (hinj : ∀ a b,f a=f b→ a=b) : (l.map f).Nodup:=by
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp (fun hne heq=>hne (hinj _ _ heq)) hl
def allPositions : List Position :=
 (List.finRange 512).flatMap fun a =>
  (List.finRange 992).flatMap fun b =>
   (List.finRange 512).flatMap fun c =>
    (List.finRange 412).map fun d=>⟨a,b,c,d⟩
theorem mem_allPositions (p : Position) : p ∈ allPositions:=by
 rcases p with ⟨a,b,c,d⟩
 unfold allPositions
 rw [List.mem_flatMap]
 refine ⟨a,List.mem_finRange a,?_⟩
 rw [List.mem_flatMap]
 refine ⟨b,List.mem_finRange b,?_⟩
 rw [List.mem_flatMap]
 refine ⟨c,List.mem_finRange c,?_⟩
 rw [List.mem_map]
 exact ⟨d,List.mem_finRange d,rfl⟩
theorem allPositions_nodup : allPositions.Nodup:=by
 unfold allPositions
 refine nodup_flatMap_aux (List.nodup_finRange 512) ?_ ?_
 · intro a _
   refine nodup_flatMap_aux (List.nodup_finRange 992) ?_ ?_
   · intro b _
     refine nodup_flatMap_aux (List.nodup_finRange 512) ?_ ?_
     · intro c _
       refine nodup_map_inj (List.nodup_finRange 412) ?_
       intro d1 d2 h
       cases h; rfl
     · intro c1 _ c2 _ hne p h1 h2
       rw [List.mem_map] at h1 h2
       obtain ⟨d1,_,rfl⟩:=h1
       obtain ⟨d2,_,heq⟩:=h2
       cases heq
       exact hne rfl
   · intro b1 _ b2 _ hne p h1 h2
     rw [List.mem_flatMap] at h1 h2
     obtain ⟨c1,_,hc1⟩:=h1
     obtain ⟨c2,_,hc2⟩:=h2
     rw [List.mem_map] at hc1 hc2
     obtain ⟨d1,_,rfl⟩:=hc1
     obtain ⟨d2,_,heq⟩:=hc2
     cases heq
     exact hne rfl
 · intro a1 _ a2 _ hne p h1 h2
   rw [List.mem_flatMap] at h1 h2
   obtain ⟨b1,_,hb1⟩:=h1
   obtain ⟨b2,_,hb2⟩:=h2
   rw [List.mem_flatMap] at hb1 hb2
   obtain ⟨c1,_,hc1⟩:=hb1
   obtain ⟨c2,_,hc2⟩:=hb2
   rw [List.mem_map] at hc1 hc2
   obtain ⟨d1,_,rfl⟩:=hc1
   obtain ⟨d2,_,heq⟩:=hc2
   cases heq
   exact hne rfl
def maskList (M : Mask) : List Position :=
 allPositions.filter (fun p=>decide (M p))
theorem maskList_nodup (M : Mask) : (maskList M).Nodup :=
 allPositions_nodup.filter _
theorem maskOfE_maskList (M : Mask) : maskOfE (maskList M)=M:=by
 funext p
 apply propext
 unfold maskOfE maskList
 rw [List.mem_filter]
 simp [mem_allPositions p]
end A156.G2.Adaptive
end
end
section
namespace A156.Flow
open A156.Trace A156.Sampling A156.Paid A156.Window A156.Digest
open A156.Codec (CodecValue Slot)
abbrev Layer:=Fin 4
def nRanks : Layer→ Nat
 | 0=>0xcde729110fa457f8f690da711889
 | 1=>0xa0746084304fbb4d0189825df491
 | 2=>0xcde729110fa457f8f690da711889
 | _=>0xa0746084304fbb4d0189825df491
def layerSlot : Layer→ Slot
 | 0 => .layer0 | 1 => .layer1 | 2 => .layer2 | _ => .layer3
def low144 (z : Answer):=z.toNat % 2^144
def rank (l : Layer) (z : Answer):=low144 z % nRanks l
def grant (l : Layer) (z : Answer):=low144 z / nRanks l % Codec.carryRad (layerSlot l)
def below (l : Layer) (z : Answer) :=
 low144 z < 111848 * Codec.carryRad (layerSlot l) * nRanks l
theorem wots_limits : ∀ l : Layer,0 < nRanks l ∧
  (2^24/150)=111848∧Codec.carryRad (layerSlot l)=150*2^120/nRanks l ∧
  111848 * Codec.carryRad (layerSlot l) * nRanks l < 2^144:=by decide +kernel
structure Top where
 roots : Pair
 first : Fin 412→ Node
 last : Fin 412→ Node
def Top.target (top : Top) (lf : Fin 412) : Fin T :=
 ⟨(top.last lf).toNat / 2^19 % T,Nat.mod_lt _ (by decide)⟩
def alphabet : Layer→ Nat | 0=>55 | 1=>43 | 2=>55 | _=>43
def lengthAt : Layer→ Nat | 0=>21 | 1=>22 | 2=>21 | _=>22
def sumAt : Layer→ Nat | 0=>439 | 1=>398 | 2=>439 | _=>398
def foldRange (ds : List Nat) (a n t : Nat) : Bool :=
 (List.range n).any fun j=>decide (t ≤ ds.getD (a+j) 0)
def foldOK (l : Layer) (ds : List Nat) : Bool :=
 let a:=lengthAt l - 7
 let t:=(a+1)/2
 foldRange ds (a+4) 3 2 &&
     (foldRange ds a 4 t || foldRange ds (a+4) 3 (t+2))
def usable (l : Layer) (ds : List Nat) : Bool :=
 foldOK l ds && decide (ds.count (alphabet l - 1) ≤ 2)
abbrev Counts:=Array (Array Nat)
def count (c : Counts) (n j : Nat):=(c[n]?.getD #[])[j]?.getD 0
def tables (w total : Nat) : Nat→ Counts
 | 0 => #[#[1]]
 | k+1 =>
   let t:=tables w total k
   let u := (List.range (total+1)).map fun j =>
     ((List.range (min (j+1) w)).map fun d=>count t k (j-d)).sum
   t.push u.toArray
def select (size : Nat→ Nat) : Nat→ Nat→ Nat→ Nat × Nat
 | 0,d,r=>(d,r)
 | fuel+1,d,r =>
  let c:=size d
  if r < c then (d,r) else select size fuel (d+1) (r-c)
def half (c : Counts) (w : Nat) : Nat→ Nat→ Nat→ List Nat
 | 0,_,_=>[]
 | k+1,u,r =>
  let q:=select (fun d=>if d ≤ u then count c k (u-d) else 0) w 0 r
  q.1 :: half c w k (u-q.1) q.2
def unrank (l : Layer) (r : Nat) : List Nat :=
 let w:=alphabet l
 let u:=sumAt l
 let a:=(lengthAt l + 1)/2
 let b:=lengthAt l / 2
 let c:=tables w u a
 let q:=select (fun j=>count c a j * count c b (u-j)) u 0 r
 let right:=count c b (u-q.1)
 half c w a q.1 (q.2/right) ++ half c w b (u-q.1) (q.2%right)
def limit : Layer→ Nat | 0=>629103 | 1=>996729 | 2=>927075 | _=>1447367
instance (l : Layer) (z : Answer) : Decidable (below l z):=by unfold below; infer_instance
inductive Decision where
 | take | refuse | miss
 deriving DecidableEq,Repr
def judge (l : Layer) (nd : Node) (z : Answer) : Decision :=
 if below l z∧grant l z=nd.toNat % Codec.carryRad (layerSlot l) then
  if usable l (unrank l (rank l z)) then .take else .refuse
 else .miss
theorem take_good (l : Layer) (nd : Node) (z : Answer) (hit : judge l nd z = .take) :
   below l z∧grant l z=nd.toNat % Codec.carryRad (layerSlot l) ∧
   foldOK l (unrank l (rank l z))=true ∧
   (unrank l (rank l z)).count (alphabet l - 1) ≤ 2:=by
 unfold judge at hit
 split at hit
 · rename_i ok
   split at hit
   · rename_i good
     exact ⟨ok.1,ok.2,by simpa [usable] using good⟩
   contradiction
 contradiction
def transition (left : Nat) : Decision→ Option Nat
 | .miss=>some left
 | .refuse=>if left=0 then none else some (left-1)
 | .take=>none
def search {M : Type} (next : M→ Job (Option (M × Pair))) (p : Position)
    (l : Layer) (nd : Node) : Nat→ Nat→ M→ Job (Option (M × Pair))
  | 0,_,_ => .done none
  | n+1,j,x=>link (next x) fun pick =>
    match pick with
    | none => .done none
    | some (y,q) => .ask (wotsKey p l q) fun z =>
      let verdict:=judge l nd z
      if verdict = .take then .done (some (y,q)) else
        match transition j verdict with
        | none => .done none
        | some k=>search next p l nd n k y
structure Signer (Mat : Type) where
 chooseTop : List Node→ Job (Option Top)
 init : Key→ List Node→ Top→ Draw→ Mat
 prepare : Key→ Top→ Draw→ Layer→ Mat→ Job (Mat × Node)
 next : Key→ Top→ Draw→ Layer→ Mat→ Node→ Job (Option (Mat × Pair))
 save : Mat→ Layer→ Pair→ Nat→ Mat
 finish : Key→ Top→ (r : Salt)→ Draw→ Mat→ Job {v : CodecValue // v.salt=r.toFin}
variable {M : Type} (s : Signer M)
def stage (k : Key) (top : Top) (d : Draw) (l : Layer) (x : M)
  (next : M→ Job (Nat ⊕ CodecValue)) : Job (Nat ⊕ CodecValue) :=
 link (if l=3 then .done (x,top.first d.pos.f3) else s.prepare k top d l x) fun pre =>
 link (search (fun u=>s.next k top d l u pre.2) d.pos l pre.2 (limit l) 13 pre.1) fun selected =>
 match selected with
 | none => .done (.inl l.val)
 | some (u,pair) => .ask (wotsKey d.pos l pair) fun z =>
   next (s.save u l pair (rank l z))
def attempt (k : Key) (rows : List Node) (top : Top) : Attempt CodecValue :=
 fun r d =>
  stage s k top d 0 (s.init k rows top d) fun x =>
  stage s k top d 1 x fun y =>
  stage s k top d 2 y fun z =>
  stage s k top d 3 z fun w =>
  link (s.finish k top r d w) fun v => .done (.inr v.val)
structure Gates where
 fts : Position→ Bool
 lower0 : Nat→ Bool
 lower1 : Nat→ Bool
 lower2 : Nat→ Bool
def code (g : Gates) (p : Position) : Option Nat :=
 if g.fts p then
  if g.lower0 (treeAt p 0) then
   if g.lower1 (treeAt p 1) then
    if g.lower2 (treeAt p 2) then none else some 3
   else some 2
  else some 1
 else some 0
def keep (g : Gates) (p : Position) : Prop:=code g p=none
def outcome {A : Type} : Nat ⊕ A→ Option Nat
  | .inl l=>some l | .inr _=>none
def Agrees {A : Type} (h : World) (g : Gates) (a : Attempt A) : Prop :=
  ∀ r d,outcome (play h (a r d)).2=code g d.pos
theorem law_of_gates {A : Type} {h : World} {g : Gates} {a : Attempt A} (f : Agrees h g a) :
    Classifies h (keep g) a:=by
  constructor
  · intro r e x eq
    unfold keep
    rw [← f r e,eq]
    rfl
  · intro r e l eq
    unfold keep
    rw [← f r e,eq]
    simp [outcome]
  · intro r e eq q h3
    have k:=f r e
    rw [eq] at k
    simp only [outcome,code] at k
    have bad : g.lower2 (treeAt e.pos 2)=false:=by grind
    have same : treeAt q 2=treeAt e.pos 2:=by simp [treeAt,h3]
    simp [keep,code,same,bad]; grind
  · intro r e eq q hp
    have k:=f r e
    rw [eq] at k
    simp only [outcome,code] at k
    have bad : g.lower1 (treeAt e.pos 1)=false:=by grind
    have same : treeAt q 1=treeAt e.pos 1:=by
      obtain ⟨h3,h2⟩:=Prod.mk.inj hp
      simp [treeAt,h3,h2]
    simp [keep,code,same,bad]; grind
end A156.Flow
end
section
namespace A156.Poly
open A156.Flow
def B:=(2:Nat)^144
theorem pos : 0 < B:=by decide
theorem wide : 1 < B:=by decide
def dig (x i : Nat):=x / B^i % B
def shift (f : Nat→ Nat):=fun i=>f (i+1)
def pack : Nat→ (Nat→ Nat)→ Nat
 | 0,_=>0
 | n+1,f=>f 0 + B*pack n (shift f)
theorem dig_zero (x : Nat) : dig x 0=x % B:=by simp [dig]
theorem dig_shift (x : Nat) : shift (dig x)=dig (x/B):=by
 funext i
 rw [shift,dig,dig,Nat.pow_succ',Nat.div_div_eq_div_mul]
theorem reconstruct (x n : Nat) : pack n (dig x)=x % B^n:=by
 induction n generalizing x with
 | zero=>simp [pack,Nat.mod_one]
 | succ n ih =>
  rw [pack,dig_zero,dig_shift,ih,Nat.pow_succ',Nat.mod_mul]
theorem linear (f g : Nat→ Nat) (c n : Nat) :
  pack n (fun i=>c*f i + g i)=c*pack n f + pack n g:=by
 induction n generalizing f g with
 | zero=>simp [pack]
 | succ n ih =>
  change c*f 0 + g 0 + B*pack n (fun i=>c*shift f i + shift g i)=_
  rw [ih,pack,pack,Nat.mul_add,Nat.mul_add,Nat.mul_left_comm B c]
  omega
def conv (f g : Nat→ Nat) : Nat→ Nat
 | 0=>f 0 * g 0
 | n+1=>f 0 * g (n+1) + conv (shift f) g n
theorem multiply (f g : Nat→ Nat) (n : Nat) :
  pack (n+1) (conv f g)=f 0 * pack (n+1) g + B*pack n (conv (shift f) g):=by
 have e : shift (conv f g)=fun i=>f 0*shift g i + conv (shift f) g i:=by
  funext i; rw [shift,conv]; rfl
 rw [pack,conv,e,linear,pack,Nat.mul_add,Nat.mul_add,Nat.mul_left_comm B]
 omega
theorem mod_eq (x y n : Nat) :
  pack n (conv (dig x) (dig y)) % B^n=(x*y) % B^n:=by
 induction n generalizing x with
 | zero=>simp [Nat.mod_one]
 | succ n ih =>
  rw [multiply,dig_zero,dig_shift,reconstruct]
  let z:=pack n (conv (dig (x/B)) (dig y))
  have e : B*z % B^(n+1)=B*(x/B*y) % B^(n+1):=by
   rw [Nat.pow_succ',Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,show z % B^n=_ from ih (x/B)]
  rw [← Nat.add_mod_mod,e,Nat.add_mod_mod,← Nat.mod_add_mod,Nat.mul_mod_mod,
    Nat.mod_add_mod,← Nat.mul_assoc,← Nat.add_mul,Nat.mod_add_div]
theorem extract (f : Nat→ Nat) (n i : Nat) (hi : i < n)
  (h : ∀ j < n,f j < B) : dig (pack n f) i=f i:=by
 induction n generalizing i f with
 | zero=>omega
 | succ n ih =>
  have h0:=h 0 (Nat.zero_lt_succ _)
  cases i with
  | zero =>
   rw [dig_zero,pack,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h0]
  | succ i =>
   rw [dig,Nat.pow_succ',← Nat.div_div_eq_div_mul,pack,Nat.add_mul_div_left _ _ pos,
     Nat.div_eq_of_lt h0,Nat.zero_add]
   exact ih (shift f) i (Nat.lt_of_succ_lt_succ hi)
    (fun j hj=>h (j+1) (Nat.succ_lt_succ hj))
theorem no_carry (x y i : Nat) (small : ∀ k ≤ i,conv (dig x) (dig y) k < B) :
   dig (x*y) i=conv (dig x) (dig y) i:=by
 let c:=conv (dig x) (dig y)
 have a : pack (i+1) c % (B^i*B)=x*y % (B^i*B):=by
   rw [← Nat.pow_succ]; exact mod_eq _ _ _
 have e:=congrArg (· / B^i) a
 rw [Nat.mod_mul_right_div_self,Nat.mod_mul_right_div_self] at e
 exact e.symm.trans (extract c (i+1) i (Nat.lt_succ_self _) (fun j hj=>small j (by omega)))
def poly : Nat→ Nat | 0=>0 | k+1=>1+B*poly k
theorem poly_digit (w i : Nat) : dig (poly w) i=if i < w then 1 else 0:=by
 induction w generalizing i with
 | zero=>simp [dig,poly]
 | succ w ih =>
  cases i with
  | zero =>
   rw [dig_zero,poly,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt wide,if_pos (by omega)]
  | succ i =>
   rw [dig,Nat.pow_succ',← Nat.div_div_eq_div_mul,poly,Nat.add_mul_div_left _ _ pos,
     Nat.div_eq_of_lt wide,Nat.zero_add]
   change dig (poly w) i=_
   rw [ih]
   simp
def sigma (n : Nat) (a : Nat→ Nat):=((List.range n).map a).sum
theorem shift_sum (n : Nat) (f : Nat→ Nat) :
  sigma (n+1) f=f 0 + sigma n (shift f):=by
 simp only [sigma,List.range_succ_eq_map,List.map_cons,List.sum_cons,List.map_map]
 rfl
theorem sigma_eq {n : Nat} {f g : Nat→ Nat} (e : ∀ i < n,f i=g i) :
    sigma n f=sigma n g:=by
  apply congrArg List.sum
  exact List.map_congr_left fun i hi=>e i (List.mem_range.mp hi)
theorem sigma_le {n m : Nat} {f : Nat→ Nat} (e : ∀ i < n,f i ≤ m) :
    sigma n f ≤ n*m:=by
  induction n generalizing f with
  | zero=>simp [sigma]
  | succ n ih =>
    rw [shift_sum,Nat.succ_mul,Nat.add_comm (n*m)]
    exact Nat.add_le_add (e 0 (by omega)) (ih fun i hi=>e (i+1) (by omega))
theorem conv_sum (f g : Nat→ Nat) (n : Nat) :
   conv f g n=sigma (n+1) (fun i=>f i*g (n-i)):=by
 induction n generalizing f with
 | zero=>simp [conv,sigma]
 | succ n ih =>
   rw [shift_sum,conv,ih]
   apply congrArg (f 0*g (n+1) + ·)
   apply sigma_eq
   intro i hi
   rw [shift,shift,Nat.succ_sub_succ_eq_sub]
theorem by_digit (w x j : Nat) :
   conv (dig (poly w)) (dig x) j =
     sigma (min (j+1) w) (fun d=>dig x (j-d)):=by
 rw [conv_sum]
 by_cases hw : j+1 ≤ w
 · rw [Nat.min_eq_left hw]
   apply sigma_eq
   intro d hd
   rw [poly_digit,if_pos (by omega),Nat.one_mul]
 · rw [Nat.min_eq_right (by omega)]
   have cut:=List.range_add (n:=w) (m:=j+1-w)
   rw [Nat.add_sub_of_le (by omega)] at cut
   unfold sigma
   rw [cut,List.map_append,List.sum_append]
   have tail : (List.map (fun i=>dig (poly w) i * dig x (j - i))
       (List.map (fun a=>w + a) (List.range (j+1-w)))).sum=0:=by
     rw [List.map_map]
     simp [Function.comp_def,poly_digit,show ∀ i,¬w+i<w from fun i=>by omega]
     clear cut
     generalize List.range (j+1-w)=zs
     induction zs with
     | nil=>rfl
     | cons a zs ih=>rw [List.map_cons,List.sum_cons,ih]
   rw [tail,Nat.add_zero]
   apply congrArg List.sum
   refine List.map_congr_left ?_
   intro i hi
   rw [poly_digit,if_pos (List.mem_range.mp hi),Nat.one_mul]
theorem numeric : ∀ l : Layer,
  dig (poly (alphabet l)^lengthAt l) (sumAt l)=nRanks l ∧
  (sumAt l + 1) * alphabet l ^ lengthAt l < B∧0 < alphabet l:=by decide +kernel
end A156.Poly
end
section
namespace A156.Poly
open A156.Flow
theorem tables_size (w u n : Nat) : (tables w u n).size=n+1:=by
 induction n with
 | zero=>rfl
 | succ n ih=>rw [tables,Array.size_push,ih]
theorem stable (w u a n j : Nat) (hn : n ≤ a) :
   count (tables w u a) n j=count (tables w u n) n j:=by
 induction a with
 | zero=>rw [show n=0 by omega]
 | succ a ih =>
   by_cases e : n=a+1
   · rw [e]
   have h : n ≤ a:=by omega
   rw [tables,count,Array.getElem?_push,tables_size,if_neg e]
   exact ih h
theorem start_count (w u j : Nat) :
  count (tables w u 0) 0 j=if j=0 then 1 else 0:=by
 cases j with
 | zero=>rfl
 | succ j =>
  change ((#[1] : Array Nat)[j+1]?).getD 0=_
  rw [Array.getElem?_eq_none (by simp),if_neg (by omega)]
  rfl
theorem recurrence (w u n j : Nat) (hj : j ≤ u) :
  count (tables w u (n+1)) (n+1) j =
   sigma (min (j+1) w) (fun d=>count (tables w u n) n (j-d)):=by
 rw [tables,count,Array.getElem?_push,tables_size,if_pos rfl]
 simp only [Option.getD_some,List.getElem?_toArray,List.getElem?_map,
  List.getElem?_range (by omega : j < u+1),Option.map_some]
 rfl
theorem pow_bounds (w u m : Nat) (hw : 0 < w) (hb : w^m < B) :
  ∀ n ≤ m,∀ j ≤ u,
   count (tables w u n) n j=dig (poly w ^ n) j∧dig (poly w ^ n) j ≤ w^n:=by
 intro n
 induction n with
 | zero =>
  intro hn j _
  rw [start_count,Nat.pow_zero,Nat.pow_zero]
  cases j with
  | zero=>rw [dig_zero,Nat.mod_eq_of_lt wide]; simp
  | succ j =>
   have hp : 1 < B^(j+1) :=
    Nat.lt_of_lt_of_le wide (by simpa using (Nat.pow_le_pow_right pos (show 1 ≤ j+1 by omega)))
   rw [dig,Nat.div_eq_of_lt hp]
   simp
 | succ n ih =>
  intro hn j hj
  have ih' := ih (by omega)
  have sm : ∀ k ≤ u,conv (dig (poly w)) (dig (poly w ^ n)) k ≤ w^(n+1):=by
   intro k hk
   rw [by_digit,Nat.pow_succ']
   apply Nat.le_trans _ (Nat.mul_le_mul_right (w^n) (Nat.min_le_right (k+1) w))
   exact sigma_le fun i _ => (ih' (k-i) (by omega)).2
  have one : dig (poly w ^ (n+1)) j =
    conv (dig (poly w)) (dig (poly w ^ n)) j:=by
   rw [Nat.pow_succ']
   exact no_carry _ _ _ fun k hk=>Nat.lt_of_le_of_lt
    (Nat.le_trans (sm k (by omega)) (Nat.pow_le_pow_right hw hn)) hb
  rw [one]
  refine ⟨?_,sm j hj⟩
  rw [recurrence w u n j hj,by_digit]
  apply sigma_eq
  exact fun i _ => (ih' _ (by omega)).1
def left (l : Layer):=(lengthAt l+1)/2
def right (l : Layer):=lengthAt l/2
def grid (l : Layer):=tables (alphabet l) (sumAt l) (left l)
def bin (l : Layer) (j : Nat) :=
 count (grid l) (left l) j * count (grid l) (right l) (sumAt l-j)
theorem split_shape (l : Layer) :
  left l + right l=lengthAt l∧right l ≤ left l:=by
 unfold left right
 omega
theorem exact_population (l : Layer) : sigma (sumAt l+1) (bin l)=nRanks l:=by
 let w:=alphabet l
 let m:=lengthAt l
 let u:=sumAt l
 obtain ⟨eq,small,hw⟩:=numeric l
 have base : w^m < B:=by
   have e:=Nat.mul_le_mul_right (w^m) (show 1 ≤ u + 1 by omega)
   rw [Nat.one_mul] at e
   exact Nat.lt_of_le_of_lt e small
 have H:=pow_bounds w u m hw base
 have hm : left l + right l=m:=(split_shape l).1
 have L:=H (left l) (by omega)
 have R:=H (right l) (by omega)
 let x:=poly w ^ left l
 let y:=poly w ^ right l
 have valid : ∀ k ≤ u,conv (dig x) (dig y) k < B:=by
   intro k hk
   rw [conv_sum]
   apply Nat.lt_of_le_of_lt _ small
   apply Nat.le_trans _ (Nat.mul_le_mul_right (w^m) (show k+1 ≤ u+1 by omega))
   refine sigma_le ?_
   intro i hi
   suffices dig x i * dig y (k-i) ≤ w^left l * w^right l by
     rw [← Nat.pow_add,hm] at this
     exact this
   exact Nat.mul_le_mul (L i (by omega)).2 (R (k-i) (by omega)).2
 have hxy : x*y=poly (alphabet l)^lengthAt l:=by
   unfold x y
   rw [← Nat.pow_add,(split_shape l).1]
 calc
   sigma (sumAt l+1) (bin l)=conv (dig x) (dig y) u:=by
     rw [conv_sum]
     apply sigma_eq
     intro i hi
     rw [bin,grid,stable _ _ (left l) (right l) _ (split_shape l).2]
     congr 1
     · exact (L i (by omega)).1
     · exact (R (u-i) (by omega)).1
   _=dig (x*y) u:=(no_carry x y u valid).symm
   _=nRanks l:=by rw [hxy]; exact eq
end A156.Poly
end
section
namespace A156.Flow
open A156.Trace A156.Sampling A156.Paid A156.Window
open A156.Codec (CodecValue)
variable {M : Type} (s : Signer M)
abbrev Tab:=List Node × Option Top
def choose (rows : List Node) : Job Tab :=
 link (s.chooseTop rows) fun top => .done (rows,top)
def table (k : Key) : Job Tab:=link (topRows k) (choose s)
def root : Tab→ Pair
 | (_,none)=>(0,0)
 | (_,some t)=>t.roots
def keygen (sk : Secret) : Job Key :=
 link (table s (seedOf sk)) fun u => .ask (rootKey (root u)) fun z => .done (pkOf z)
def encoded (v : Hit CodecValue):=v.map fun x=>Codec.encode x.2.2
def after (sk : Secret) (msg : Message) (n : Nat) : Tab→ Job (Option Signature)
 | (_,none) => .done none
 | (rows,some t) => .ask (secretMsg (prfOf sk) msg) fun z =>
  link (scan t.target msg (saltOf z) (attempt s (seedOf sk) rows t) n 0 0 ⟨[],[]⟩)
   fun v => .done (encoded v)
def runSign (sk : Secret) (msg : Message) (n : Nat) : Job (Option Signature) :=
 link (table s (seedOf sk)) (after s sk msg n)
def sign (sk : Secret) (msg : Message):=runSign s sk msg (2^26)
def record (h : World) (sk : Secret) (msg : Message) : Record :=
 let v:=play h (sign s sk msg)
 ⟨msg,v.2,v.1⟩
attribute [local irreducible] topRows scan attempt search
theorem prefix_floor {A : Type} (k : Key) (f : Tab→ Job A) (h : World) :
    381615 ≤ (play h (link (table s k) f)).1.length ∧
    381615 ≤ blocks (play h (link (table s k) f)).1:=by
  rw [link_calls,link_blocks,table,link_calls,link_blocks,(table_size k h).1,(table_size k h).2]
  exact ⟨Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _),
         Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)⟩
def ValidSalt (r : Salt) (u : Nat ⊕ CodecValue) : Prop :=
 ∀ v,u = .inr v→ v.salt=r.toFin
theorem stage_salt (k : Key) (top : Top) (d : Draw) (l : Layer) (x : M)
   (rest : M→ Job (Nat ⊕ CodecValue)) (h : World) (r : Salt)
   (ok : ∀ y,ValidSalt r (play h (rest y)).2) :
   ValidSalt r (play h (stage s k top d l x rest)).2:=by
 unfold stage
 simp only [play_link]
 split
 · simp [play,ValidSalt]
 · simp only [play]
   exact ok _
theorem attempt_salt (k : Key) (top : Top) (rows : List Node) (d : Draw) (h : World) (r : Salt) :
  ValidSalt r (play h (attempt s k rows top r d)).2:=by
 unfold attempt
 refine stage_salt _ _ _ _ _ _ _ _ _ fun _ =>
  stage_salt _ _ _ _ _ _ _ _ _ fun _ =>
  stage_salt _ _ _ _ _ _ _ _ _ fun _ =>
  stage_salt _ _ _ _ _ _ _ _ _ ?_
 intro x v eq
 simp only [play_link,play,Sum.inr.injEq] at eq
 subst v
 exact (play h (s.finish k top r d x)).2.property
theorem link_result {A B : Type} (h : World) (p : Job A) (f : A→ Job B) :
    (play h (link p f)).2=(play h (f (play h p).2)).2:=by rw [play_link]
theorem ask_result {A : Type} (h : World) (x : Query) (f : Answer→ Job A) :
    (play h (.ask x f)).2=(play h (f (h x))).2:=rfl
theorem done_result {A : Type} (h : World) (x : A) : (play h (.done x)).2=x:=rfl
theorem sign_result (h : World) (sk : Secret) (msg : Message) (rows : List Node) (t : Top)
  (n : Nat) (found : (play h (table s (seedOf sk))).2=(rows,some t)) :
  (play h (runSign s sk msg n)).2 =
  encoded (play h (scan t.target msg (saltOf (h (secretMsg (prfOf sk) msg)))
   (attempt s (seedOf sk) rows t) n 0 0 ⟨[],[]⟩)).2:=by
 rw [runSign,link_result,found,after,ask_result,link_result,done_result]
theorem signed (h : World) (sk : Secret) (msg : Message) (rows : List Node) (t : Top)
  (n : Nat) (g : Gates) (v : Signature)
  (found : (play h (table s (seedOf sk))).2=(rows,some t))
  (cl : Agrees h g (attempt s (seedOf sk) rows t))
  (win : (play h (runSign s sk msg n)).2=some v) :
  ∃ w : Salt × Answer × CodecValue,
   First h (keep g) t.target msg (saltOf (h (secretMsg (prfOf sk) msg))) 0 n w ∧
   Codec.decode v=some w.2.2∧w.2.2.salt=w.1.toFin ∧
   (play h (attempt s (seedOf sk) rows t w.1 (readDraw w.2.1))).2 = .inr w.2.2:=by
 rw [sign_result s h sk msg rows t n found,encoded,Option.map_eq_some_iff] at win
 obtain ⟨w,winner,eq⟩:=win
 obtain ⟨first,att⟩:=first_success _ _ _ _ (law_of_gates cl) _ _ _ _ (sound_empty _) w winner
 have saltOK:=attempt_salt s (seedOf sk) t rows (readDraw w.2.1) h w.1 w.2.2 att
 refine ⟨w,first,?_,saltOK,att⟩
 exact (congrArg Codec.decode eq.symm).trans (Codec.decode_encode w.2.2)
end A156.Flow
end
section
namespace A156.Detach
open A156.Flow A156.Sampling A156.Paid A156.Window
def tag (x : Query):=value x % 256
theorem one_tag (a : Nat) : tag (one a)=a % 256:=by
 change (BitVec.ofNat 512 a).toNat % 256=_
 rw [BitVec.toNat_ofNat]
 omega
theorem circuit_tag (k l t i j d : Nat) (ns : List Node) :
   tag (circuit k l t i j d ns)=0:=by
 unfold circuit
 split
 · simp only [tag,value,BitVec.toNat_ofNat,hdr]
   omega
 rw [one_tag]
 unfold hdr
 omega
theorem group_tag (s : Key) (l t g i : Nat) :
  tag (groupKey s l t g i)=1:=by
 rw [groupKey,one_tag]
 unfold hdr
 omega
theorem secret_tag (k : Key) (m : Message) :
  tag (secretMsg k m)=2:=by rw [secretMsg,one_tag]; omega
theorem hash_tag (r : Salt) (m : Message) :
  tag (hashMsg r m)=3:=by rw [hashMsg,one_tag]; omega
theorem wots_tag (p : Position) (l : Layer) (x : Pair) :
  tag (wotsKey p l x)=4:=by
 simp only [wotsKey,one_tag]
 omega
theorem root_tag (x : Pair) : tag (rootKey x)=0:=circuit_tag ..
theorem tag_ne {x y : Query} {u v : Nat} (a : tag x=u) (b : tag y=v)
    (ne : u ≠ v) : x ≠ y:=fun h=>ne (a.symm.trans ((congrArg tag h).trans b))
def Away (x : Query) := ∀ r m,x ≠ hashMsg r m
def NoPrf (x : Query) := ∀ k m,x ≠ secretMsg k m
def Core (x : Query):=tag x ≤ 1
theorem core_away {x : Query} (c : Core x) : Away x:=by
  intro r m e
  rw [Core,e,hash_tag] at c
  contradiction
theorem core_noPrf {x : Query} (c : Core x) : NoPrf x:=by
  intro k m e
  rw [Core,e,secret_tag] at c
  contradiction
theorem wots_away (p : Position) (l : Layer) (x : Pair) : Away (wotsKey p l x) :=
 fun r m=>tag_ne (wots_tag p l x) (hash_tag r m) (by decide)
theorem secret_away (k : Key) (m : Message) : Away (secretMsg k m) :=
 fun r m' => (msg_prf r m' m k).symm
theorem root_core (x : Pair) : Core (rootKey x):=by rw [Core,root_tag]; decide
theorem circuit_core (k l t i j d : Nat) (ns : List Node) :
  Core (circuit k l t i j d ns):=by rw [Core,circuit_tag]; decide
theorem group_core (s : Key) (l t g i : Nat) :
  Core (groupKey s l t g i):=by rw [Core,group_tag]; decide
end A156.Detach
end
section
namespace A156.Detach
open A156.Flow A156.Sampling A156.Paid A156.Window
theorem one_eq {x : Query} (sz : x.1=0) : x=one (value x):=by
  rcases x with ⟨n,w⟩
  change n=0 at sz
  subst n
  change (⟨0,w⟩ : Query)=⟨0,BitVec.ofNat 512 w.toNat⟩
  change BitVec 512 at w
  simp
theorem prf_bits (k : Key) (m : Message) :
  value (secretMsg k m)=2 + k.toNat * 2^64 + m.toNat * 2^192:=by
 change (BitVec.ofNat 512 _).toNat=_
 rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
 have hk : k.toNat < 2^128:=k.isLt
 have hm : m.toNat < 2^256:=m.isLt
 omega
def PrfShape (x : Query) : Prop :=
 x.1=0∧value x % 2^64=2∧value x < 2^448
theorem prf_shape (x : Query) :
   PrfShape x ↔ ∃ k m,x=secretMsg k m:=by
 constructor
 · rintro ⟨a,b,c⟩
   refine ⟨BitVec.ofNat 128 (value x / 2^64),BitVec.ofNat 256 (value x / 2^192),?_⟩
   conv=>lhs; rw [one_eq a]
   unfold secretMsg
   apply congrArg one
   rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat]
   omega
 · rintro ⟨k,m,rfl⟩
   refine ⟨rfl,?_⟩
   rw [prf_bits]
   have hk : k.toNat < 2^128:=k.isLt
   have hm : m.toNat < 2^256:=m.isLt
   omega
end A156.Detach
end
section
noncomputable section
namespace A156.Hazard
open A156.Flow A156.Window A156.Trace A156.Sampling A156.Frequency A156.Paid
open A156.Early.Weighted
open scoped Classical
def marked {I X : Type} (D : List I) (pred : I→ X→ Prop) (x : X) :=
  D.filter (fun i=>decide (pred i x))
theorem marked_mem {I X : Type} (D : List I) (pred : I→ X→ Prop) (x : X) (i : I) :
    i ∈ marked D pred x ↔ i ∈ D∧pred i x:=by simp [marked]
theorem marked_length {I X : Type} (D : List I) (pred : I→ X→ Prop) (x : X) :
    (marked D pred x).length =
      (D.map (fun i=>if pred i x then 1 else 0 : I→ Nat)).sum:=by
  induction D with
  | nil=>rfl
  | cons i D ih =>
    unfold marked at *
    by_cases h : pred i x <;> simp [h,ih,Nat.add_comm]
theorem marked_cap {I X : Type} (D : List I) (pred : I→ X→ Prop) (x : X)
    (nd : D.Nodup) (seen : List I) (sub : ∀ i ∈ D,pred i x→ i ∈ seen) :
    (marked D pred x).length ≤ seen.length:=by
  have clean : (marked D pred x).Nodup:=nd.sublist List.filter_sublist
  apply clean.length_le_of_subset
  intro i hi
  obtain ⟨mem,h⟩:=(marked_mem D pred x i).mp hi
  exact sub i mem h
theorem marked_exact {I X : Type} (xs : List X) (D : List I) (D0 : Nat)
    (hit used : I→ X→ Prop)
    (price : ∀ i ∈ D,D0 * mass xs (hit i)=mass xs (used i)) :
    D0 * wsum xs (fun x=>(marked D hit x).length) =
         wsum xs (fun x=>(marked D used x).length):=by
  have count (P : I→ X→ Prop) :
      wsum xs (fun x=>(marked D P x).length)=(D.map (fun i=>mass xs (P i))).sum:=by
    simp only [marked_length]
    rw [← wsum_sum_list xs D (fun i x=>if P i x then 1 else 0)]
    simp only [wsum_ind_eq_mass]
  rw [count hit,count used]
  clear count
  induction D with
  | nil=>simp
  | cons i D ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Nat.left_distrib,
      price i List.mem_cons_self,ih (fun j hj=>price j (List.mem_cons_of_mem _ hj))]
theorem marked_bill {I X : Type} (xs : List X) (D : List I) (D0 : Nat)
    (hit used : I→ X→ Prop)
    (price : ∀ i ∈ D,D0 * mass xs (hit i)=mass xs (used i))
    (loss : X→ Prop) (cover : ∀ x ∈ xs,loss x→ ∃ i ∈ D,hit i x) :
    D0 * mass xs loss ≤ wsum xs (fun x=>(marked D used x).length):=by
  rw [← marked_exact xs D D0 hit used price,← wsum_ind_eq_mass]
  apply Nat.mul_le_mul_left
  apply wsum_le
  intro x hx
  by_cases h : loss x
  · rw [if_pos h]
    obtain ⟨i,hi,eq⟩:=cover x hx h
    exact List.length_pos_of_mem ((marked_mem ..).mpr ⟨hi,eq⟩)
  · rw [if_neg h]
    exact Nat.zero_le _
end A156.Hazard
end
end
section
noncomputable section
namespace A156.Hazard
open A156.Flow A156.Window A156.Trace A156.Sampling A156.Frequency A156.Paid
open A156.Early.Weighted
open scoped Classical
private def pkLow (r : Key) (i : Fin (2^128)) : Answer :=
 BitVec.ofNat 256 (i.val * 2^128 + r.toNat)
private theorem pkLow_toNat (r : Key) (i : Fin (2^128)) :
  (pkLow r i).toNat=i.val * 2^128 + r.toNat:=by
 unfold pkLow
 rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
 have hi : i.val < 2^128:=i.isLt
 have hr : r.toNat < 2^128:=r.isLt
 omega
private theorem pkOf_toNat (a : Answer) : (pkOf a).toNat=a.toNat % 2^128:=by
 simp [pkOf,BitVec.extractLsb']
def pkExtract : UniformExtract Answer Key (2^128) (2^128) where
 startOf:=pkOf
 v0:=0#256
 eAll:=fun i=>BitVec.ofNat 256 i.val
 injAll:=fun i j h=>by
   apply Fin.ext
   have ht:=congrArg BitVec.toNat h
   rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,
       Nat.mod_eq_of_lt (by have:=i.isLt; omega),
       Nat.mod_eq_of_lt (by have:=j.isLt; omega)] at ht
   exact ht
 surjAll:=fun a=>by
   refine ⟨⟨a.toNat,by have:=a.isLt; omega⟩,?_⟩
   apply BitVec.eq_of_toNat_eq
   rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt a.isLt]
 fiber:=pkLow
 fiber_inj:=fun r i j h=>by
   apply Fin.ext
   have ht:=congrArg BitVec.toNat h
   rw [pkLow_toNat,pkLow_toNat] at ht
   omega
 fiber_iff:=fun r a=>by
   have ha : a.toNat < 2^256:=a.isLt
   have hr : r.toNat < 2^128:=r.isLt
   constructor
   · intro hs
     refine ⟨⟨a.toNat / 2^128,by omega⟩,?_⟩
     apply BitVec.eq_of_toNat_eq
     rw [pkLow_toNat]
     dsimp only
     have hmod : a.toNat % 2^128=r.toNat:=by
       rw [← pkOf_toNat,hs]
     omega
   · rintro ⟨i,rfl⟩
     apply BitVec.eq_of_toNat_eq
     rw [pkOf_toNat,pkLow_toNat]
     omega
end A156.Hazard
end
end
section
namespace A156.Detach
open A156.Flow A156.Sampling A156.Paid A156.Window A156.Trace
variable {A B : Type} {ok alt : Query→ Prop}
def Reads (ok : Query→ Prop) (p : Job A) : Prop :=
 ∀ h x,x ∈ (play h p).1.map Prod.fst→ ok x
theorem read_done (v : A) : Reads ok (.done v):=by simp [Reads,play]
theorem read_ask (x : Query) (f : Answer→ Job A) (hx : ok x)
   (next : ∀ z,Reads ok (f z)) : Reads ok (.ask x f):=by
 intro h y mem
 simp only [play,List.map_cons,List.mem_cons] at mem
 rcases mem with rfl | pk
 · exact hx
 exact next _ _ _ pk
theorem read_link {p : Job A} {f : A→ Job B} (hp : Reads ok p)
    (hf : ∀ a,Reads ok (f a)) : Reads ok (link p f):=by
  intro h x mem
  simp only [play_link,List.map_append,List.mem_append] at mem
  exact mem.elim (hp h x) (hf _ h x)
theorem weaker {p : Job A} (hp : Reads ok p) (inc : ∀ x,ok x→ alt x) :
    Reads alt p:=fun h x mem=>inc x (hp h x mem)
def Same (g h : World) := ∀ x,Away x→ g x=h x
def Separate {B : Type} (tag : World→ B) : Prop :=
  ∀ g h,(∀ x,(∀ r m,x ≠ hashMsg r m)→ g x=h x)→ tag g=tag h
theorem exact_trace {p : Job A} (allowed : Reads Away p)
    {g h : World} (off : Same g h) : play g p=play h p :=
  (play_eq_iff p h g).mpr (fun x mem=>off x (allowed h x mem))
theorem drop_result {p : Job A} (allowed : Reads Away p)
    {g h : World} (off : Same g h) : (play g p).2=(play h p).2 :=
  congrArg Prod.snd (exact_trace allowed off)
end A156.Detach
end

