-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Security.FrozenHT
import ShrincsGolfCandidate.CamusA156.Scheme.Security.UsableFlow
import ShrincsGolfCandidate.CamusA156.Scheme.Security.TraceUniform
import ShrincsGolfCandidate.CamusA156.Scheme.Security.PolySigner
import ShrincsGolfCandidate.CamusA156.Scheme.Security.EarlyFalling
import ShrincsGolfCandidate.CamusA156.Scheme.Security.FtsFrozen
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
set_option exponentiation.threshold 2048
section
noncomputable section
namespace A156.Offer
open A156.Flow A156.Frequency A156.Sampling A156.Window A156.Trace A156.Numbers
open scoped Classical
structure Stream where
 node : World→ Node
 key : Nat→ World→ Query
 issued : Nat→ World→ Prop:=fun _ _=>True
def raw (s : Stream) (l : Layer) : Test World :=
 fun i g=>judge l (s.node g) (g (s.key i g))
def verdict (s : Stream) (l : Layer) : Test World :=
 fun i g=>if s.issued i g then raw s l i g else .take
def exposed (F : World→ Prop) (s : Stream) (i : Nat) :=
 fun g=>F g∧s.issued i g
def tag (s : Stream) (i : Nat) (g : World):=(s.key i g,s.node g)
def Local (xs : List World) (F : World→ Prop) (s : Stream) (i : Nat) :=
 ∀ g,F g→ Balanced xs (s.key i g) ∧ ∀ a b,
  let h:=swap (s.key i g) a b g
  F h∧tag s i h=tag s i g
def Fair (xs : List World) (E : World→ Prop) (l : Layer) (s : Stream) (N : Nat) :=
 ∀ i < N,∀ j F,Path (verdict s l) E i (j+1) F→ Local xs (exposed F s i) s i
theorem sum_fibers {A B : Type} (xs : List A) (f : A→ B) (p q : A→ Prop) (m u : Nat)
    (each : ∀ b,m * mass xs (fun g=>p g∧f g=b) =
      u * mass xs (fun g=>q g∧f g=b)) :
    m * mass xs p=u * mass xs q:=by
  obtain ⟨bs,nd,all⟩:=Counts.names (xs.map f)
  have cover (g : A) (hg : g ∈ xs) : f g ∈ bs:=all _ (List.mem_map.mpr ⟨g,hg,rfl⟩)
  have split (r : A→ Prop) : mass xs r =
      Sums.sum bs (fun b=>mass xs (fun g=>r g∧f g=b)):=by
    rw [← Sums.ind xs r,Sums.total_by xs f _ bs nd cover]
    apply congrArg List.sum
    apply List.map_congr_left
    intro b _
    rw [← Sums.ind]
    apply congrArg List.sum
    apply List.map_congr_left
    intro g _
    by_cases e : f g=b <;> simp [e]
  rw [split p,split q,Sums.times,Sums.times]
  apply congrArg List.sum
  apply List.map_congr_left
  exact fun b _=>each b
variable {xs : List World} {E F : World→ Prop} {l : Layer} {s : Stream} {i : Nat}
theorem fixed (ok : Local xs F s i) (z : Query × Node) :
   ∃ k,Usable.EqualCells xs (fun g=>F g∧tag s i g=z) (fun g=>g z.1) k:=by
 let cell:=fun g=>F g∧tag s i g=z
 by_cases nz : ∃ g,cell g
 · obtain ⟨g,hg,e⟩:=nz
   have bal : Balanced xs z.1:=by rw [← e]; exact (ok g hg).1
   have flip (h : World) (a b : Answer) (hc : cell h) : cell (swap z.1 a b h):=by
     have w:=(ok h hc.1).2 a b
     rw [← hc.2]
     exact ⟨w.1,w.2.trans hc.2⟩
   have stable : Weights.Stable z.1 cell:=by
     intro h a b
     refine ⟨fun f => ?_,flip h a b⟩
     have two:=flip _ a b f
     rwa [swap_involution] at two
   exact ⟨_,fun a=>Weights.split_cell bal stable a 0⟩
 · refine ⟨0,fun a => ?_⟩
   change mass xs (fun g=>cell g∧g z.1=a)=0
   have none (g : World) : ¬ cell g:=fun h=>nz ⟨g,h⟩
   simp [mass,none]
theorem adaptive (ok : Local xs F s i) (l : Layer) (d : Decision) :
   M * mass xs (branch F (raw s l) i d)=Usable.weight144 l d * mass xs F:=by
 apply sum_fibers xs (tag s i)
 intro z
 obtain ⟨_,flat⟩:=fixed ok z
 rw [← Usable.condition flat l z.2 d]
 apply congrArg (Nat.mul _)
 apply mass_congr
 intro g
 by_cases e : tag s i g=z
 · subst z
   simp [tag,raw,branch]
 · simp [e]
theorem charged (ok : Local xs (exposed F s i) s i) (l : Layer)
  (d : Decision) (hn : d ≠ .take) :
  M * mass xs (branch F (verdict s l) i d) ≤ Usable.weight144 l d * mass xs F:=by
 have eq : mass xs (branch F (verdict s l) i d) =
   mass xs (branch (exposed F s i) (raw s l) i d):=by
  apply mass_congr
  intro g
  by_cases h : s.issued i g <;> simp [branch,verdict,exposed,h,Ne.symm hn]
 rw [eq,adaptive ok]
 exact Nat.mul_le_mul_left _ (Counts.mono (fun _ h=>h.1))
theorem law {N : Nat} (fair : Fair xs E l s N) : Law xs E l (verdict s l) N:=by
  intro i hi j F path
  have localStep:=fair i hi j F path
  obtain ⟨_,_,_,_,miss,refuse,_⟩:=values l
  constructor
  · rw [← miss]; exact charged localStep l .miss (by decide)
  · rw [← refuse]; exact charged localStep l .refuse (by decide)
end A156.Offer
end
end
section
noncomputable section
namespace A156.Offer
open A156.Flow A156.Frequency A156.Sampling A156.Window A156.Trace A156.Numbers
open scoped Classical
def refusals (d : Test World) (g : World) : Nat→ Nat
 | 0=>0
 | i+1=>refusals d g i + if d i g = .refuse then 1 else 0
def active (d : Test World) (i : Nat) (g : World) :=
 (∀ k < i,d k g ≠ .take)∧refusals d g i < 14
theorem budget {d : Test World} {E F : World→ Prop} {i j : Nat} (q : Path d E i j F)
    {g : World} (arrive : F g) : (∀ k < i,d k g ≠ .take)∧refusals d g i+j=14:=by
  induction q with
  | start=>exact ⟨fun k hk=>by omega,rfl⟩
  | @miss i j F _ ih =>
    obtain ⟨pre,c⟩:=ih arrive.1
    constructor
    · intro k hk
      by_cases e : k=i
      · rw [e,arrive.2]; decide
      · exact pre k (by omega)
    · simp [refusals,arrive.2,c]
  | @refuse i j F _ ih =>
    obtain ⟨pre,c⟩:=ih arrive.1
    constructor
    · intro k hk
      by_cases e : k=i
      · rw [e,arrive.2]; decide
      · exact pre k (by omega)
    · rw [refusals,if_pos arrive.2]; omega
def Reads (g : World) (q : Query) (B : World→ Prop) :=
 ∃ keys : List Query,q ∉ keys ∧ ∀ h : World,(∀ k ∈ keys,h k=g k)→ B h
theorem reads_swap {g : World} {q : Query} {B : World→ Prop} (read : Reads g q B)
    (a b : Answer) : B (swap q a b g):=by
  obtain ⟨keys,free,forces⟩:=read
  exact forces _ (fun k hk=>Weights.off g a b (fun eq=>free (eq ▸ hk)))
def Scoped (xs : List World) (l : Layer) (s : Stream) (N : Nat) :=
 ∀ i < N,∀ g,active (verdict s l) i g→ s.issued i g→
  Balanced xs (s.key i g) ∧
  Reads g (s.key i g) (fun h=>s.node h=s.node g ∧ ∀ k ≤ i,
   s.key k h=s.key k g∧(s.issued k h ↔ s.issued k g)) ∧
  ∀ k < i,s.key k g ≠ s.key i g
def Separate (E : World→ Prop) (l : Layer) (s : Stream) (N : Nat) :=
 ∀ i < N,∀ g,active (verdict s l) i g→ s.issued i g→ E g→ ∀ a b,E (swap (s.key i g) a b g)
theorem fair_of_scopes {xs : List World} {E : World→ Prop} {l : Layer} {s : Stream} {N : Nat}
    (scope : Scoped xs l s N) (prior : Separate E l s N) : Fair xs E l s N:=by
  intro i hi j F q g event
  obtain ⟨arrive,given⟩:=event
  obtain ⟨nt,left⟩:=budget q arrive
  have live : active (verdict s l) i g:=⟨nt,by omega⟩
  obtain ⟨bal,read,diff⟩:=scope i hi g live given
  refine ⟨bal,fun a b => ?_⟩
  obtain ⟨node,keys⟩:=reads_swap read a b
  obtain ⟨addr,here⟩:=keys i (Nat.le_refl _)
  refine ⟨⟨earlier q arrive (fun e=>prior i hi g live given e a b) ?_,here.mpr given⟩,
    Prod.ext addr node⟩
  intro k hk
  obtain ⟨key,seen⟩:=keys k (by omega)
  unfold verdict raw
  simp only [seen,node,key,Weights.off g a b (diff k hk)]
end A156.Offer
end
end
section
noncomputable section
namespace A156.Offer
open A156.Flow A156.Frequency A156.Sampling A156.Window A156.Trace A156.Numbers
open scoped Classical
abbrev Next (B : Type):=B→ Job (Option (B × Pair))
def Supply {B : Type} (next : Next B) (p : Position) (l : Layer)
    (s : Stream) (g : World) : Nat→ Nat→ Nat→ B→ Prop
  | 0,_,_,_=>True
  | _+1,_,0,_=>True
  | n+1,i,j+1,x =>
    s.issued i g ∧ ∃ y q,(play g (next x)).2=some (y,q)∧wotsKey p l q=s.key i g ∧
      (verdict s l i g = .miss→ Supply next p l s g n (i+1) (j+1) y) ∧
      (verdict s l i g = .refuse→ Supply next p l s g n (i+1) j y)
theorem search_loss {B : Type} {next : Next B} {p : Position} {l : Layer}
    {s : Stream} {g : World} {n i fuel j : Nat} {x : B}
    (supply : Supply next p l s g n i (j+1) x) (enough : n ≤ fuel)
    (fail : (play g (search next p l (s.node g) fuel j x)).2=none) :
    loss (verdict s l) n i (j+1) g:=by
  induction n generalizing i fuel j x with
  | zero=>trivial
  | succ n ih =>
    cases fuel with
    | zero=>omega
    | succ fuel =>
      rw [Supply] at supply
      obtain ⟨given,y,q,pick,key,miss,refuse⟩:=supply
      rw [search,Paid.play_link] at fail
      have eq : judge l (s.node g) (g (wotsKey p l q))=verdict s l i g:=by
        rw [key,verdict,if_pos given]; rfl
      simp only [pick,play,eq] at fail
      rw [loss]
      cases e : verdict s l i g with
      | take=>simp [e,play] at fail
      | miss =>
        simp [e,Flow.transition] at fail
        exact .inl ⟨rfl,ih (miss e) (by omega) fail⟩
      | refuse =>
        refine .inr ⟨rfl,?_⟩
        cases j with
        | zero=>cases n <;> trivial
        | succ j =>
          simp [e,Flow.transition] at fail
          exact ih (refuse e) (by omega) fail
def Witness (l : Layer) (s : Stream) (g : World) :=
 ∃ (B : Type) (next : Next B) (p : Position) (x : B),
  Supply next p l s g (floor l) 0 14 x ∧
  (play g (search next p l (s.node g) (limit l) 13 x)).2=none
structure Matcher (B : Type) where
 next : World→ Next B
 pos : World→ Position
 init : World→ B
def available {B : Type} (m : Matcher B) (l : Layer) (s : Stream) (g : World) :=
  Supply (m.next g) (m.pos g) l s g (floor l) 0 14 (m.init g)
def stopped {B : Type} (m : Matcher B) (l : Layer) (s : Stream) (g : World) :=
  (play g (search (m.next g) (m.pos g) l (s.node g) (limit l) 13 (m.init g))).2=none
end A156.Offer
end
end
section
noncomputable section
namespace A156.Offer
open A156.Flow A156.Frequency A156.Sampling A156.Window A156.Trace A156.Numbers
open scoped Classical
open A156.Leaves A156.Retire A156.Pools
def others (view : World→ Sheet) (D : List Leaf) :=
 fun g => ∀ w ∈ D,failed (view g) w
def Apart (a : Atlas) (view : World→ Sheet) (l : Layer) (w : Leaf) (s : Stream) :=
 ∀ u ∈ pool a l,u ≠ w→ ∀ i < floor l,∀ g,active (verdict s l) i g→ s.issued i g→
  failed (view g) u→ Reads g (s.key i g) (fun h=>failed (view h) u)
variable {a : Atlas} {view : World→ Sheet} {xs : List World}
  {w : Leaf} {l : Layer} {s : Stream} {D : List Leaf}
theorem separate_of_reads (dis : Apart a view l w s) (fresh : w ∉ D)
  (sub : D ⊆ pool a l) : Separate (others view D) l s (floor l):=by
 intro i hi g live given failedD a1 a2 u hu
 have ne : u ≠ w:=fun eq=>fresh (eq ▸ hu)
 exact reads_swap (dis u (sub hu) ne i hi g live given (failedD u hu)) a1 a2
def Priced (a : Atlas) (xs : List World) (view : World→ Sheet) :=
 ∀ l,∀ w ∈ pool a l,∃ s,Scoped xs l s (floor l)∧Apart a view l w s ∧
  ∀ g,failed (view g) w→ loss (verdict s l) (floor l) 0 14 g
def Conditional (a : Atlas) (xs : List World) (view : World→ Sheet) :=
 ∀ l,∀ w ∈ pool a l,∀ D : List Leaf,D.Nodup→ D ⊆ pool a l→ w ∉ D→
  D.length < depth l→
  den l * mass xs (others view (w::D)) ≤ num l * mass xs (others view D)
theorem one_leaf (ok : Priced a xs view) : Conditional a xs view:=by
 intro l w hw D _ sub free _
 obtain ⟨s,scope,apart,cover⟩:=ok l w hw
 have fair:=fair_of_scopes scope (separate_of_reads apart free sub)
 have eq : mass xs (others view (w::D)) =
   mass xs (fun g=>others view D g∧failed (view g) w):=by
  apply mass_congr
  intro g
  simp [others,and_comm]
 rw [eq]
 exact single (law fair) _ (fun g _ h=>cover g h)
theorem joint (cond : Conditional a xs view) (l : Layer) (D : List Leaf)
  (nd : D.Nodup) (sub : D ⊆ pool a l) (size : D.length ≤ depth l) :
  den l ^ D.length * mass xs (others view D) ≤ num l ^ D.length * xs.length:=by
 induction D with
 | nil =>
  simp only [List.length_nil,Nat.pow_zero,Nat.one_mul]
  exact List.countP_le_length
 | cons w D ih =>
  obtain ⟨free,nd⟩:=List.nodup_cons.mp nd
  have tail : D ⊆ pool a l:=fun _ hx=>sub (List.mem_cons_of_mem _ hx)
  rw [List.length_cons] at size ⊢
  have one:=cond l w (sub List.mem_cons_self) D nd tail free size
  rw [Nat.pow_succ,Nat.pow_succ]
  calc
   _=den l^D.length*(den l*mass xs (others view (w::D))):=by ac_rfl
   _ ≤ den l^D.length*(num l*mass xs (others view D)):=Nat.mul_le_mul_left _ one
   _=num l*(den l^D.length*mass xs (others view D)):=by ac_rfl
   _ ≤ num l*(num l^D.length*xs.length):=Nat.mul_le_mul_left _ (ih nd tail (by omega))
   _=_:=by ac_rfl
theorem same_layer (ok : Priced a xs view) : Pools.sameLayer a xs view:=by
 intro l k hi D nd sub len
 subst k
 exact joint (one_leaf ok) l D nd sub hi
end A156.Offer
end
end
section
noncomputable section
namespace A156.TailRates
open A156.Leaves A156.Retire A156.Pools A156.Numbers A156.Frequency
open A156.Factorial (fall moment)
open scoped Classical
private theorem reprice {s b c d k y z : Nat} (pos : 0 < d)
    (hf : d^k*y ≤ c^k*z) (hc : s*c ≤ d*b) : s^k*y ≤ b^k*z:=by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos pos (n:=k))
  rw [Nat.mul_left_comm]
  apply Nat.le_trans (Nat.mul_le_mul_left (s^k) hf)
  rw [← Nat.mul_assoc,← Nat.mul_assoc,← Nat.mul_pow,← Nat.mul_pow]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc k)
private theorem lower (n k u : Nat) (ok : u + k ≤ n + 1) : u^k ≤ fall n k:=by
 induction k with
 | zero=>simp [fall]
 | succ k ih =>
  rw [fall,Nat.pow_succ,Nat.mul_comm]
  exact Nat.mul_le_mul (by omega) (ih (by omega))
variable {A : Type}
private theorem mark (xs : List A) (f : A→ Nat) (t k u : Nat) (ht : u + k ≤ t + 1) :
   u^k * mass xs (fun x ↦ t ≤ f x) ≤ Sums.sum xs (fun x ↦ fall (f x) k):=by
 rw [← Sums.ind,Sums.times]
 apply Sums.le
 intro x _
 split
 · rw [Nat.mul_one]
   exact lower _ _ _ (by omega)
 · rw [Nat.mul_zero]
   exact Nat.zero_le _
variable (a : Atlas) (xs : List A) (view : A→ Sheet) (law : sameLayer a xs view)
include law
theorem scaled (l : Fin 4) (k : Nat) (hk : k ≤ depth l) :
  scale l ^ k * Sums.sum xs (fun g ↦ fall (Tiers.count a (view g) [] l) k) ≤
   drive l ^ k * xs.length:=by
 simp only [equal_count,Sums.sum]
 have h:=moment xs (pool a l) (fun g ↦ failed (view g)) k (num l) (den l)
  (nd a l) (law l k hk)
 exact reprice (leaf l).1 h
  (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (pop a l))) (cost l))
theorem tail (l : Fin 4) (k t u m : Nat) (hk : k ≤ depth l)
  (ht : u + k ≤ t + 1) (hm : m * drive l ^ k ≤ scale l ^ k * u^k) :
  m * mass xs (fun g ↦ t ≤ Tiers.count a (view g) [] l) ≤ xs.length:=by
 have hd : ∀ i : Fin 4,0 < drive i:=by decide +kernel
 apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (hd l) (n:=k))
 rw [← Nat.mul_assoc,Nat.mul_comm _ m]
 apply Nat.le_trans (Nat.mul_le_mul_right _ hm)
 rw [Nat.mul_assoc]
 exact Nat.le_trans (Nat.mul_le_mul_left _ (mark xs _ t k u ht)) (scaled a xs view law l k hk)
def cut (l : Fin 4) : Nat := match l with
  | 0=>600000 | 1=>180 | 2=>16 | _=>6
def saving (l : Fin 4) : Nat := match l with
  | 0=>185 | 1=>169 | 2=>160 | _=>150
theorem layer (l : Fin 4) :
  2^saving l * mass xs (fun g ↦ cut l ≤ Tiers.count a (view g) [] l) ≤ xs.length:=by
 have ok : ∀ i : Fin 4,(cut i + 1 - depth i) + depth i ≤ cut i + 1:=by decide +kernel
 have hi : ∀ i : Fin 4,2^saving i * drive i ^ depth i ≤
   scale i ^ depth i * (cut i + 1 - depth i) ^ depth i:=by decide +kernel
 exact tail a xs view law l _ _ _ _ (Nat.le_refl _) (ok l) (hi l)
theorem rare :
   2^148 * mass xs (fun g ↦ ¬Tiers.light a (view g) []) ≤ xs.length:=by
 have bits : ∀ i : Fin 4,150 ≤ saving i:=by decide +kernel
 let p:=fun l g ↦ cut l ≤ Tiers.count a (view g) [] l
 have each (l : Fin 4) : 2^150 * mass xs (p l) ≤ xs.length :=
   Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (bits l)))
     (layer a xs view law l)
 have h:=Counts.any_le p (List.finRange 4) _ _ each
 rw [List.length_finRange,show 2^150=4 * 2^148 by decide +kernel,Nat.mul_assoc] at h
 apply Nat.le_trans _ (Nat.le_of_mul_le_mul_left h (by decide))
 apply Nat.mul_le_mul_left
 apply Counts.mono
 intro g bad
 apply Classical.byContradiction
 intro no
 have below (l : Fin 4) : Tiers.count a (view g) [] l < cut l :=
   Nat.lt_of_not_ge (fun over ↦ no ⟨l,List.mem_finRange _,over⟩)
 exact bad ⟨below 0,below 1,below 2,below 3⟩
omit law in
private theorem geometric (f : A→ Nat) (b d : Nat)
   (each : ∀ k < d,b^k * mass xs (fun x ↦ k ≤ f x) ≤ xs.length) :
   Sums.sum xs (fun x ↦ if f x < d then b^(f x) else 0) ≤ d * xs.length:=by
 induction d with
 | zero=>simp [Sums.zero]
 | succ d ih =>
   have prev:=ih (fun k h ↦ each k (Nat.lt_succ_of_lt h))
   have now:=each d (Nat.lt_succ_self _)
   rw [Nat.succ_mul]
   apply Nat.le_trans _ (Nat.add_le_add prev now)
   rw [← Sums.ind,Sums.times,← Sums.add]
   apply Sums.le
   intro x _
   by_cases lt : f x < d
   · rw [if_pos (Nat.lt_succ_of_lt lt),if_pos lt]
     exact Nat.le_add_right ..
   by_cases eq : f x=d
   · simp [eq]
   rw [if_neg (by omega : ¬f x < d.succ)]
   exact Nat.zero_le _
theorem high (l : Fin 4) (hd : drive l=1) :
  Sums.sum xs (fun g ↦ if Tiers.count a (view g) [] l < depth l then
   scale l ^ Tiers.count a (view g) [] l else 0) ≤ depth l * xs.length:=by
 apply geometric
 intro k hk
 exact tail a xs view law l k k 1 _ (Nat.le_of_lt hk) (by omega) (by simp [hd])
theorem mean :
   Sums.sum xs (fun g ↦ if Tiers.light a (view g) [] then Potential.weight a (view g) [] else 0)
     ≤ 22 * xs.length:=by
 rw [show 22=depth 2 + depth 3 by decide +kernel,Nat.add_mul]
 apply Nat.le_trans _ (Nat.add_le_add (high a xs view law 2 rfl) (high a xs view law 3 rfl))
 rw [← Sums.add]
 apply Sums.le
 intro g _
 by_cases h : Tiers.light a (view g) []
 · rw [if_pos h,if_pos (show Tiers.count a (view g) [] 2 < depth 2 from h.2.2.1),
     if_pos (show Tiers.count a (view g) [] 3 < depth 3 from h.2.2.2)]
   have split:=Potential.split a (view g) []
   rw [Nat.pow_mul,Nat.pow_mul] at split
   exact split
 rw [if_neg h]
 exact Nat.zero_le _
end A156.TailRates
end
end
section
noncomputable section
namespace A156.MaskFloor
open A156.Sampling A156.Weights A156.Leaves A156.Flow A156.Retire A156.Tiers
open scoped Classical
def strongCut : Fin 4→ Nat
 | 0=>614408
 | 1=>83
 | 2=>3
 | 3=>1
def weakCut : Fin 4→ Nat
 | 0=>614408
 | 1=>146
 | 2=>13
 | 3=>6
def fullWeight : Nat:=2826625351680
def strongFloor : Nat:=2826571050756
def weakFloor : Nat:=2787157849860
def goodStrong (a : Atlas) (b : Sheet) : Prop :=
 ∀ l : Fin 4,Tiers.count a b [] l < strongCut l
def goodWeak (a : Atlas) (b : Sheet) : Prop :=
 ∀ l : Fin 4,Tiers.count a b [] l < weakCut l
def badStrong (a : Atlas) (b : Sheet) : Prop :=
 ∃ l : Fin 4,strongCut l ≤ Tiers.count a b [] l
def badWeak (a : Atlas) (b : Sheet) : Prop :=
 ∃ l : Fin 4,weakCut l ≤ Tiers.count a b [] l
theorem not_badStrong_iff (a : Atlas) (b : Sheet) :
   ¬ badStrong a b ↔ goodStrong a b:=by
 constructor
 · intro h l
   exact Nat.lt_of_not_ge (fun hge=>h ⟨l,hge⟩)
 · intro h ⟨l,hge⟩
   exact Nat.not_lt_of_ge hge (h l)
theorem not_badWeak_iff (a : Atlas) (b : Sheet) :
   ¬ badWeak a b ↔ goodWeak a b:=by
 constructor
 · intro h l
   exact Nat.lt_of_not_ge (fun hge=>h ⟨l,hge⟩)
 · intro h ⟨l,hge⟩
   exact Nat.not_lt_of_ge hge (h l)
theorem strong_line_floor (a : Atlas) (b : Sheet) (h : goodStrong a b) :
  strongFloor ≤ totalWeight (line a b).good:=by
 have hcov:=retained_add_penalties a b
 have h0 : Tiers.count a b [] 0 < 614408:=h 0
 have h1 : Tiers.count a b [] 1 < 83:=h 1
 have h2 : Tiers.count a b [] 2 < 3:=h 2
 have h3 : Tiers.count a b [] 3 < 1:=h 3
 unfold strongFloor
 omega
theorem weak_line_floor (a : Atlas) (b : Sheet) (h : goodWeak a b) :
  weakFloor ≤ totalWeight (line a b).good:=by
 have hcov:=retained_add_penalties a b
 have h0 : Tiers.count a b [] 0 < 614408:=h 0
 have h1 : Tiers.count a b [] 1 < 146:=h 1
 have h2 : Tiers.count a b [] 2 < 13:=h 2
 have h3 : Tiers.count a b [] 3 < 6:=h 3
 unfold weakFloor
 omega
theorem strong_mask_bounds (a : Atlas) (b : Sheet) (E : List Position)
   (nd : E.Nodup) (cov : ∀ p,keep b.gates p→ p ∈ E) (h : goodStrong a b) :
   strongFloor ≤ totalWeight E∧totalWeight E ≤ fullWeight :=
 ⟨Nat.le_trans (strong_line_floor a b h) (totalWeight_good_le_of_cover a b E nd cov),
  Space.weight_all E nd⟩
theorem weak_mask_bounds (a : Atlas) (b : Sheet) (E : List Position)
   (nd : E.Nodup) (cov : ∀ p,keep b.gates p→ p ∈ E) (h : goodWeak a b) :
   weakFloor ≤ totalWeight E∧totalWeight E ≤ fullWeight :=
 ⟨Nat.le_trans (weak_line_floor a b h) (totalWeight_good_le_of_cover a b E nd cov),
  Space.weight_all E nd⟩
end A156.MaskFloor
end
end
section
noncomputable section
namespace A156.Within
open A156.Run A156.Leaves A156.Frequency A156.Window A156.Weights
open A156.Flow A156.Retire A156.Numbers
open A156.Paid (Message)
open scoped Classical
variable {B M : Type} (s : Signer M) (u : Verifier) (sk : Secret)
    (a : Atlas) (xs : List World) (tag : World→ B) (tab : B→ Sheet) (ok : B→ Prop)
def qualified (j : B):=ok j∧Tiers.light a (tab j) []
theorem member
   (sep : Separate tag) (uni : Uniform a xs tab ok)
   (law : Pools.sameLayer a xs (fun g ↦ tab (tag g))) (m : Message) :
   2296633098240^26 * mass xs (Ceiling.capped (menu a) tag (fun j ↦ line a (tab j))
     (fun j ↦ failed (tab j)) (qualified a tab ok) m) ≤
     (Potential.limit^26 * 22) * xs.length:=by
 let q:=qualified a tab ok
 let hit:=Ceiling.capped (menu a) tag (fun j ↦ line a (tab j)) (fun j ↦ failed (tab j)) q m
 let v := fun j ↦ Potential.limit^26 *
   (if Tiers.light a (tab j) [] then Potential.weight a (tab j) [] else 0)
 apply Nat.le_trans (m:=Sums.sum xs (fun g ↦ v (tag g)))
 · apply Sums.accumulate xs tag hit v
   intro j
   by_cases good : q j
   · have eq : mass xs (fun g ↦ tag g=j∧hit g) =
         mass xs (Charge.demand (menu a) (line a (tab j)) (failed (tab j))
           (E:=fun g ↦ tag g=j) (Ceiling.probes (line a (tab j)) m 0 (2^26)) 26 []):=by
       apply mass_congr
       intro g
       unfold Charge.demand hit Ceiling.capped
       apply and_congr_right
       intro e
       rw [e,and_iff_right good]
     have path:=Ceiling.plan (fresh a xs tag tab ok sep uni j good.1) m
     have bill:=Charge.fixed (menu a) _ (failed (tab j)) _ path
       (Tolls.retain a (tab j) good.2) conservative_slots 26 []
     rw [eq]
     apply Nat.le_trans bill
     apply Nat.mul_le_mul_right
     unfold v
     rw [if_pos good.2]
     exact Potential.cap a (tab j) [] 26 good.2
   · have eq : mass xs (fun g ↦ tag g=j∧hit g)=mass xs (fun _ ↦ False):=by
       apply mass_congr
       exact fun _ ↦ iff_false_intro (fun h ↦ good (h.1 ▸ h.2.1))
     rw [eq]
     simp [mass]
 · rw [Nat.mul_assoc,← Sums.times]
   exact Nat.mul_le_mul_left _ (TailRates.mean a xs _ law)
theorem rate : 2^(146+256) * (Potential.limit^26 * 22) ≤ 2296633098240^26:=by decide +kernel
theorem together
  (sep : Separate tag) (uni : Uniform a xs tab ok)
  (law : Pools.sameLayer a xs (fun g ↦ tab (tag g))) :
  2^146 * mass xs (rejected a tag tab (qualified a tab ok)) ≤ xs.length:=by
 apply Counts.each_message (p:=Ceiling.capped (menu a) tag (fun j ↦ line a (tab j))
  (fun j ↦ failed (tab j)) (qualified a tab ok))
 intro m
 apply Nat.le_of_mul_le_mul_left _ (by decide +kernel : 0 < 2296633098240^26)
 rw [Nat.mul_left_comm]
 apply Nat.le_trans (Nat.mul_le_mul_left _ (member a xs tag tab ok sep uni law m))
 rw [← Nat.mul_assoc]
 exact Nat.mul_le_mul_right _ rate
end A156.Within
end
end
section
noncomputable section
namespace A156.Physical
open A156.Flow A156.Trace A156.Window A156.Frequency A156.Sampling
open A156.Leaves A156.Retire
open scoped Classical
variable {M : Type} (s : Signer M) (sk : Secret)
attribute [local irreducible] table attempt sign
def noTop (g : World):=(play g (table s (seedOf sk))).2.2=none
def project (x : Detach.Background) : Sheet :=
 let b:=Detach.pick x
 ⟨b.target,if Detach.HasSheet x then b.gates else
    ⟨fun _=>true,fun _=>true,fun _=>true,fun _=>true⟩,b.salt0⟩
def view (g : World) : Sheet:=project (Detach.background s sk g)
def Valid : Prop :=
 ∀ g,(play g (table s (seedOf sk))).2.2 ≠ none→
  Detach.HasSheet (Detach.background s sk g)
theorem available (g : World) (h : Detach.HasSheet (Detach.background s sk g)) :
  Run.Available s sk (view s sk g) g:=by
 have av:=Detach.sheet_available g h
 unfold view project
 simp only [if_pos h]
 exact av
theorem top_iff (valid : Valid s sk) (g : World) :
   Detach.HasSheet (Detach.background s sk g) ↔ ¬ noTop s sk g:=by
 constructor
 · intro h
   obtain ⟨xs,t,eq,_⟩:=available s sk g h
   simp only [noTop,eq,reduceCtorEq,not_false_eq_true]
 · exact valid g
def hit (g : World) (w : Leaf) : Prop :=
 ∃ rows t,(play g (table s (seedOf sk))).2=(rows,some t) ∧
  ∃ (r : Salt) (d : Draw),lookup d.pos w.1=w ∧
   (play g (attempt s (seedOf sk) rows t r d)).2 = .inl w.1.val
theorem failed_hit (g : World) (w : Leaf) (bad : failed (view s sk g) w) : hit s sk g w:=by
 obtain ⟨p,lp,c⟩:=bad
 by_cases h : Detach.HasSheet (Detach.background s sk g)
 · obtain ⟨rows,t,e,_,_,ag⟩:=available s sk g h
   obtain ⟨d,rfl⟩:=Detach.draw_exists p
   refine ⟨rows,t,e,0,d,lp,?_⟩
   have eq:=(ag 0 d).trans c
   cases v : (play g (attempt s (seedOf sk) rows t 0 d)).2 with
   | inl i =>
     rw [v] at eq
     exact congrArg Sum.inl (Option.some.inj eq)
   | inr _=>rw [v] at eq; contradiction
 · simp [view,project,h,code] at c
theorem hit_failed (valid : Valid s sk) (g : World) (w : Leaf)
  (event : hit s sk g w) : failed (view s sk g) w:=by
 obtain ⟨rows,t,e,r,d,loc,stop⟩:=event
 have h:=valid g (by rw [e]; exact Option.some_ne_none _)
 obtain ⟨zs,t',eq,_,_,ag⟩:=available s sk g h
 obtain ⟨rfl,ht⟩:=Prod.mk.inj (e.symm.trans eq)
 obtain rfl:=Option.some.inj ht
 refine ⟨d.pos,loc,?_⟩
 rw [← ag r d,stop]
 rfl
theorem failed_iff (valid : Valid s sk) (g : World) (w : Leaf) :
  failed (view s sk g) w ↔ hit s sk g w :=
 ⟨failed_hit s sk g w,hit_failed s sk valid g w⟩
end A156.Physical
end
end
section
noncomputable section
namespace A156.Offer
open A156.Flow A156.Frequency A156.Sampling A156.Window A156.Trace A156.Numbers
open scoped Classical
open A156.Leaves
theorem location (p : Position) (l : Fin 4) : treeAt p l < 2^64∧leafAt p l < 2^36:=by
 have k : l=0∨l=1∨l=2∨l=3:=by omega
 rcases k with rfl|rfl|rfl|rfl <;> simp [treeAt,leafAt] <;> omega
theorem mask (z : Pair) : hi [z.1,z.2] < 2^16:=by
 have a:=z.1.isLt
 have b:=z.2.isLt
 simp only [hi]
 omega
def extract (q : Query) :=
 (Flow.value q / 2^8 % 16,Flow.value q / 2^64 % 2^64,Flow.value q / 2^12 % 2^36)
theorem header (p : Position) (l : Layer) (z : Pair) :
  extract (wotsKey p l z)=(l.val,treeAt p l,leafAt p l):=by
 obtain ⟨a,b⟩:=location p l
 have h:=mask z
 have s:=l.isLt
 simp only [extract,wotsKey,Flow.value,Flow.one,BitVec.toNat_ofNat,Prod.mk.injEq]
 omega
theorem same_key {p q : Position} {l k : Layer} {z y : Pair}
    (eq : wotsKey p l z=wotsKey q k y) : lookup p l=lookup q k:=by
  have e:=congrArg extract eq
  rw [header,header] at e
  obtain ⟨lk,rest⟩:=Prod.mk.inj e
  exact Prod.ext (Fin.ext lk) rest
def Belongs (w : Leaf) (x : Query) := ∃ p z,lookup p w.1=w∧x=wotsKey p w.1 z
def Allowed (p : Position) (q : Query):=Detach.Core q ∨ ∃ l z,q=wotsKey p l z
theorem not_core {w : Leaf} {q : Query} (h : Belongs w q) : ¬ Detach.Core q:=by
  obtain ⟨p,z,_,rfl⟩:=h
  rw [Detach.Core,Detach.wots_tag]
  decide
theorem outside {w : Leaf} {p : Position} {q : Query}
    (h : Belongs w q) (diff : lookup p w.1 ≠ w) : ¬Allowed p q:=by
  rintro (k|⟨l,y,eq⟩)
  · exact not_core h k
  obtain ⟨p',z,where',same⟩:=h
  have match' := (same_key (eq.symm.trans same)).trans where'
  have e : l=w.1:=congrArg Prod.fst match'
  subst l
  exact diff match'
end A156.Offer
end
end
section
noncomputable section
namespace A156.Offer
open A156.Flow A156.Frequency A156.Sampling A156.Window A156.Trace A156.Numbers
open scoped Classical
open A156.Paid A156.Leaves
open A156.Codec (CodecValue)
open A156.Detach (Core weaker read_link read_done read_ask)
variable {A B : Type} {s : Signer B} {sk : Secret}
attribute [local irreducible] table attempt search
structure CorePolicy (s : Signer B) (sk : Secret) : Prop where
 top : Detach.Matcher s (seedOf sk) Core
 pre : ∀ t d l,l ≠ 3→ ∀ x,Detach.Reads Core (s.prepare (seedOf sk) t d l x)
 step : ∀ t d l x nd,Detach.Reads Core (s.next (seedOf sk) t d l x nd)
theorem table_core (ok : CorePolicy s sk) : Detach.Reads Core (table s (seedOf sk)) :=
 (Detach.table_iff s _ (fun _ e=>e)).mpr ok.top
theorem search_scope (next : Next B) (p : Position) (l : Layer) (nd : Node)
   (n j : Nat) (x : B) (safe : ∀ y,Detach.Reads Core (next y)) :
   Detach.Reads (Allowed p) (search next p l nd n j x):=by
 induction n generalizing x j with
 | zero=>rw [search]; exact read_done _
 | succ n ih =>
   rw [search]
   apply read_link (weaker (safe x) (fun _ h=>Or.inl h))
   rintro (_ | ⟨y,q⟩)
   · exact read_done _
   apply read_ask (ok:=Allowed p) (wotsKey p l q) _ (Or.inr ⟨l,q,rfl⟩)
   intro z
   dsimp only
   split
   · exact read_done _
   split
   · exact read_done _
   exact ih _ _
def Reject (pos : Position) (task : Job (Nat ⊕ CodecValue)) :=
 ∀ h l,(play h task).2 = .inl l→ ∀ q ∈ (play h task).1.map Prod.fst,Allowed pos q
theorem join {pos : Position} {p : Job A} {f : A→ Job (Nat ⊕ CodecValue)}
    (safe : Detach.Reads (Allowed pos) p) (tail : ∀ a,Reject pos (f a)) :
    Reject pos (link p f):=by
  intro h l bad q mem
  rw [link_result] at bad
  rw [play_link,List.map_append,List.mem_append] at mem
  exact mem.elim (safe h q) (tail _ h l bad q)
theorem stage_scope (ok : CorePolicy s sk) (t : Top) (d : Draw) (l : Layer) (x : B)
   (f : B→ Job (Nat ⊕ CodecValue)) (tail : ∀ y,Reject d.pos (f y)) :
   Reject d.pos (stage s (seedOf sk) t d l x f):=by
 unfold stage
 refine join ?_ ?_
 · split
   · exact read_done _
   · exact weaker (ok.pre _ _ _ (by assumption) _) (fun _ h=>Or.inl h)
 intro pre
 apply join (search_scope _ _ _ _ _ _ _ (fun y=>ok.step t d l y pre.2))
 rintro (_ | ⟨u,q⟩) h j bad k mem
 · simp [play] at mem
 simp only [play,List.map_cons,List.mem_cons] at bad mem
 exact mem.elim (fun e => .inr ⟨l,q,e⟩) (tail _ h j bad k)
theorem rejection (ok : CorePolicy s sk) (rows : List Node) (t : Top) (r : Salt) (d : Draw) :
  Reject d.pos (attempt s (seedOf sk) rows t r d):=by
 unfold attempt
 refine stage_scope ok _ _ _ _ _ fun _ =>
  stage_scope ok _ _ _ _ _ fun _ =>
  stage_scope ok _ _ _ _ _ fun _ =>
  stage_scope ok _ _ _ _ _ ?_
 intro w h l fail
 rw [link_result,done_result] at fail
 contradiction
end A156.Offer
end
end
section
noncomputable section
namespace A156.Offer
open A156.Flow A156.Frequency A156.Sampling A156.Window A156.Trace A156.Numbers
open scoped Classical
open A156.Leaves A156.Retire A156.Pools
variable {B : Type} {s : Signer B} {sk : Secret}
attribute [local irreducible] table attempt search
def Own (w : Leaf) (l : Layer) (z : Stream) :=
 ∀ i < floor l,∀ g,active (verdict z l) i g→ z.issued i g→ Belongs w (z.key i g)
theorem previous {q : Query} {u w : Leaf} {g : World}
    (valid : Physical.Valid s sk) (core : CorePolicy s sk)
    (different : u ≠ w) (layer : u.1=w.1) (own : Belongs w q)
    (bad : failed (Physical.view s sk g) u) :
    Reads g q (fun h=>failed (Physical.view s sk h) u):=by
  obtain ⟨rows,t,tab,r,d,loc,fail⟩:=Physical.failed_hit s sk g u bad
  have diff : lookup d.pos w.1 ≠ w:=by rw [← layer,loc]; exact different
  let fst:=table s (seedOf sk)
  let snd:=attempt s (seedOf sk) rows t r d
  refine ⟨(play g fst).1.map Prod.fst ++ (play g snd).1.map Prod.fst,?_,?_⟩
  · intro mem
    rcases List.mem_append.mp mem with seen|seen
    · exact not_core own (table_core core g q seen)
    · exact outside own diff (rejection core rows t r d g u.1.val fail q seen)
  · intro h equal
    have tabEq : play h fst=play g fst :=
      (play_eq_iff fst g h).mpr (fun k hk=>equal k (List.mem_append.mpr (.inl hk)))
    have stopEq : play h snd=play g snd :=
      (play_eq_iff snd g h).mpr (fun k hk=>equal k (List.mem_append.mpr (.inr hk)))
    exact Physical.hit_failed s sk valid h u
      ⟨rows,t,(congrArg Prod.snd tabEq).trans tab,r,d,loc,(congrArg Prod.snd stopEq).trans fail⟩
theorem pool_layer {a : Atlas} {l : Layer} {u : Leaf} (mem : u ∈ pool a l) :
    u.1=l:=by
  obtain ⟨p,rfl⟩:=of_decide_eq_true (List.mem_filter.mp mem).2
  rfl
theorem disjoint {a : Atlas} {l : Layer} {w : Leaf} {z : Stream}
    (valid : Physical.Valid s sk) (core : CorePolicy s sk)
    (mem : w ∈ pool a l) (keys : Own w l z) :
    Apart a (Physical.view s sk) l w z:=by
  intro u hu diff i hi g live issued bad
  exact previous valid core diff ((pool_layer hu).trans (pool_layer mem).symm)
    (keys i hi g live issued) bad
def Covered (s : Signer B) (sk : Secret) (l : Layer) (w : Leaf) (z : Stream) (g : World) :=
 ∃ rows t r d x,(play g (table s (seedOf sk))).2=(rows,some t) ∧
  lookup d.pos l=w ∧
  (play g (attempt s (seedOf sk) rows t r d)).2 = .inl l.val ∧
  let next:=fun y=>s.next (seedOf sk) t d l y (z.node g)
  Supply next d.pos l z g (floor l) 0 14 x ∧
  (play g (search next d.pos l (z.node g) (limit l) 13 x)).2=none
def Opportunities (a : Atlas) (xs : List World) (s : Signer B) (sk : Secret) : Prop :=
 ∀ l,∀ w ∈ pool a l,∃ z,Scoped xs l z (floor l)∧Own w l z ∧
  ∀ g,Physical.hit s sk g w→ Covered s sk l w z g
theorem physical {a : Atlas} {xs : List World}
    (valid : Physical.Valid s sk) (core : CorePolicy s sk)
    (support : Opportunities a xs s sk) :
    Pools.sameLayer a xs (Physical.view s sk):=by
  apply same_layer
  intro l w mem
  obtain ⟨z,scope,keys,cover⟩:=support l w mem
  refine ⟨z,scope,disjoint valid core mem keys,?_⟩
  intro g bad
  obtain ⟨rows,t,r,d,x,_,_,_,supply,stop⟩:=cover g (Physical.failed_hit s sk g w bad)
  exact search_loss supply (range_ok l).2.1 stop
end A156.Offer
end
end
section
noncomputable section
namespace A156.Offer
open A156.Flow A156.Frequency A156.Sampling A156.Window A156.Trace A156.Numbers
open scoped Classical
open A156.Leaves
attribute [local irreducible] Frozen.choose Frozen.prepare Frozen.pull Frozen.finish Frozen.blank
theorem frozen_core (render : Frozen.Renderer) (sk : Secret) :
   CorePolicy (Frozen.signer render) sk :=
 ⟨Detach.matcher_of (k:=seedOf sk) (Frozen.signer render) (fun rs=>(Frozen.choose rs).safe),
  fun _ d l _ x=>(Frozen.prepare (seedOf sk) d.pos l x).safe,
  fun _ d l x _=>(Frozen.pull (seedOf sk) d.pos l x).safe⟩
theorem frozen {render : Frozen.Renderer} {sk : Secret} {a : Atlas} {xs : List World}
    (valid : Physical.Valid (Frozen.signer render) sk)
    (support : Opportunities a xs (Frozen.signer render) sk) :
    Pools.sameLayer a xs (Physical.view (Frozen.signer render) sk) :=
  physical valid (frozen_core render sk) support
def pairNat (q : Query):=(Flow.value q / 2^48 % 2^16,Flow.value q / 2^128)
theorem space (z : Pair) : payload [z.1,z.2] < 2^256:=by
 simp only [payload]
 omega
theorem pair_value (p : Position) (l : Layer) (z : Pair) :
  pairNat (wotsKey p l z)=(hi [z.1,z.2],payload [z.1,z.2]):=by
 obtain ⟨a,b⟩:=location p l
 have m:=mask z
 have n:=space z
 have e:=l.isLt
 simp only [pairNat,wotsKey,Flow.value,Flow.one,BitVec.toNat_ofNat,Prod.mk.injEq]
 omega
theorem pair_split (u v : Pair)
  (a : hi [u.1,u.2]=hi [v.1,v.2])
  (b : payload [u.1,u.2]=payload [v.1,v.2]) : u=v:=by
 have m:=u.1.isLt
 have n:=u.2.isLt
 have m' := v.1.isLt
 have n' := v.2.isLt
 simp only [hi,payload] at a b
 apply Prod.ext <;> apply BitVec.eq_of_toNat_eq <;> omega
theorem key_injective {p q : Position} {l k : Layer} {z y : Pair}
    (eq : wotsKey p l z=wotsKey q k y) : lookup p l=lookup q k∧z=y:=by
  have h:=congrArg pairNat eq
  rw [pair_value,pair_value] at h
  obtain ⟨x,r⟩:=Prod.mk.inj h
  exact ⟨same_key eq,pair_split z y x r⟩
theorem key_equivalence (p q : Position) (l k : Layer) (z y : Pair) :
  wotsKey p l z=wotsKey q k y ↔ lookup p l=lookup q k∧z=y:=by
 refine ⟨key_injective,?_⟩
 rintro ⟨addr,rfl⟩
 obtain ⟨a,h⟩:=Prod.mk.inj addr
 obtain ⟨t,f⟩:=Prod.mk.inj h
 subst k
 simp only [wotsKey,t,f]
end A156.Offer
end
end
section
noncomputable section
namespace A156.OfferCheck
open A156.Flow A156.Frequency A156.Sampling A156.Window A156.Trace A156.Numbers
open A156.Offer A156.Leaves A156.Pools A156.Retire
open scoped Classical
open A156.Frozen (Renderer)
variable (r : Renderer) (sk : Secret)
attribute [local irreducible] attempt table Frozen.launch Frozen.canonical Frozen.atPosition
 Frozen.accepts Frozen.advance Frozen.siblingAt
theorem valid : Physical.Valid (Frozen.signer r) sk :=
 Frozen.hasSheet r sk
theorem same_position {p q : Position} (h : lookup p 0=lookup q 0) : p=q:=by
  cases p
  cases q
  simp [lookup,treeAt,leafAt] at h
  simp
  omega
theorem same_lower {p q : Position} {l : Fin 4} (nz : l ≠ 0) (h : lookup p l=lookup q l) :
    treeAt p (Frozen.lower l)=treeAt q (Frozen.lower l):=by
  have e : l=1∨l=2∨l=3:=by omega
  rcases e with rfl|rfl|rfl <;> simp [lookup,treeAt,leafAt] at h <;>
    simp [show Frozen.lower 1 = 0 by rfl,show Frozen.lower 2 = 1 by rfl,
          show Frozen.lower 3=2 by rfl,treeAt] <;> omega
theorem same_gate {p q : Position} {l : Layer} (h : lookup p l=lookup q l)
    (g : World) (k : Key) (t : Top) :
    Frozen.atPosition g k t p l=Frozen.atPosition g k t q l:=by
  by_cases e : l=0
  · subst l
    rw [same_position h]
  rw [Frozen.indexed g k t p l e,Frozen.indexed g k t q l e,same_lower e h]
theorem first_failure (f : Fin 4→ Bool) (l : Fin 4)
  (e : (if f 0 then if f 1 then if f 2 then if f 3 then none else some 3
     else some 2 else some 1 else some 0)=some l.val) : f l=false:=by
 have casesL : l=0∨l=1∨l=2∨l=3:=by omega
 rcases casesL with rfl|rfl|rfl|rfl <;>
  cases a : f 0 <;> cases b : f 1 <;> cases c : f 2 <;> cases d : f 3 <;>
  simp_all <;> omega
theorem gate_failed {g : World} {k : Key} {t : Top} {p : Position} {l : Fin 4}
    (h : code (Frozen.gates g k t) p=some l.val) :
    Frozen.atPosition g k t p l=false:=by
  rw [Frozen.code_eq] at h
  exact first_failure (Frozen.atPosition g k t p) l h
def returned (g : World) :=
 (play g (table (Frozen.signer r) (seedOf sk))).2.2
theorem generic {B : Type} {s : Signer B} {g : World} {p : Position} {l : Layer}
    (ag : ∀ rs t,Agrees g (Frozen.gates g (seedOf sk) t) (attempt s (seedOf sk) rs t))
    (bad : failed (Physical.view s sk g) (lookup p l)) :
    ∃ t,(play g (table s (seedOf sk))).2.2=some t ∧
      Frozen.atPosition g (seedOf sk) t p l=false:=by
  obtain ⟨rows,t,found,salt,d,loc,stop⟩:=Physical.failed_hit s sk g _ bad
  change lookup d.pos l=lookup p l at loc
  refine ⟨t,congrArg Prod.snd found,?_⟩
  rw [← same_gate loc]
  apply gate_failed
  rw [← ag rows t salt d,stop]
  rfl
theorem projected {g : World} {p : Position} {l : Layer}
    (bad : failed (Physical.view (Frozen.signer r) sk g) (lookup p l)) :
    ∃ t,(play g (table (Frozen.signer r) (seedOf sk))).2.2=some t∧Frozen.atPosition g (seedOf sk) t p l=false :=
  generic sk (fun rows t=>Frozen.agrees r g (seedOf sk) t rows) bad
end A156.OfferCheck
end
end
section
noncomputable section
namespace A156.OfferCheck
open A156.Flow A156.Frequency A156.Sampling A156.Window A156.Trace A156.Numbers
open A156.Offer A156.Leaves A156.Pools A156.Retire
open scoped Classical
open A156.Frozen (Renderer Cursor Pick)
attribute [local irreducible] Frozen.launch Frozen.canonical Frozen.atPosition Frozen.accepts
 Frozen.advance Frozen.siblingAt Frozen.canon Frozen.forest Frozen.treeCursor Frozen.ownerCursor
 Frozen.sibling Frozen.signer table
def cursor (k : Key) (p : Position) (l : Layer) (g : World) : Nat→ Option Cursor
 | 0=>some (Frozen.canonical g k p l)
 | i+1=>(cursor k p l g i).bind fun c =>
  (Frozen.eval g (Frozen.advance c)).map Prod.fst
def candidatePair (k : Key) (p : Position) (l : Layer) (g : World) (i : Nat) :=
 (cursor k p l g i).bind fun c =>
  (Frozen.eval g (Frozen.advance c)).map (fun z=>Frozen.nodes z.2)
def address (k : Key) (p : Position) (l : Layer) (g : World) (i : Nat) :=
 wotsKey p l ((candidatePair k p l g i).getD (0,0))
def unique (k : Key) (p : Position) (l : Layer) (g : World) (i : Nat) :=
 (candidatePair k p l g i).isSome=true ∧
  ∀ j < i,address k p l g j ≠ address k p l g i
def target (k : Key) (p : Position) (l : Layer) (g : World) (t : Option Top) : Node :=
 match t with
 | none=>0
 | some top=>Frozen.siblingAt g k top l (treeAt p l) (leafAt p l)
def fromTop (top : World→ Option Top) (sk : Secret) (p : Position) (l : Layer) : Offer.Stream where
 node g:=target (seedOf sk) p l g (top g)
 key i g:=address (seedOf sk) p l g i
 issued i g:=unique (seedOf sk) p l g i
def scan (r : Renderer) (sk : Secret) :=
 fromTop (fun g=>(play g (table (Frozen.signer r) (seedOf sk))).2.2) sk
theorem owns (r : Renderer) (sk : Secret) (p : Position) (l : Layer) :
  Own (lookup p l) l (scan r sk p l) :=
 fun _ _ _ _ _=>⟨p,_,rfl,rfl⟩
def CoreEq (g h : World) := ∀ q,Detach.Core q→ h q=g q
variable {g h : World} (e : CoreEq g h)
include e
theorem eval_core {B : Type} (j : Frozen.CoreJob B) : Frozen.eval h j=Frozen.eval g j :=
  congrArg Prod.snd ((play_eq_iff j.run g h).mpr (fun q m=>e q (j.safe g q m)))
theorem canonical (k : Key) (p : Position) (l : Layer) :
  Frozen.canonical h k p l=Frozen.canonical g k p l:=by
 rw [Frozen.canonical,Frozen.canonical,eval_core e,eval_core e (Frozen.canon ..)]
theorem cursor_eq (k : Key) (p : Position) (l : Layer) (i : Nat) :
  cursor k p l h i=cursor k p l g i:=by
 induction i with
 | zero=>rw [cursor,cursor,canonical e]
 | succ i ih =>
  rw [cursor,cursor,ih]
  cases cursor k p l g i with
  | none=>rfl
  | some c=>simp only [Option.bind_some,eval_core e]
theorem pair_eq (k : Key) (p : Position) (l : Layer) (i : Nat) :
  candidatePair k p l h i=candidatePair k p l g i:=by
 rw [candidatePair,candidatePair,cursor_eq e]
 cases cursor k p l g i with
 | none=>rfl
 | some c=>simp only [Option.bind_some,eval_core e]
theorem addr_eq (k : Key) (p : Position) (l : Layer) (i : Nat) :
  address k p l h i=address k p l g i:=by
 rw [address,address,pair_eq e]
theorem target_eq (k : Key) (p : Position) (l : Layer) (t : Option Top) :
  target k p l h t=target k p l g t:=by
 cases t with
 | none=>rfl
 | some t =>
  rw [target,target,Frozen.siblingAt,Frozen.siblingAt,eval_core e]
theorem table_eq {B : Type} {s : Signer B} {sk : Secret} (ok : CorePolicy s sk) :
    play h (table s (seedOf sk))=play g (table s (seedOf sk)) :=
  (play_eq_iff _ g h).mpr (fun q m=>e q (table_core ok g q m))
theorem settings (r : Renderer) (sk : Secret) (p : Position) (l : Layer) :
   let s:=scan r sk p l
   s.node h=s.node g ∧ ∀ i,s.key i h=s.key i g∧(s.issued i h ↔ s.issued i g):=by
 dsimp only [scan,fromTop]
 constructor
 · rw [table_eq e (frozen_core r sk),target_eq e]
 · intro i
   refine ⟨addr_eq e _ _ _ _,?_⟩
   simp only [unique,pair_eq e,addr_eq e]
end A156.OfferCheck
end
end
section
noncomputable section
namespace A156.OfferCheck
open A156.Flow A156.Frequency A156.Sampling A156.Window A156.Trace A156.Numbers
open A156.Offer A156.Leaves A156.Pools A156.Retire
open scoped Classical
open A156.Frozen (Renderer Cursor)
attribute [local irreducible] Frozen.launch Frozen.canonical Frozen.atPosition Frozen.accepts
 Frozen.advance Frozen.siblingAt Frozen.canon Frozen.forest Frozen.treeCursor Frozen.ownerCursor
 Frozen.sibling Frozen.signer table judge
variable {r : Renderer} {sk : Secret} {p : Position} {l : Layer} {g : World}
def BalancedKeys (xs : List World) := ∀ p l pair,Balanced xs (wotsKey p l pair)
theorem fair_scan {xs : List World} {E : World→ Prop} {N : Nat}
    (bal : BalancedKeys xs)
    (prev : Offer.Separate E l (scan r sk p l) N) :
    Fair xs E l (scan r sk p l) N:=by
  intro i hi j F path g e
  obtain ⟨arrive,yes⟩:=e
  obtain ⟨nt,b⟩:=budget path arrive
  have live : active (verdict (scan r sk p l) l) i g:=⟨nt,by omega⟩
  have real : unique (seedOf sk) p l g i:=yes
  refine ⟨bal p l _,fun a b => ?_⟩
  have hidden : CoreEq g (swap ((scan r sk p l).key i g) a b g):=by
    intro y core
    apply Weights.off
    intro same
    rw [same] at core
    have own : Belongs (lookup p l) ((scan r sk p l).key i g):=⟨p,_,rfl,rfl⟩
    exact not_core own core
  obtain ⟨node,settings⟩:=settings hidden r sk p l
  obtain ⟨addr,here⟩:=settings i
  refine ⟨⟨earlier path arrive (fun e=>prev i hi g live yes e a b) ?_,here.mpr yes⟩,
    Prod.ext addr node⟩
  intro k hk
  obtain ⟨key,seen⟩:=settings k
  have ne : (scan r sk p l).key k g ≠ (scan r sk p l).key i g:=real.2 k hk
  unfold verdict Offer.raw
  simp only [seen,node,key,Weights.off g a b ne]
def exception (s : Offer.Stream) (l : Layer) (N : Nat) (g : World) :=
 ∃ i < N,active (verdict s l) i g ∧ ¬ s.issued i g
def Reports (d : Test World) (k : Key) (p : Position) (l : Layer)
  (g : World) (nd : Node) (N : Nat) :=
 ∀ i < N,active d i g→ ∀ c,cursor k p l g i=some c→
  ∃ y z,Frozen.eval g (Frozen.advance c)=some (y,z) ∧
   d i g=judge l nd (g (wotsKey p l (Frozen.nodes z)))
theorem reports (tops : World→ Option Top) {t : Top} {N : Nat}
    (top : tops g=some t)
    (clean : ¬ exception (fromTop tops sk p l) l N g) :
    Reports (verdict (fromTop tops sk p l) l) (seedOf sk) p l g
      (Frozen.siblingAt g (seedOf sk) t l (treeAt p l) (leafAt p l)) N:=by
  intro i hi live c ci
  have issued : (fromTop tops sk p l).issued i g :=
    Classical.byContradiction (fun bad=>clean ⟨i,hi,live,bad⟩)
  have real : unique (seedOf sk) p l g i:=issued
  cases e : Frozen.eval g (Frozen.advance c) with
  | none =>
    have nz:=real.1
    simp [candidatePair,ci,e] at nz
  | some v =>
    obtain ⟨y,z⟩:=v
    refine ⟨y,z,rfl,?_⟩
    rw [verdict,if_pos issued]
    simp only [Offer.raw,fromTop,address,candidatePair,ci,Option.bind_some,e,Option.map_some,Option.getD_some,
      top,target]
end A156.OfferCheck
end
end
section
noncomputable section
namespace A156.OfferCheck
open A156.Flow A156.Frequency A156.Sampling A156.Window A156.Trace A156.Numbers
open A156.Offer A156.Leaves A156.Pools A156.Retire
open scoped Classical
open A156.Frozen (Cursor Renderer)
attribute [local irreducible] Frozen.launch Frozen.canonical Frozen.atPosition Frozen.accepts
 Frozen.advance Frozen.siblingAt Frozen.canon Frozen.forest Frozen.treeCursor Frozen.ownerCursor
 Frozen.sibling Frozen.signer table judge
theorem mirror_reject {d : Test World} {k : Key} {p : Position} {l : Layer}
    {g : World} {nd : Node} {i j n fuel N : Nat} {F : World→ Prop} {c : Cursor}
    (report : Reports d k p l g nd N)
    (path : Path d (fun _=>True) i (j+1) F) (here : F g)
    (room : i+n ≤ N) (enough : n ≤ fuel) (cur : cursor k p l g i=some c)
    (fail : Frozen.accepts g l (treeAt p l) (leafAt p l) nd fuel j c=false) :
    loss d n i (j+1) g:=by
  induction n generalizing i j fuel F c with
  | zero=>trivial
  | succ n ih =>
    cases fuel with
    | zero=>omega
    | succ fuel =>
      obtain ⟨nt,b⟩:=budget path here
      obtain ⟨y,z,e,key⟩:=report i (by omega) ⟨nt,by omega⟩ c cur
      have nxt : cursor k p l g (i+1)=some y:=by simp [cursor,cur,e]
      rw [Frozen.accepts,e] at fail
      rw [Frozen.testAt_address] at key
      simp only [←key] at fail
      rw [loss]
      cases hd : d i g with
      | take=>simp [hd] at fail
      | miss =>
        simp [hd,Flow.transition] at fail
        exact .inl ⟨rfl,ih path.miss ⟨here,hd⟩ (by omega) (by omega) nxt fail⟩
      | refuse =>
        refine .inr ⟨rfl,?_⟩
        cases j with
        | zero=>cases n <;> trivial
        | succ j =>
          simp [hd,Flow.transition] at fail
          exact ih path.refuse ⟨here,hd⟩ (by omega) (by omega) nxt fail
theorem covered {r : Renderer} {sk : Secret} {p : Position} {l : Layer} {g : World} {N : Nat}
    (cap : N ≤ limit l)
    (bad : failed (Physical.view (Frozen.signer r) sk g) (lookup p l))
    (ok : ¬ exception (scan r sk p l) l N g) :
    loss (verdict (scan r sk p l) l) N 0 14 g:=by
  obtain ⟨t,top,e⟩:=projected r sk bad
  rw [Frozen.atPosition] at e
  have rep:=reports (fun v=>(play v (table (Frozen.signer r) (seedOf sk))).2.2)
    (sk:=sk) (p:=p) (l:=l) (g:=g) (N:=N) top ok
  exact mirror_reject rep (n:=N) (i:=0) (j:=13) Path.start trivial (by omega) cap rfl e
end A156.OfferCheck
end
end
section
noncomputable section
namespace A156.OfferCheck
open A156.Flow A156.Frequency A156.Sampling A156.Window A156.Trace A156.Numbers
open A156.Offer A156.Leaves A156.Pools A156.Retire
open scoped Classical
def horizon (full : Bool) (l : Layer):=if full then limit l else Offer.floor l
def spare (full : Bool) (l : Layer) : Nat :=
 if full then match l with | 0=>29 | 1=>25 | 2=>38 | _=>44
 else match l with | 0=>36 | 1=>26 | 2=>46 | _=>54
def scale (full : Bool) (l : Layer):=2^(spare full l - bits l)
theorem reserve : ∀ f : Bool,∀ l : Layer,
  horizon f l ≤ limit l∧horizon f l < 2^21 ∧
  scale f l * denom l ≤ 2^spare f l ∧
  (scale f l * denom l) * approx 1 (deficit l) 21 (horizon f l) + M ≤ scale f l*M:=by
 decide +kernel
theorem room (f : Bool) (l : Layer) :
  let n:=horizon f l
  (scale f l * denom l) * (deficit l)^n + M^n ≤ scale f l * M^n:=by
 obtain ⟨_,size,_,v⟩:=reserve f l
 let n:=horizon f l
 let K:=scale f l * denom l
 let P:=approx 1 (deficit l) 21 n
 apply Nat.le_of_mul_le_mul_left _ mpos
 calc
  _=K*(M*(deficit l)^n)+M*M^n:=by dsimp only [K,n]; rw [Nat.mul_add]; ac_rfl
  _ ≤ K*(P*M^n)+M*M^n:=Nat.add_le_add
   (Nat.mul_le_mul_left _ (sandwich _ _ _ size).2) (Nat.le_refl _)
  _=(K*P+M)*M^n:=by rw [Nat.add_mul]; ac_rfl
  _ ≤ scale f l*M*M^n:=Nat.mul_le_mul_right _ v
  _=_:=by ac_rfl
theorem budgeted {K T B A Y C R b u v m : Nat}
    (pt : 0 < T) (pc : 0 < C)
    (split : T*B=K) (slack : K*A+C ≤ T*C)
    (run : C*Y*u ≤ (A*Y+C*R)*m)
    (bad : b ≤ u+v) (rare : K*v ≤ m) :
    B*Y*b ≤ (Y+B*R)*m:=by
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos pt pc)
  calc
    _=K*C*Y*b:=by rw [← split]; ac_rfl
    _ ≤ K*C*Y*(u+v):=Nat.mul_le_mul_left _ bad
    _=K*(C*Y*u)+C*Y*(K*v):=by rw [Nat.mul_add]; ac_rfl
    _ ≤ K*((A*Y+C*R)*m)+C*Y*m:=Nat.add_le_add
      (Nat.mul_le_mul_left _ run) (Nat.mul_le_mul_left _ rare)
    _=((K*A+C)*Y+K*C*R)*m:=by simp only [Nat.mul_add,Nat.add_mul]; ac_rfl
    _ ≤ (T*C*Y+K*C*R)*m :=
      Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_right _ slack) (Nat.le_refl _))
    _=_:=by rw [← split]; simp only [Nat.mul_add,Nat.add_mul]; ac_rfl
theorem billed {f : Bool} {l : Layer} {m b u v : Nat}
    (run : val l (horizon f l) 14 m u)
    (bad : b ≤ u+v) (rare : 2^spare f l * v ≤ m) :
    den l * b ≤ num l * m :=
  budgeted (show 0 < scale f l from Nat.two_pow_pos _) (Nat.pow_pos mpos)
    rfl (room f l) run bad
    (Nat.le_trans (Nat.mul_le_mul_right v (reserve f l).2.2.1) rare)
end A156.OfferCheck
end
end
section
noncomputable section
namespace A156.OfferCheck
open A156.Flow A156.Frequency A156.Sampling A156.Window A156.Trace A156.Numbers
open A156.Offer A156.Leaves A156.Pools A156.Retire
open scoped Classical
open A156.Frozen (Renderer)
theorem charge {A : Type} (xs : List A) (E B C X : A→ Prop)
    (link : ∀ g,B g→ ¬ X g→ C g) :
    mass xs (fun g=>E g∧B g) ≤
      mass xs (fun g=>E g∧C g) + mass xs (fun g=>(E g∧B g)∧X g):=by
  rw [← Counts.split (xs:=xs) (fun g=>E g∧B g) X,Nat.add_comm]
  apply Nat.add_le_add_right
  exact Counts.mono (fun g h=>⟨h.1.1,link g h.1.2 h.2⟩)
variable {a : Atlas} {xs : List World} {r : Renderer} {sk : Secret}
  {p : Position} {l : Layer} {D : List Leaf}
abbrev sheet (r : Renderer) (sk : Secret):=Physical.view (Frozen.signer r) sk
def cost (xs : List World) (r : Renderer) (sk : Secret) (p : Position) (l : Layer)
  (D : List Leaf) (f : Bool) :=
 let E:=others (sheet r sk) D
 2^spare f l * mass xs (fun g=>(E g∧failed (sheet r sk g) (lookup p l)) ∧
  exception (scan r sk p l) l (horizon f l) g) ≤ mass xs E
def Residual (a : Atlas) (xs : List World) (r : Renderer) (sk : Secret) :=
 ∀ l p,∀ D : List Leaf,D.Nodup→ D ⊆ pool a l→ lookup p l ∉ D→ D.length < depth l→
  ∃ f : Bool,cost xs r sk p l D f
theorem guard (sub : D ⊆ pool a l) (absent : lookup p l ∉ D) (N : Nat) :
  Offer.Separate (others (sheet r sk) D) l (scan r sk p l) N:=by
 intro i hi g live given before a1 a2 u hu
 have diff : u ≠ lookup p l:=fun eq=>absent (eq ▸ hu)
 have own : Belongs (lookup p l) ((scan r sk p l).key i g):=⟨p,_,rfl,rfl⟩
 exact reads_swap (previous (valid r sk) (frozen_core r sk) diff
  (pool_layer (sub hu)) own (before u hu)) a1 a2
theorem one (bal : BalancedKeys xs) (sub : D ⊆ pool a l) (absent : lookup p l ∉ D)
  {f : Bool} (rare : cost xs r sk p l D f) :
  den l * mass xs (others (sheet r sk) (lookup p l::D)) ≤
   num l * mass xs (others (sheet r sk) D):=by
 let E:=others (sheet r sk) D
 let B:=fun g=>failed (sheet r sk g) (lookup p l)
 let d:=verdict (scan r sk p l) l
 let N:=horizon f l
 have ready:=fair_scan (r:=r) (sk:=sk) bal (guard sub absent N)
 have run:=run_bound (law ready) (n:=N) (by omega) Path.start
 have costs:=charge xs E B (loss d N 0 14) (exception (scan r sk p l) l N)
  (fun _ bad clean=>covered (reserve f l).1 bad clean)
 have eq : mass xs (others (sheet r sk) (lookup p l::D)) =
   mass xs (fun g=>E g∧B g):=by
  apply mass_congr
  intro g
  simp [E,B,others,and_comm]
 rw [eq]
 exact billed (f:=f) (l:=l) run costs rare
theorem conditional (bal : BalancedKeys xs) (res : Residual a xs r sk) :
  Conditional a xs (sheet r sk):=by
 intro l w hw D nd sub fresh size
 obtain ⟨p,rfl⟩:=of_decide_eq_true (List.mem_filter.mp hw).2
 obtain ⟨f,rare⟩:=res l p D nd sub fresh size
 exact one bal sub fresh rare
theorem batch (bal : BalancedKeys xs) (res : Residual a xs r sk) :
  Pools.sameLayer a xs (Physical.view (Frozen.signer r) sk):=by
 intro l k hi D nd sub len
 subst k
 exact joint (conditional bal res) l D nd sub hi
end A156.OfferCheck
end
end
section
noncomputable section
namespace A156.OfferFresh
open A156.Flow A156.Window A156.Trace A156.Frozen
open scoped Classical
def valNe (a b : VT):=a.val ≠ b.val
def pairNe (x y : Pick):=nodes x ≠ nodes y
theorem pairs_ne {xs ys : List VT} (b : Nat)
    (x : xs.Pairwise valNe) (y : ys.Pairwise valNe) :
    (pairs b xs ys).Pairwise pairNe:=by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a _
    apply List.pairwise_map.mpr
    exact (y.filter _).imp fun e eq=>e (congrArg Prod.snd eq)
  · apply x.imp
    intro a b ne p hp q hq eq
    obtain ⟨_,_,rfl⟩:=List.mem_map.mp hp
    obtain ⟨_,_,rfl⟩:=List.mem_map.mp hq
    exact ne (congrArg Prod.fst eq)
theorem only {A : Type} {f : A→ Node} {l : List A} {a b : A}
    (ma : a ∈ l) (mb : b ∈ l) (cnt : (l.map f).count (f a)=1) (eq : f a=f b) :
    a=b:=by
  rw [List.count_eq_countP,List.countP_map,List.countP_eq_length_filter] at cnt
  obtain ⟨w,hw⟩:=List.length_eq_one_iff.mp cnt
  have mem : ∀ x ∈ l,f a=f x→ x=w:=by
    intro x h e
    have hh : x ∈ l.filter ((· == f a) ∘ f):=List.mem_filter.mpr ⟨h,by simpa using e.symm⟩
    rw [hw] at hh
    exact List.mem_singleton.mp hh
  exact (mem a ma rfl).trans (mem b mb eq).symm
theorem screened {A : Type} {R : A→ A→ Prop} {xs : List A}
    (ex : List Node) (f : A→ VT) (h : xs.Pairwise R)
    (ok : ∀ a ∈ xs,∀ b ∈ xs,R a b→ ex.count (f a).val=1→ (f a).val ≠ (f b).val) :
    (lone ex (xs.map f)).Pairwise valNe:=by
  rw [lone,List.filter_map,List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ (h.filter _)
  intro a b ma mb ne
  exact ok _ (List.mem_filter.mp ma).1 _ (List.mem_filter.mp mb).1 ne
    (beq_iff_eq.mp (List.mem_filter.mp ma).2)
theorem asRange (l : List Node) :
  ((List.range l.length).map fun n=>l.getD n 0)=l:=by
 apply List.ext_getElem (by simp)
 intro i _ hi
 rw [List.getElem_map,List.getElem_range,List.getD_eq_getElem?_getD,
  List.getElem?_eq_getElem hi]
 rfl
theorem tip (vs : List Node) (r : Nat) (size : r ≤ vs.length) :
  (lone vs ((List.range r).map fun n=>VT.low (vs.getD n 0) n)).Pairwise valNe:=by
 apply screened _ _ List.nodup_range
 intro a ma b mb ne cnt eq
 have ha:=List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp ma) size)
 have hb:=List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp mb) size)
 apply ne
 apply only (f:=fun i=>vs.getD i 0) ha hb _ eq
 rw [asRange]
 exact cnt
end A156.OfferFresh
end
end
section
noncomputable section
namespace A156.OfferFresh
open A156.Flow A156.Window A156.Trace A156.Frozen
open scoped Classical
abbrev Cache:=List (Pair × Node)
def present (m : Cache) (p : Pair) := ∃ v,(p,v) ∈ m
theorem read_hit (m : Cache) (p : Pair) (ok : m.lookup p ≠ none) :
  (p,(m.lookup p).getD 0) ∈ m:=by
 cases h : m.lookup p with
 | none=>contradiction
 | some y =>
  obtain ⟨xs,ys,e,_⟩:=List.lookup_eq_some_iff.mp h
  rw [e]
  simp
theorem read (m : Cache) (p : Pair) (ok : present m p) :
  (p,(m.lookup p).getD 0) ∈ m:=by
 apply read_hit
 intro bad
 obtain ⟨v,h⟩:=ok
 have:=(List.lookup_eq_none_iff.mp bad) (p,v) h
 simp at this
theorem added (g : World) (c : Ctx) (k i : Nat) (p : Pair) (xs : List Pair) (m : Cache)
   (h : p ∈ xs∨present m p) : present (eval g (addM c k i xs m)) p:=by
 induction xs generalizing m with
 | nil =>
   rw [addM,eval_pure]
   simpa using h
 | cons a xs ih =>
   rw [addM]
   simp only [List.mem_cons] at h
   split
   · rename_i live
     apply ih
     rcases h with (rfl|hx)|old
     · exact .inr ⟨_,read_hit m p (by intro no; rw [no] at live; contradiction)⟩
     · exact .inl hx
     · exact .inr old
   · rw [eval_bind]
     apply ih
     rcases h with (rfl|hx)|⟨v,old⟩
     · exact .inr ⟨_,List.mem_append_right _ (List.mem_singleton_self _)⟩
     · exact .inl hx
     · exact .inr ⟨v,List.mem_append_left _ old⟩
theorem join_vals (m : Cache) (xs : List Pick) (ne : xs.Pairwise pairNe)
  (hit : ∀ x ∈ xs,present m (nodes x)) :
  let v:=fun p : Pair=>(m.lookup p).getD 0
  (lone (m.map Prod.snd) (xs.map fun p=>VT.up (v (nodes p)) p.1 p.2)).Pairwise valNe:=by
 intro v
 apply screened _ _ ne
 intro a ma b mb h cnt eq
 apply h
 have pa:=read m _ (hit a ma)
 have pb:=read m _ (hit b mb)
 exact congrArg Prod.fst (only (f:=Prod.snd) pa pb cnt eq)
theorem count_for {A B : Type} (g : World) (f : A→ CoreJob B) (xs : List A) :
    (eval g (forL f xs)).length=xs.length:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>rw [forL,eval_bind,eval_bind,eval_pure,List.length_cons,ih,List.length_cons]
theorem batch (g : World) (c : Ctx) (t : Tr) (k i : Nat) (s : St) :
   (eval g (batchM c t k i s)).2.Pairwise valNe:=by
 induction t generalizing k i s with
 | tip r =>
   cases s with
   | join=>exact .nil
   | tip seen =>
     rw [batchM,eval_bind,eval_pure]
     apply tip
     rw [List.length_append,count_for,List.length_drop,List.length_range]
     omega
 | join b n l r il ir =>
   cases s with
   | tip=>exact .nil
   | join seen a d xs ys q =>
     rw [batchM,eval_bind,eval_bind,eval_bind,eval_pure]
     apply join_vals
     · exact (pairs_ne b (il _ _ a) (ir _ _ d)).take
     · intro p hp
       apply added
       exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨p,hp,rfl⟩))
end A156.OfferFresh
end
end
section
noncomputable section
namespace A156.OfferFresh
open A156.Flow A156.Window A156.Trace A156.Frozen
open scoped Classical
def prior : St→ List Node
 | .tip seen=>seen
 | .join seen _ _ _ _ _=>seen.map Prod.snd
def step (s : St) (out : Option VT × St) : Prop :=
 prior s ⊆ prior out.2 ∧
 ∀ x,out.1=some x→ x.val ∈ prior out.2∧x.val ∉ prior s
theorem no_value (s t : St) (eq : prior t=prior s) : step s (none,t) :=
 ⟨by rw [show prior (none,t).2=prior s from eq]; exact List.Subset.refl _,by simp⟩
theorem push (s t : St) (x : VT) (add : prior t=prior s ++ [x.val]) :
   step s ((if (prior s).contains x.val then none else some x),t):=by
 simp only [step,add]
 constructor
 · intro y h
   exact List.mem_append_left _ h
 · intro y e
   split at e
   · contradiction
   · rename_i fresh
     cases e
     exact ⟨by simp,by simpa using fresh⟩
theorem advance_one (g : World) (c : Ctx) (t : Tr) (k i : Nat) (s : St) :
   step s (eval g (nextM c t k i s)):=by
 cases t with
 | tip r =>
   cases s with
   | join=>exact no_value _ _ rfl
   | tip seen =>
     rw [nextM]
     split
     · rw [eval_bind,eval_pure]
       apply push _ _ (.low _ _)
       rfl
     · exact no_value _ _ rfl
 | join b n l r =>
   cases s with
   | tip=>exact no_value _ _ rfl
   | join seen a d xs ys q =>
     rw [nextM]
     split
     · rw [eval_bind]
       split
       split
       · rw [eval_bind,eval_pure]
         apply push _ _ (.up _ _ _)
         simp [prior,VT.val]
         rfl
       · exact no_value _ _ rfl
     · exact no_value _ _ rfl
end A156.OfferFresh
end
end
section
noncomputable section
namespace A156.OfferFresh
open A156.Flow A156.Window A156.Trace A156.Frozen
open scoped Classical
variable {xs : List VT} {s t : St} {h : Half} {x : VT} {used : List Pair}
structure Side (xs : List VT) (s : St) : Prop where
 diff : xs.Pairwise valNe
 read : xs.map VT.val ⊆ prior s
theorem Side.absent (a : Side xs s) (e : step s (some x,t)) : x.val ∉ xs.map VT.val :=
 fun m=>(e.2 x rfl).2 (a.read m)
theorem Side.more (a : Side xs s) (e : step s (some x,t)) : Side (xs ++ [x]) t:=by
 constructor
 · apply List.pairwise_append.mpr
   refine ⟨a.diff,by simp,?_⟩
   intro y my z mz eq
   obtain rfl:=List.mem_singleton.mp mz
   exact a.absent e (List.mem_map.mpr ⟨y,my,eq⟩)
 · rw [List.map_append,List.map_singleton]
   intro v mv
   rcases List.mem_append.mp mv with old|new
   · exact e.1 (a.read old)
   · rw [List.mem_singleton.mp new]
     exact (e.2 _ rfl).1
theorem Side.end (a : Side xs s) (e : step s (none,t)) : Side xs t :=
 ⟨a.diff,fun _ m=>e.1 (a.read m)⟩
def recorded (h : Half) (p : Pair) :=
 p.1 ∈ h.xs.map VT.val∧p.2 ∈ h.ys.map VT.val
structure Queue (used : List Pair) (q : List Pick) : Prop where
 diff : q.Pairwise pairNe
 new : ∀ p ∈ q,nodes p ∉ used
theorem Queue.pop {p : Pick} {q : List Pick} (e : Queue used (p::q)) :
    nodes p ∉ used∧Queue (nodes p :: used) q:=by
  obtain ⟨ne,rest⟩:=List.pairwise_cons.mp e.diff
  refine ⟨e.new p (by simp),rest,?_⟩
  intro y m clash
  rcases List.mem_cons.mp clash with eq|seen
  · exact ne y m eq.symm
  exact e.new y (List.mem_cons_of_mem _ m) seen
structure Good (used : List Pair) (h : Half) : Prop where
 left : Side h.xs h.l
 right : Side h.ys h.r
 past : ∀ p ∈ used,recorded h p
 pending : ∀ p ∈ h.q,recorded h (nodes p)
 queue : Queue used h.q
theorem Good.pop {p : Pick} {q : List Pick} (e : Good used h) (eq : h.q=p::q) :
    nodes p ∉ used∧Good (nodes p :: used) {h with q:=q}:=by
  obtain ⟨unseen,rest⟩:=Queue.pop (show Queue used (p::q) by rw [←eq]; exact e.queue)
  refine ⟨unseen,e.left,e.right,?_,?_,rest⟩
  · intro y m
    rcases List.mem_cons.mp m with rfl|my
    · exact e.pending p (by rw [eq]; simp)
    · exact e.past y my
  · intro y my
    exact e.pending y (by rw [eq]; exact List.mem_cons_of_mem _ my)
end A156.OfferFresh
end
end
section
noncomputable section
namespace A156.OfferFresh
open A156.Flow A156.Window A156.Trace A156.Frozen
open scoped Classical
variable {h : Half} {y : VT} {used : List Pair} {t : St}
theorem Good.leftMore (a : Good used h) (b : Nat) (e : step h.l (some y,t)) :
   Good used { h with l:=t,xs:=h.xs ++ [y],q:=(h.ys.filter fun z=>agree b y.val z.val).map fun z=>(y,z) }:=by
 refine ⟨a.left.more e,a.right,?_,?_,?_,?_⟩
 · intro p m
   obtain ⟨u,v⟩:=a.past p m
   change p.1 ∈ (h.xs ++ [y]).map VT.val∧p.2 ∈ h.ys.map VT.val
   rw [List.map_append]
   exact ⟨List.mem_append_left _ u,v⟩
 · intro p m
   obtain ⟨z,mz,rfl⟩:=List.mem_map.mp m
   exact ⟨List.mem_map.mpr ⟨y,by simp,rfl⟩,List.mem_map.mpr ⟨z,(List.mem_filter.mp mz).1,rfl⟩⟩
 · apply List.pairwise_map.mpr
   exact (a.right.diff.filter _).imp fun ne eq=>ne (congrArg Prod.snd eq)
 · intro p m collision
   obtain ⟨z,_,rfl⟩:=List.mem_map.mp m
   exact a.left.absent e (a.past _ collision).1
theorem Good.rightMore (a : Good used h) (b : Nat) (e : step h.r (some y,t)) :
   Good used { h with r:=t,ys:=h.ys ++ [y],q:=(h.xs.filter fun z=>agree b z.val y.val).map fun z=>(z,y) }:=by
 refine ⟨a.left,a.right.more e,?_,?_,?_,?_⟩
 · intro p m
   obtain ⟨u,v⟩:=a.past p m
   change p.1 ∈ h.xs.map VT.val∧p.2 ∈ (h.ys ++ [y]).map VT.val
   rw [List.map_append]
   exact ⟨u,List.mem_append_left _ v⟩
 · intro p m
   obtain ⟨z,mz,rfl⟩:=List.mem_map.mp m
   exact ⟨List.mem_map.mpr ⟨z,(List.mem_filter.mp mz).1,rfl⟩,List.mem_map.mpr ⟨y,by simp,rfl⟩⟩
 · apply List.pairwise_map.mpr
   exact (a.left.diff.filter _).imp fun ne eq=>ne (congrArg Prod.fst eq)
 · intro p m collision
   obtain ⟨z,_,rfl⟩:=List.mem_map.mp m
   exact a.right.absent e (a.past _ collision).2
theorem fill (g : World) (b : Nat) (l r : St→ CoreJob (Option VT × St))
   (left : ∀ s,step s (eval g (l s))) (right : ∀ s,step s (eval g (r s)))
   (fuel : Nat) (a : Good used h) :
   Good used (eval g (fillM b l r fuel h)).2:=by
 induction fuel generalizing h with
 | zero=>exact a
 | succ n ih =>
   rw [fillM]
   split
   · exact a
   split
   · rw [eval_bind]
     have z:=left h.l
     cases eq : eval g (l h.l) with
     | mk v s =>
       rw [eq] at z
       cases v with
       | none=>exact ⟨a.left.end z,a.right,a.past,a.pending,a.queue⟩
       | some x=>exact ih (a.leftMore b z)
   · rw [eval_bind]
     have z:=right h.r
     cases eq : eval g (r h.r) with
     | mk v s =>
       rw [eq] at z
       cases v with
       | none=>exact ⟨a.left,a.right.end z,a.past,a.pending,a.queue⟩
       | some x=>exact ih (a.rightMore b z)
end A156.OfferFresh
end
end
section
noncomputable section
namespace A156.OfferFresh
open A156.Flow A156.Window A156.Trace A156.Frozen
open A156.Sampling
open scoped Classical
variable {used : List Pair} {h : Half}
theorem Good.rest (a : Good used h) (b n : Nat) (xs ys : List VT)
  (x : xs.Pairwise valNe) (y : ys.Pairwise valNe) :
  Queue used (((pairs b xs ys).filter (newPair h)).take n):=by
 refine ⟨((pairs_ne b x y).filter _).take,?_⟩
 intro p m old
 have only:=(List.mem_filter.mp (List.mem_of_mem_take m)).2
 obtain ⟨l,r⟩:=a.past _ old
 simp only [nodes] at l r
 simp [newPair,l,r] at only
def Safe (used : List Pair) : Cursor→ Prop
 | .lazy _ _ _ _ _ _ h=>Good used h
 | .batch q=>Queue used q
def Output (used : List Pair) : Option (Cursor × Pick)→ Prop
 | none=>True
 | some (c,p)=>nodes p ∉ used∧Safe (nodes p::used) c
theorem takeBatch {q : List Pick} (a : Queue used q) :
    Output used (fromList q):=by
  cases q with
  | nil=>trivial
  | cons p q=>exact a.pop
theorem advance_safe (g : World) (c : Cursor) (a : Safe used c) :
   Output used (eval g (advance c)):=by
 cases c with
 | batch q=>exact takeBatch a
 | lazy ctx b n l r k h =>
   have valid:=fill g b _ _ (advance_one g ctx l (k-1) 0)
     (advance_one g ctx r (k-1) 1) (l.cap+r.cap) (show Good used h from a)
   rw [advance,eval_bind]
   split
   rename_i z yes state eq
   rw [eq] at valid
   change Good used state at valid
   split
   · rename_i p ps e
     exact valid.pop e
   · split
     · rw [eval_bind,eval_bind,eval_pure]
       exact takeBatch (valid.rest b _ _ _ (batch ..) (batch ..))
     · trivial
theorem initial (ctx : Ctx) (k : Nat) (t : Tr) : Safe [] (startCursor ctx k t):=by
 cases t with
 | tip=>exact ⟨.nil,by simp⟩
 | join =>
  refine ⟨⟨.nil,?_⟩,⟨.nil,?_⟩,?_,?_,.nil,?_⟩ <;> simp
theorem canonical_safe (g : World) (k : Key) (p : Position) (l : Layer) :
  Safe [] (canonical g k p l):=by
 rw [canonical]
 split <;> exact initial ..
end A156.OfferFresh
end
end
section
noncomputable section
namespace A156.OfferFresh
open A156.Flow A156.Window A156.Trace A156.Frozen A156.Sampling
open scoped Classical
open A156.OfferCheck
attribute [local irreducible] Frozen.canonical advance
variable (k : Key) (p : Position) (l : Layer) (g : World)
def history : Nat→ List Pair
 | 0=>[]
 | i+1=>(candidatePair k p l g i).getD (0,0) :: history i
theorem prior_mem {i j : Nat} (h : j < i) :
    (candidatePair k p l g j).getD (0,0) ∈ history k p l g i:=by
  induction i with
  | zero=>omega
  | succ i ih =>
    rw [history]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|lt
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (ih lt)
theorem cursor_safe (i : Nat) (c : Cursor) (e : cursor k p l g i=some c) :
  Safe (history k p l g i) c:=by
 induction i generalizing c with
 | zero =>
  rw [cursor] at e
  cases e
  exact canonical_safe ..
 | succ i ih =>
  rw [cursor] at e
  cases hc : cursor k p l g i with
  | none=>simp [hc] at e
  | some prev =>
   have ok:=advance_safe g prev (ih prev hc)
   cases ha : eval g (advance prev) with
   | none=>simp [hc,ha] at e
   | some pair =>
    obtain ⟨nxt,z⟩:=pair
    rw [ha,Output] at ok
    simp only [hc,Option.bind_some,ha,Option.map_some,Option.some.injEq] at e
    subst c
    rw [history,candidatePair,hc,Option.bind_some,ha]
    exact ok.2
theorem fresh (i : Nat) (issued : (candidatePair k p l g i).isSome=true) :
  (candidatePair k p l g i).getD (0,0) ∉ history k p l g i:=by
 rw [candidatePair] at issued ⊢
 cases hc : cursor k p l g i with
 | none=>simp [hc] at issued
 | some prev =>
  have ok:=advance_safe g prev (cursor_safe k p l g i prev hc)
  cases ha : eval g (advance prev) with
  | none=>simp [hc,ha] at issued
  | some pair =>
   obtain ⟨nxt,z⟩:=pair
   rw [ha,Output] at ok
   rw [Option.bind_some,ha]
   exact ok.1
theorem unique_iff (i : Nat) :
  unique k p l g i ↔ (candidatePair k p l g i).isSome=true:=by
 refine ⟨fun a=>a.1,fun yes=>⟨yes,?_⟩⟩
 intro j lt eq
 have both:=(Offer.key_equivalence p p l l _ _).mp eq
 refine fresh k p l g i yes ?_
 rw [←both.2]
 exact prior_mem k p l g lt
end A156.OfferFresh
end
end
section
noncomputable section
namespace A156.OfferFresh
open A156.Flow A156.Window A156.Trace A156.Frozen A156.Sampling
open A156.OfferCheck A156.Offer A156.Frequency A156.Numbers A156.Leaves A156.Pools A156.Retire
open scoped Classical
attribute [local irreducible] Frozen.canonical Frozen.advance Frozen.signer table
variable (k : Key) (p : Position) (l : Layer) (g : World)
def supply : Nat→ Nat
 | 0=>0
 | n+1 => let i := supply n
          if i=n∧(candidatePair k p l g n).isSome=true then n+1 else i
theorem supply_spec (n : Nat) :
   let u:=supply k p l g n
   u ≤ n∧(∀ i < u,(candidatePair k p l g i).isSome=true) ∧
     (u < n→ candidatePair k p l g u=none):=by
 induction n with
 | zero=>simp [supply]
 | succ n ih =>
   obtain ⟨le,all,miss⟩:=ih
   rw [supply]
   dsimp only
   split
   · rename_i hit
     refine ⟨Nat.le_refl _,?_,fun h=>False.elim ((Nat.lt_irrefl _) h)⟩
     intro i hi
     rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
     · exact hit.2
     exact all i (hit.1.symm ▸ lt)
   · rename_i stopped
     refine ⟨Nat.le_trans le (Nat.le_succ _),all,?_⟩
     intro _
     rcases Nat.eq_or_lt_of_le le with full|short
     · rw [full]
       cases e : candidatePair k p l g n with
       | none=>rfl
       | some z=>exact False.elim (stopped ⟨full,by simp [e]⟩)
     exact miss short
theorem supply_eq {g h : World} (e : CoreEq g h) (n : Nat) :
    supply k p l h n=supply k p l g n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [supply,supply,ih,pair_eq e]
variable (r : Renderer) (sk : Secret)
theorem issued_iff (i : Nat) : (scan r sk p l).issued i g ↔
  (candidatePair (seedOf sk) p l g i).isSome=true :=
 unique_iff ..
theorem clean {n k' : Nat} (le : n ≤ supply (seedOf sk) p l g k') :
    ¬ exception (scan r sk p l) l n g:=by
  rintro ⟨i,lt,_,no⟩
  exact no ((issued_iff ..).mpr ((supply_spec _ _ _ _ k').2.1 i (Nat.lt_of_lt_of_le lt le)))
theorem shortage (n : Nat) :
   let u:=supply (seedOf sk) p l g n
   exception (scan r sk p l) l n g ↔ u < n∧active (verdict (scan r sk p l) l) u g:=by
 let u:=supply (seedOf sk) p l g n
 have h:=supply_spec (seedOf sk) p l g n
 have missing : u < n→ ¬ (scan r sk p l).issued u g:=by
   intro lt yes
   have eq:=(issued_iff ..).mp yes
   rw [show candidatePair _ _ _ _ u=none from h.2.2 lt] at eq
   contradiction
 constructor
 · rintro ⟨i,lt,live,no⟩
   have le : u ≤ i:=Nat.le_of_not_gt fun e=>no ((issued_iff ..).mpr (h.2.1 i e))
   have low:=Nat.lt_of_le_of_lt le lt
   rcases Nat.eq_or_lt_of_le le with eq|small
   · rw [←eq] at live
     exact ⟨low,live⟩
   exact False.elim (live.1 u small (by rw [verdict,if_neg (missing low)]))
 · rintro ⟨lt,live⟩
   exact ⟨u,lt,live,missing lt⟩
end A156.OfferFresh
end
end
section
noncomputable section
namespace A156.OfferFresh
open A156.Flow A156.Window A156.Trace A156.Frozen A156.Sampling
open A156.OfferCheck A156.Offer A156.Frequency A156.Numbers A156.Leaves A156.Pools A156.Retire
open scoped Classical
attribute [local irreducible] Frozen.canonical Frozen.advance Frozen.signer table
variable {a : Atlas} {xs : List World} {r : Renderer} {sk : Secret}
  {p : Position} {l : Layer} {D : List Leaf}
def actual (sk : Secret) (p : Position) (l : Layer) (g : World) :=
 supply (seedOf sk) p l g (limit l)
structure Partition (sk : Secret) (p : Position) (l : Layer) (tag : World→ Nat) : Prop where
 fits : ∀ g,tag g ≤ actual sk p l g
 stable : ∀ {g h},CoreEq g h→ tag h=tag g
theorem actual_part (sk : Secret) (p : Position) (l : Layer) :
  Partition sk p l (actual sk p l) :=
 ⟨fun _=>Nat.le_refl _,fun e=>supply_eq _ _ _ e _⟩
theorem collapse {tag : World→ Nat} (part : Partition sk p l tag) (f : Nat→ Nat)
    (le : ∀ n,f n ≤ n) : Partition sk p l (fun g=>f (tag g)) :=
  ⟨fun g=>Nat.le_trans (le _) (part.fits g),fun e=>congrArg f (part.stable e)⟩
theorem Partition.cap {tag : World→ Nat} (part : Partition sk p l tag) (g : World) :
    tag g ≤ limit l:=Nat.le_trans (part.fits g) (supply_spec ..).1
def row {A : Type} (tag : A→ Nat) (E : A→ Prop) (n : Nat) (g : A):=E g∧tag g=n
theorem separated {tag : World→ Nat} (part : Partition sk p l tag)
    (sub : D ⊆ pool a l) (apart : lookup p l ∉ D) (n : Nat) :
    Offer.Separate (row tag (others (sheet r sk) D) n) l (scan r sk p l) n:=by
  intro i hi g live yes before u v
  refine ⟨guard sub apart n i hi g live yes before.1 u v,?_⟩
  rw [←before.2]
  apply part.stable
  intro q core
  apply Weights.off
  intro same
  rw [same] at core
  have own : Belongs (lookup p l) ((scan r sk p l).key i g):=⟨p,_,rfl,rfl⟩
  exact not_core own core
theorem conditional_row {tag : World→ Nat} (part : Partition sk p l tag)
    (bal : BalancedKeys xs) (sub : D ⊆ pool a l) (apart : lookup p l ∉ D)
    (n : Nat) (hn : n ≤ limit l) :
    val l n 14 (mass xs (row tag (others (sheet r sk) D) n))
      (mass xs (row tag (others (sheet r sk) (lookup p l::D)) n)):=by
  have fair:=fair_scan (r:=r) (sk:=sk) bal (separated part sub apart n)
  have run:=run_bound (law fair) (n:=n) (by omega) Path.start
  apply Nat.le_trans _ run
  apply Nat.mul_le_mul_left
  apply Counts.mono
  intro g bad
  have prior : others (sheet r sk) D g:=fun y mem=>bad.1 y (List.mem_cons_of_mem _ mem)
  have hit:=bad.1 (lookup p l) (List.mem_cons_self)
  have enough : n ≤ actual sk p l g:=bad.2 ▸ part.fits g
  exact ⟨⟨prior,bad.2⟩,covered hn hit (clean p l g r sk enough)⟩
end A156.OfferFresh
end
end
section
noncomputable section
namespace A156.OfferFresh
open A156.Flow A156.Window A156.Trace A156.Frozen A156.Sampling
open A156.OfferCheck A156.Offer A156.Frequency A156.Numbers A156.Leaves A156.Pools A156.Retire
open scoped Classical
attribute [local irreducible] Frozen.canonical Frozen.advance Frozen.signer table
variable {A : Type} (xs : List A) (tag : A→ Nat) (E B : A→ Prop)
def portion (ns : List Nat) (g : A):=E g∧tag g ∈ ns
theorem pop_mass {ns : List Nat} {n : Nat} (ne : n ∉ ns) :
    mass xs (portion tag E (n::ns)) =
      mass xs (row tag E n) + mass xs (portion tag E ns):=by
  rw [← mass_sum xs (row tag E n) (portion tag E ns) (fun _ a b=>ne (a.2 ▸ b.2))]
  apply mass_congr
  intro g
  simp only [row,portion,List.mem_cons,and_or_left]
def weighted (w : Nat→ Nat) (ns : List Nat) :=
 (ns.map fun n=>w n * mass xs (row tag E n)).sum
theorem mix_aux (C Y R : Nat) (w : Nat→ Nat) (ns : List Nat) (nd : ns.Nodup)
  (each : ∀ n ∈ ns,C*Y*mass xs (row tag B n) ≤
   Y*(w n*mass xs (row tag E n)) + C*R*mass xs (row tag E n)) :
  C*Y*mass xs (portion tag B ns) ≤
   Y * weighted xs tag E w ns + C*R*mass xs (portion tag E ns):=by
 induction ns with
 | nil=>simp [weighted,portion,mass]
 | cons n ns ih =>
  obtain ⟨miss,tail⟩:=List.nodup_cons.mp nd
  have rest:=ih tail (fun k hk=>each k (List.mem_cons_of_mem _ hk))
  have here:=each n List.mem_cons_self
  rw [pop_mass xs tag E miss,pop_mass xs tag B miss,Nat.mul_add]
  apply Nat.le_trans (Nat.add_le_add here rest)
  unfold weighted
  rw [List.map_cons,List.sum_cons,Nat.mul_add,Nat.mul_add]
  apply Nat.le_of_eq
  ac_rfl
theorem mix (C Y R N : Nat) (w : Nat→ Nat) (cap : ∀ g,tag g ≤ N)
  (each : ∀ n ≤ N,C*Y*mass xs (row tag B n) ≤
   Y*(w n*mass xs (row tag E n)) + C*R*mass xs (row tag E n)) :
  C*Y*mass xs B ≤ Y * weighted xs tag E w (List.range (N+1)) + C*R*mass xs E:=by
 have eq (P : A→ Prop) :
   mass xs (portion tag P (List.range (N+1)))=mass xs P:=by
  apply mass_congr
  intro g
  simp [portion,Nat.lt_succ_of_le (cap g)]
 have total:=mix_aux xs tag E B C Y R w (List.range (N+1)) List.nodup_range
  (fun n h=>each n (Nat.le_of_lt_succ (List.mem_range.mp h)))
 rw [eq,eq] at total
 exact total
theorem rescale {U V C W Y R e b : Nat} (pos : 0 < U)
    (ok : C*V ≤ W*U) (h : U*Y*b ≤ (V*Y+U*R)*e) :
    C*Y*b ≤ Y*(W*e) + C*R*e:=by
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _=C*(U*Y*b):=by ac_rfl
    _ ≤ C*((V*Y+U*R)*e):=Nat.mul_le_mul_left _ h
    _=C*V*(Y*e)+U*(C*R*e):=by rw [Nat.add_mul,Nat.mul_add]; ac_rfl
    _ ≤ W*U*(Y*e)+U*(C*R*e):=Nat.add_le_add (Nat.mul_le_mul_right _ ok) (Nat.le_refl _)
    _=_:=by rw [Nat.mul_add]; ac_rfl
theorem combine {C Y R Z e b v : Nat} (pos : 0 < C)
    (ok : Z*v ≤ C*e) (h : C*Y*b ≤ Y*v+C*R*e) :
    Z*Y*b ≤ (Y+Z*R)*e:=by
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _=Z*(C*Y*b):=by ac_rfl
    _ ≤ Z*(Y*v+C*R*e):=Nat.mul_le_mul_left _ h
    _=Y*(Z*v)+C*(Z*R*e):=by rw [Nat.mul_add]; ac_rfl
    _ ≤ Y*(C*e)+C*(Z*R*e):=Nat.add_le_add (Nat.mul_le_mul_left _ ok) (Nat.le_refl _)
    _=_:=by rw [Nat.add_mul,Nat.mul_add]; ac_rfl
end A156.OfferFresh
end
end

